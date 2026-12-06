module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wang, Shuang Chen, Lianyong Qian,
   "Bell-INGARCH Model", arXiv:2311.11352, https://arxiv.org/abs/2311.11352. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.Bell.Properties
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
public import PaperLib.Statistics.TimeSeries.Autocovariance
public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_2311_11352.Defs
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Stationary `L²` Mean-Linear Bell-INGARCH$(1, 1)$ Realization on `ℤ → ℕ × ℝ≥0`

Constructs an explicit two-sided square-integrable second-order stationary count and
conditional-mean process on `(ℤ → ℕ × ℝ≥0, Filtration.piLE)` satisfying
`IsMeanLinearBellIngarch 1 1 α₀ (fun _ ↦ α₁) (fun _ ↦ β₁)` for every `0 < α₀` and
`(α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2` (covering both `(1, 1/2, 0)` and `(1, 1/4, 1/4)`), via
Krylov–Bogoliubov tightness on `ProbabilityMeasure (ℕ × ℝ≥0)` and Kolmogorov's projective limit
extension.

## Main declarations

- **Mean-linear transition map and Markov kernel**:
  `meanLinearNextMean`, `meanLinearStepParam`, `meanLinearPairKernel`,
  `meanLinearPairKernel_def`, `instIsMarkovKernelMeanLinearPairKernel`,
  `meanLinearPairKernel_apply`.
- **Invariant `L²` probability measure via Prokhorov tightness**:
  `meanLinearPairInvariant`, `isProbabilityMeasure_meanLinearPairInvariant`,
  `invariant_meanLinearPairKernel`, `memLp_fst_meanLinearPairInvariant`,
  `memLp_snd_meanLinearPairInvariant`.
- **Two-sided stationary `IsMeanLinearBellIngarch` process**:
  `meanLinearPairFamily`, `isProbabilityMeasure_meanLinearPairFamily`,
  `isProjectiveMeasureFamily_meanLinearPairFamily`, `meanLinearPairPathMeasure`,
  `meanLinearPairPathMeasure_def`, `isProbabilityMeasure_meanLinearPairPathMeasure`,
  `map_shift_meanLinearPairPathMeasure`, `map_eval_meanLinearPairPathMeasure`,
  `map_pair_meanLinearPairPathMeasure`, `snd_ae_eq_meanLinearNextMean`,
  `memLp_fst_meanLinearPairPathMeasure`, `memLp_snd_meanLinearPairPathMeasure`,
  `meanLinearPairIntensity`, `condMeanBell_meanLinearPairIntensity`,
  `isWeaklyStationary_meanLinearPairCount`, `isWeaklyStationary_meanLinearPairCondMean`,
  `isMeanLinearBellIngarch_meanLinearPairProcess`.

## Source correspondence

Corresponds to Section 3 (`main.tex`, lines 147–178), providing
genuine non-i.i.d. second-order stationary realizations of the mean-linear Bell-INGARCH$(1, 1)$
recursion for both `β₁ = 0` and `β₁ > 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_11352

open Filter Finset MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set
  BoundedContinuousFunction
open scoped ENNReal NNReal Nat ProbabilityTheory

private lemma isFiniteMeasure_withDensity_le_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) :
    IsFiniteMeasure (μ.withDensity f) :=
  isFiniteMeasure_withDensity <| (lt_of_le_of_lt (lintegral_mono hf) <| by
    rw [lintegral_one]; exact measure_lt_top μ Set.univ).ne

private lemma condExp_indicator_of_forall_setLIntegral_eq {Ω : Type*} {mΩ m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ] {D : Set Ω} (hD : MeasurableSet[mΩ] D)
    {p : Ω → ℝ≥0∞} (hp_meas : Measurable[m] p) (hp_le : ∀ ω, p ω ≤ 1)
    (hlint : ∀ E, MeasurableSet[m] E →
      ∫⁻ ω in E, Set.indicator D (fun _ ↦ (1 : ℝ≥0∞)) ω ∂μ = ∫⁻ ω in E, p ω ∂μ) :
    μ[Set.indicator D (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ] fun ω ↦ (p ω).toReal := by
  have h_trim : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  have hind_int : Integrable (Set.indicator D (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hD
  have hrhs_meas : Measurable[m] (fun ω ↦ (p ω).toReal) := hp_meas.ennreal_toReal
  have hrhs_int : Integrable (fun ω ↦ (p ω).toReal) μ := by
    refine Integrable.of_bound (hrhs_meas.mono hm le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (hp_le ω)).trans_eq ENNReal.toReal_one
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hind_int
    (fun _ _ _ ↦ hrhs_int.integrableOn) (fun E hE _ ↦ ?_)
    hrhs_meas.stronglyMeasurable.aestronglyMeasurable).symm
  have hlhs_ofReal : ENNReal.ofReal (∫ ω in E, Set.indicator D (fun _ ↦ (1 : ℝ)) ω ∂μ) =
      ∫⁻ ω in E, Set.indicator D (fun _ ↦ (1 : ℝ≥0∞)) ω ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hind_int.restrict
      (Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ D <;> simp [hω]
  have hrhs_ofReal : ENNReal.ofReal (∫ ω in E, (p ω).toReal ∂μ) = ∫⁻ ω in E, p ω ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hrhs_int.restrict
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    exact lintegral_congr fun ω ↦ ENNReal.ofReal_toReal ((hp_le ω).trans_lt ENNReal.one_lt_top).ne
  have h_eq : ENNReal.ofReal (∫ ω in E, Set.indicator D (fun _ ↦ (1 : ℝ)) ω ∂μ) =
      ENNReal.ofReal (∫ ω in E, (p ω).toReal ∂μ) := by
    rw [hlhs_ofReal, hrhs_ofReal, hlint E hE]
  rw [← ENNReal.toReal_ofReal
      (integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _),
    h_eq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)]

private lemma markovChainLaw_setLIntegral_next_mem {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (κ : Kernel S S) [IsMarkovKernel κ]
    (n : ℕ) {A : Set (Fin (n + 1) → S)} (hA : MeasurableSet A) {B : Set S} (hB : MeasurableSet B) :
    ∫⁻ ω in (fun ω (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' A,
        Set.indicator {ω' : ℕ → S | ω' (n + 1) ∈ B} (fun _ ↦ (1 : ℝ≥0∞)) ω
        ∂TauCeti.Probability.markovChainLaw ν κ =
      ∫⁻ ω in (fun ω (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' A, κ (ω n) B
        ∂TauCeti.Probability.markovChainLaw ν κ := by
  let μ := TauCeti.Probability.markovChainLaw ν κ
  let preMap : (ℕ → S) → (Fin (n + 1) → S) := fun ω i ↦ ω i.1
  have hpreMap : Measurable preMap := by fun_prop
  have hEv : MeasurableSet {ω : ℕ → S | ω (n + 1) ∈ B} :=
    hB.preimage (measurable_pi_apply (n + 1))
  have hrect : (preMap ⁻¹' A) ∩ {ω : ℕ → S | ω (n + 1) ∈ B} =
      (fun ω : ℕ → S ↦ (preMap ω, ω (n + 1))) ⁻¹' (A ×ˢ B) := by
    ext ω; simp [preMap]
  have hp_eq : μ.map preMap = TauCeti.Probability.prefixLaw μ (fun k ω ↦ ω k) (n + 1) := by
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
  rw [lintegral_indicator hEv, setLIntegral_const, one_mul, Measure.restrict_apply hEv,
    Set.inter_comm, hrect, ← Measure.map_apply (hpreMap.prodMk (measurable_pi_apply (n + 1)))
      (hA.prod hB),
    TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd ν κ n, hp_eq]
  exact TauCeti.Probability.prefixLaw_compProd_apply_prod (X := fun k (ω : ℕ → S) ↦ ω k)
    κ (fun k ↦ measurable_pi_apply k) n hA hB

/-! ### 1. Mean-linear transition map, Feller property, and Markov kernel on `ℕ × ℝ≥0` -/

/-- Next conditional mean `α₀ + α₁ * s.1 + β₁ * s.2` associated with state `s = (x, z) ∈ ℕ × ℝ≥0`.
-/
def meanLinearNextMean (α₀ α₁ β₁ : ℝ≥0) (s : ℕ × ℝ≥0) : ℝ≥0 :=
  α₀ + α₁ * (s.1 : ℝ≥0) + β₁ * s.2

@[simp, grind =]
theorem meanLinearNextMean_apply (α₀ α₁ β₁ : ℝ≥0) (s : ℕ × ℝ≥0) :
    meanLinearNextMean α₀ α₁ β₁ s = α₀ + α₁ * (s.1 : ℝ≥0) + β₁ * s.2 := by rfl

@[fun_prop]
private lemma continuous_meanLinearNextMean (α₀ α₁ β₁ : ℝ≥0) :
    Continuous (meanLinearNextMean α₀ α₁ β₁) := by
  have hfst : Continuous (fun s : ℕ × ℝ≥0 ↦ (s.1 : ℝ≥0)) :=
    continuous_of_discreteTopology.comp continuous_fst
  exact ((continuous_const.add (continuous_const.mul hfst)).add
    (continuous_const.mul continuous_snd))

@[fun_prop]
private lemma measurable_meanLinearNextMean (α₀ α₁ β₁ : ℝ≥0) :
    Measurable (meanLinearNextMean α₀ α₁ β₁) :=
  (continuous_meanLinearNextMean α₀ α₁ β₁).measurable

/-- Next canonical Bell parameter `bellMeanInv (meanLinearNextMean α₀ α₁ β₁ s)` on `ℕ × ℝ≥0`. -/
def meanLinearStepParam (α₀ α₁ β₁ : ℝ≥0) (s : ℕ × ℝ≥0) : ℝ≥0 :=
  bellMeanInv (meanLinearNextMean α₀ α₁ β₁ s)

@[simp, grind =]
theorem meanLinearStepParam_apply (α₀ α₁ β₁ : ℝ≥0) (s : ℕ × ℝ≥0) :
    meanLinearStepParam α₀ α₁ β₁ s = bellMeanInv (meanLinearNextMean α₀ α₁ β₁ s) := by rfl

private lemma continuous_meanLinearStepParam (α₀ α₁ β₁ : ℝ≥0) :
    Continuous (meanLinearStepParam α₀ α₁ β₁) :=
  continuous_bellMeanInv.comp (continuous_meanLinearNextMean α₀ α₁ β₁)

/-- Measurability of `meanLinearStepParam α₀ α₁ β₁`. -/
theorem measurable_meanLinearStepParam (α₀ α₁ β₁ : ℝ≥0) :
    Measurable (meanLinearStepParam α₀ α₁ β₁) :=
  (continuous_meanLinearStepParam α₀ α₁ β₁).measurable

private lemma meanLinearStepParam_pos {α₀ : ℝ≥0} (hα₀ : 0 < α₀) (α₁ β₁ : ℝ≥0) (s : ℕ × ℝ≥0) :
    0 < meanLinearStepParam α₀ α₁ β₁ s := by
  rw [meanLinearStepParam_apply, bellMeanInv_pos_iff, meanLinearNextMean_apply]
  positivity

/-- Homogeneous Markov kernel on `ℕ × ℝ≥0` sending `s = (x, z)` to `(x', z')` where
`z' = meanLinearNextMean α₀ α₁ β₁ s` and `x' ~ bellMeasure (bellMeanInv z')`. -/
def meanLinearPairKernel (α₀ α₁ β₁ : ℝ≥0) : Kernel (ℕ × ℝ≥0) (ℕ × ℝ≥0) :=
  (Kernel.id ×ₖ (Kernel.mk bellMeasure measurable_bellMeasure).comap
      (meanLinearStepParam α₀ α₁ β₁) (measurable_meanLinearStepParam α₀ α₁ β₁)).map
    (fun sx : (ℕ × ℝ≥0) × ℕ ↦ (sx.2, meanLinearNextMean α₀ α₁ β₁ sx.1))

/-- Defining equation for `meanLinearPairKernel`. -/
theorem meanLinearPairKernel_def (α₀ α₁ β₁ : ℝ≥0) :
    meanLinearPairKernel α₀ α₁ β₁ =
      (Kernel.id ×ₖ (Kernel.mk bellMeasure measurable_bellMeasure).comap
          (meanLinearStepParam α₀ α₁ β₁) (measurable_meanLinearStepParam α₀ α₁ β₁)).map
        (fun sx : (ℕ × ℝ≥0) × ℕ ↦ (sx.2, meanLinearNextMean α₀ α₁ β₁ sx.1)) := by rfl

/-- `meanLinearPairKernel α₀ α₁ β₁` is a Markov kernel on `ℕ × ℝ≥0`. -/
instance instIsMarkovKernelMeanLinearPairKernel (α₀ α₁ β₁ : ℝ≥0) :
    IsMarkovKernel (meanLinearPairKernel α₀ α₁ β₁) := by
  have _ : IsMarkovKernel (Kernel.mk bellMeasure measurable_bellMeasure) :=
    ⟨fun _ ↦ by dsimp; infer_instance⟩
  rw [meanLinearPairKernel_def]
  exact Kernel.IsMarkovKernel.map _ (measurable_snd.prodMk
    ((measurable_meanLinearNextMean α₀ α₁ β₁).comp measurable_fst))

/-- Pointwise evaluation of `meanLinearPairKernel α₀ α₁ β₁` at `s : ℕ × ℝ≥0`. -/
@[simp, grind =]
theorem meanLinearPairKernel_apply (α₀ α₁ β₁ : ℝ≥0) (s : ℕ × ℝ≥0) :
    meanLinearPairKernel α₀ α₁ β₁ s =
      (bellMeasure (meanLinearStepParam α₀ α₁ β₁ s)).map
        (fun x' : ℕ ↦ (x', meanLinearNextMean α₀ α₁ β₁ s)) := by
  have _ : IsMarkovKernel (Kernel.mk bellMeasure measurable_bellMeasure) :=
    ⟨fun _ ↦ by dsimp; infer_instance⟩
  have hupd : Measurable (fun sx : (ℕ × ℝ≥0) × ℕ ↦ (sx.2, meanLinearNextMean α₀ α₁ β₁ sx.1)) :=
    measurable_snd.prodMk ((measurable_meanLinearNextMean α₀ α₁ β₁).comp measurable_fst)
  rw [meanLinearPairKernel_def, Kernel.map_apply _ hupd, Kernel.prod_apply, Kernel.id_apply,
    Kernel.comap_apply, Measure.dirac_prod, Measure.map_map hupd measurable_prodMk_left]
  rfl

private def meanLinearFellerFun (α₀ α₁ β₁ : ℝ≥0) (f : (ℕ × ℝ≥0) →ᵇ ℝ) (s : ℕ × ℝ≥0) : ℝ :=
  ∫ s', f s' ∂meanLinearPairKernel α₀ α₁ β₁ s

private lemma norm_meanLinearFellerFun_le (α₀ α₁ β₁ : ℝ≥0) (f : (ℕ × ℝ≥0) →ᵇ ℝ)
    (s : ℕ × ℝ≥0) : ‖meanLinearFellerFun α₀ α₁ β₁ f s‖ ≤ ‖f‖ := by
  dsimp only [meanLinearFellerFun]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint : Integrable (fun s' : ℕ × ℝ≥0 ↦ ‖f s'‖) (meanLinearPairKernel α₀ α₁ β₁ s) :=
    (integrable_const ‖f‖).mono' f.continuous.norm.aestronglyMeasurable
      (Eventually.of_forall fun s' ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact f.norm_coe_le_norm s')
  calc
    ∫ s', ‖f s'‖ ∂meanLinearPairKernel α₀ α₁ β₁ s
      ≤ ∫ _ : ℕ × ℝ≥0, ‖f‖ ∂meanLinearPairKernel α₀ α₁ β₁ s :=
        integral_mono hint (integrable_const ‖f‖) fun s' ↦ f.norm_coe_le_norm s'
    _ = ‖f‖ := by simp

private lemma continuous_meanLinearFellerFun (α₀ α₁ β₁ : ℝ≥0) (f : (ℕ × ℝ≥0) →ᵇ ℝ) :
    Continuous (meanLinearFellerFun α₀ α₁ β₁ f) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  let θFun := meanLinearStepParam α₀ α₁ β₁
  let zFun := meanLinearNextMean α₀ α₁ β₁
  have hrepr (s : ℕ × ℝ≥0) :
      meanLinearFellerFun α₀ α₁ β₁ f s =
        ∑' x' : ℕ, (bellMeasure (θFun s)).real {x'} * f (x', zFun s) := by
    have hint_nat : Integrable (fun x' : ℕ ↦ f (x', zFun s)) (bellMeasure (θFun s)) :=
      Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun x' ↦ f.norm_coe_le_norm (x', zFun s))
    dsimp only [meanLinearFellerFun]
    rw [meanLinearPairKernel_apply,
      integral_map measurable_prodMk_right.aemeasurable f.continuous.aestronglyMeasurable,
      integral_countable hint_nat]
    exact tsum_congr fun _ ↦ smul_eq_mul _ _
  rw [funext hrepr, ContinuousAt]
  let Θ : ℝ≥0 := θFun s₀ + 1
  have hU : {s : ℕ × ℝ≥0 | θFun s < Θ} ∈ nhds s₀ :=
    (isOpen_lt (continuous_meanLinearStepParam α₀ α₁ β₁) continuous_const).mem_nhds
      (lt_add_of_pos_right (θFun s₀) zero_lt_one)
  let bound : ℕ → ℝ := fun x' ↦ ((x'.bell : ℝ) / (x' ! : ℝ) * (Θ : ℝ) ^ x') * ‖f‖
  have hbound_sum : Summable bound :=
    (hasSum_bell_div_factorial_mul_pow (Θ : ℝ)).summable.mul_right ‖f‖
  have hterm_cont (x' : ℕ) :
      Continuous (fun s : ℕ × ℝ≥0 ↦ (bellMeasure (θFun s)).real {x'} * f (x', zFun s)) := by
    simp_rw [bellMeasure_real_singleton]
    have hθr : Continuous (fun s : ℕ × ℝ≥0 ↦ (θFun s : ℝ)) :=
      NNReal.continuous_coe.comp (continuous_meanLinearStepParam α₀ α₁ β₁)
    have hp : Continuous (fun s : ℕ × ℝ≥0 ↦
        (θFun s : ℝ) ^ x' * Real.exp (1 - Real.exp (θFun s : ℝ)) * (x'.bell : ℝ) / (x' ! : ℝ)) :=
      (((hθr.pow x').mul (Real.continuous_exp.comp (continuous_const.sub
        (Real.continuous_exp.comp hθr)))).mul continuous_const).div_const _
    have hf_s : Continuous (fun s : ℕ × ℝ≥0 ↦ f (x', zFun s)) :=
      f.continuous.comp (continuous_const.prodMk (continuous_meanLinearNextMean α₀ α₁ β₁))
    exact hp.mul hf_s
  refine tendsto_tsum_of_dominated_convergence hbound_sum
    (fun x' ↦ (hterm_cont x').continuousAt.tendsto) ?_
  filter_upwards [hU] with s hs x'
  have hs_le : (θFun s : ℝ) ≤ (Θ : ℝ) := NNReal.coe_le_coe.mpr (le_of_lt hs)
  have hexp_le : Real.exp (1 - Real.exp (θFun s : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [Real.one_le_exp (θFun s).coe_nonneg]
  have hp_le :
      (bellMeasure (θFun s)).real {x'} ≤ (x'.bell : ℝ) / (x' ! : ℝ) * (Θ : ℝ) ^ x' := by
    rw [bellMeasure_real_singleton]
    have hpow : (θFun s : ℝ) ^ x' ≤ (Θ : ℝ) ^ x' :=
      pow_le_pow_left₀ (θFun s).coe_nonneg hs_le x'
    have h1 : (θFun s : ℝ) ^ x' * Real.exp (1 - Real.exp (θFun s : ℝ)) ≤ (Θ : ℝ) ^ x' :=
      (mul_le_of_le_one_right (pow_nonneg (θFun s).coe_nonneg x') hexp_le).trans hpow
    calc
      (θFun s : ℝ) ^ x' * Real.exp (1 - Real.exp (θFun s : ℝ)) * (x'.bell : ℝ) / (x' ! : ℝ)
        ≤ (Θ : ℝ) ^ x' * (x'.bell : ℝ) / (x' ! : ℝ) := by gcongr
      _ = (x'.bell : ℝ) / (x' ! : ℝ) * (Θ : ℝ) ^ x' := by ring
  rw [norm_mul, Real.norm_of_nonneg measureReal_nonneg]
  exact mul_le_mul hp_le (f.norm_coe_le_norm _) (norm_nonneg _) (by positivity)

private def meanLinearFellerBCF (α₀ α₁ β₁ : ℝ≥0) (f : (ℕ × ℝ≥0) →ᵇ ℝ) : (ℕ × ℝ≥0) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (meanLinearFellerFun α₀ α₁ β₁ f)
    (continuous_meanLinearFellerFun α₀ α₁ β₁ f) ‖f‖ (norm_meanLinearFellerFun_le α₀ α₁ β₁ f)

private lemma integral_bind_meanLinearPairKernel_bcf (α₀ α₁ β₁ : ℝ≥0)
    (μ : Measure (ℕ × ℝ≥0)) [IsProbabilityMeasure μ] (f : (ℕ × ℝ≥0) →ᵇ ℝ) :
    ∫ s', f s' ∂(μ.bind (meanLinearPairKernel α₀ α₁ β₁)) =
      ∫ s, meanLinearFellerBCF α₀ α₁ β₁ f s ∂μ := by
  let κ := meanLinearPairKernel α₀ α₁ β₁
  have hbind_eq : μ.bind κ = (μ ⊗ₘ κ).map Prod.snd := by
    change κ ∘ₘ μ = (μ ⊗ₘ κ).snd
    exact (Measure.snd_compProd μ κ).symm
  have hprod_int : Integrable (fun p : (ℕ × ℝ≥0) × (ℕ × ℝ≥0) ↦ f p.2) (μ ⊗ₘ κ) :=
    Integrable.of_bound (f.continuous.comp continuous_snd).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun p ↦ f.norm_coe_le_norm p.2)
  rw [hbind_eq, integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable,
    Measure.integral_compProd hprod_int]
  rfl

/-! ### 2. Uniform `L¹`/`L²` bounds, Cesàro tightness, and invariant `L²` law -/

private def meanLinearPairStepDist (α₀ α₁ β₁ : ℝ≥0) : ℕ → Measure (ℕ × ℝ≥0)
  | 0 => Measure.dirac (0, α₀)
  | n + 1 => (meanLinearPairStepDist α₀ α₁ β₁ n).bind (meanLinearPairKernel α₀ α₁ β₁)

private instance isProbabilityMeasure_meanLinearPairStepDist (α₀ α₁ β₁ : ℝ≥0) :
    ∀ n, IsProbabilityMeasure (meanLinearPairStepDist α₀ α₁ β₁ n)
  | 0 => by dsimp [meanLinearPairStepDist]; infer_instance
  | n + 1 => by
    have _ := isProbabilityMeasure_meanLinearPairStepDist α₀ α₁ β₁ n
    change IsProbabilityMeasure
      (meanLinearPairKernel α₀ α₁ β₁ ∘ₘ meanLinearPairStepDist α₀ α₁ β₁ n)
    infer_instance

private lemma lintegral_ofReal_natCast_bellMeasure (θ : ℝ≥0) :
    ∫⁻ x : ℕ, ENNReal.ofReal (x : ℝ) ∂bellMeasure θ =
      ENNReal.ofReal ((θ : ℝ) * Real.exp (θ : ℝ)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((memLp_natCast_bellMeasure θ 1).integrable le_rfl)
    (Eventually.of_forall fun x ↦ Nat.cast_nonneg x), integral_natCast_bellMeasure]

private lemma lintegral_ofReal_sq_bellMeasure (θ : ℝ≥0) :
    ∫⁻ x : ℕ, ENNReal.ofReal ((x : ℝ) ^ 2) ∂bellMeasure θ =
      ENNReal.ofReal (((θ : ℝ) * Real.exp (θ : ℝ)) ^ 2 +
        (θ : ℝ) * (1 + (θ : ℝ)) * Real.exp (θ : ℝ)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((memLp_natCast_bellMeasure θ 2).integrable_sq)
    (Eventually.of_forall fun x ↦ sq_nonneg (x : ℝ)), integral_sq_natCast_bellMeasure]

private lemma lintegral_first_moments_stepDist (α₀ α₁ β₁ : ℝ≥0)
    (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2) (n : ℕ) :
    (∫⁻ s, ENNReal.ofReal (s.1 : ℝ) ∂meanLinearPairStepDist α₀ α₁ β₁ n ≤
        ENNReal.ofReal (2 * (α₀ : ℝ))) ∧
      (∫⁻ s, ENNReal.ofReal (s.2 : ℝ) ∂meanLinearPairStepDist α₀ α₁ β₁ n ≤
        ENNReal.ofReal (2 * (α₀ : ℝ))) := by
  have hm_fst : Measurable (fun s' : ℕ × ℝ≥0 ↦ ENNReal.ofReal (s'.1 : ℝ)) := by fun_prop
  have hm_snd : Measurable (fun s' : ℕ × ℝ≥0 ↦ ENNReal.ofReal (s'.2 : ℝ)) := by fun_prop
  induction n with
  | zero =>
    dsimp only [meanLinearPairStepDist]
    rw [lintegral_dirac' _ hm_fst, lintegral_dirac' _ hm_snd]
    simp only [CharP.cast_eq_zero, ENNReal.ofReal_zero, zero_le, true_and]
    exact ENNReal.ofReal_le_ofReal (by linarith [α₀.coe_nonneg])
  | succ n ih =>
    let μn := meanLinearPairStepDist α₀ α₁ β₁ n
    let κ := meanLinearPairKernel α₀ α₁ β₁
    have hnext (s : ℕ × ℝ≥0) :
        ENNReal.ofReal (meanLinearNextMean α₀ α₁ β₁ s : ℝ) =
          ENNReal.ofReal (α₀ : ℝ) + ENNReal.ofReal (α₁ : ℝ) * ENNReal.ofReal (s.1 : ℝ) +
            ENNReal.ofReal (β₁ : ℝ) * ENNReal.ofReal (s.2 : ℝ) := by
      simp only [meanLinearNextMean_apply, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast]
      rw [← ENNReal.ofReal_mul α₁.coe_nonneg, ← ENNReal.ofReal_mul β₁.coe_nonneg,
        ← ENNReal.ofReal_add α₀.coe_nonneg (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hinner1 (s : ℕ × ℝ≥0) :
        ∫⁻ s', ENNReal.ofReal (s'.1 : ℝ) ∂κ s =
          ENNReal.ofReal (meanLinearNextMean α₀ α₁ β₁ s : ℝ) := by
      dsimp only [κ]
      rw [meanLinearPairKernel_apply, lintegral_map hm_fst measurable_prodMk_right,
        lintegral_ofReal_natCast_bellMeasure, meanLinearStepParam_apply, bellMeanInv_spec]
    have hinner2 (s : ℕ × ℝ≥0) :
        ∫⁻ s', ENNReal.ofReal (s'.2 : ℝ) ∂κ s =
          ENNReal.ofReal (meanLinearNextMean α₀ α₁ β₁ s : ℝ) := by
      dsimp only [κ]
      rw [meanLinearPairKernel_apply, lintegral_map hm_snd measurable_prodMk_right]
      simp
    have hbound : ∫⁻ s, ENNReal.ofReal (meanLinearNextMean α₀ α₁ β₁ s : ℝ) ∂μn ≤
        ENNReal.ofReal (2 * (α₀ : ℝ)) := by
      simp_rw [hnext]
      have hm2 : Measurable (fun s : ℕ × ℝ≥0 ↦
          ENNReal.ofReal (β₁ : ℝ) * ENNReal.ofReal (s.2 : ℝ)) := by fun_prop
      rw [lintegral_add_right _ hm2, lintegral_add_left measurable_const,
        lintegral_const, measure_univ, mul_one,
        lintegral_const_mul _ hm_fst, lintegral_const_mul _ hm_snd]
      calc
        ENNReal.ofReal (α₀ : ℝ) + ENNReal.ofReal (α₁ : ℝ) * ∫⁻ s, ENNReal.ofReal (s.1 : ℝ) ∂μn +
            ENNReal.ofReal (β₁ : ℝ) * ∫⁻ s, ENNReal.ofReal (s.2 : ℝ) ∂μn
          ≤ ENNReal.ofReal (α₀ : ℝ) +
              ENNReal.ofReal (α₁ : ℝ) * ENNReal.ofReal (2 * (α₀ : ℝ)) +
              ENNReal.ofReal (β₁ : ℝ) * ENNReal.ofReal (2 * (α₀ : ℝ)) := by
            gcongr
            · exact ih.1
            · exact ih.2
        _ = ENNReal.ofReal ((α₀ : ℝ) + ((α₁ : ℝ) + (β₁ : ℝ)) * (2 * (α₀ : ℝ))) := by
            rw [← ENNReal.ofReal_mul α₁.coe_nonneg, ← ENNReal.ofReal_mul β₁.coe_nonneg,
              ← ENNReal.ofReal_add α₀.coe_nonneg (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
        _ ≤ ENNReal.ofReal (2 * (α₀ : ℝ)) :=
            ENNReal.ofReal_le_ofReal (by nlinarith [α₀.coe_nonneg])
    refine ⟨?_, ?_⟩
    · dsimp only [meanLinearPairStepDist]
      rw [Measure.lintegral_bind κ.aemeasurable hm_fst.aemeasurable]
      simp_rw [hinner1]
      exact hbound
    · dsimp only [meanLinearPairStepDist]
      rw [Measure.lintegral_bind κ.aemeasurable hm_snd.aemeasurable]
      simp_rw [hinner2]
      exact hbound

private lemma lintegral_second_moments_stepDist (α₀ α₁ β₁ : ℝ≥0)
    (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2) (n : ℕ) :
    let B : ℝ := 36 * (α₀ : ℝ) ^ 2 + 4
    (∫⁻ s, ENNReal.ofReal ((s.1 : ℝ) ^ 2) ∂meanLinearPairStepDist α₀ α₁ β₁ n ≤
        ENNReal.ofReal B) ∧
      (∫⁻ s, ENNReal.ofReal ((s.2 : ℝ) ^ 2) ∂meanLinearPairStepDist α₀ α₁ β₁ n ≤
        ENNReal.ofReal B) := by
  intro B
  have hm_sq1 : Measurable (fun s' : ℕ × ℝ≥0 ↦ ENNReal.ofReal ((s'.1 : ℝ) ^ 2)) := by fun_prop
  have hm_sq2 : Measurable (fun s' : ℕ × ℝ≥0 ↦ ENNReal.ofReal ((s'.2 : ℝ) ^ 2)) := by fun_prop
  induction n with
  | zero =>
    dsimp only [meanLinearPairStepDist]
    rw [lintegral_dirac' _ hm_sq1, lintegral_dirac' _ hm_sq2]
    refine ⟨ENNReal.ofReal_le_ofReal (by norm_num; dsimp [B]; positivity),
      ENNReal.ofReal_le_ofReal (by dsimp [B]; nlinarith)⟩
  | succ n ih =>
    let μn := meanLinearPairStepDist α₀ α₁ β₁ n
    let κ := meanLinearPairKernel α₀ α₁ β₁
    have hquad_pt (s : ℕ × ℝ≥0) :
        (meanLinearNextMean α₀ α₁ β₁ s : ℝ) ^ 2 ≤
          4 * (α₀ : ℝ) ^ 2 + (2 / 3 : ℝ) * (α₁ : ℝ) * (s.1 : ℝ) ^ 2 +
            (2 / 3 : ℝ) * (β₁ : ℝ) * (s.2 : ℝ) ^ 2 := by
      simp only [meanLinearNextMean_apply, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast]
      set v : ℝ := (α₁ : ℝ) * (s.1 : ℝ) + (β₁ : ℝ) * (s.2 : ℝ)
      have hv_sq :
          v ^ 2 ≤ (1 / 2 : ℝ) * ((α₁ : ℝ) * (s.1 : ℝ) ^ 2 + (β₁ : ℝ) * (s.2 : ℝ) ^ 2) := by
        have hcs : v ^ 2 ≤ ((α₁ : ℝ) + (β₁ : ℝ)) *
            ((α₁ : ℝ) * (s.1 : ℝ) ^ 2 + (β₁ : ℝ) * (s.2 : ℝ) ^ 2) := by
          have hid : ((α₁ : ℝ) + (β₁ : ℝ)) *
              ((α₁ : ℝ) * (s.1 : ℝ) ^ 2 + (β₁ : ℝ) * (s.2 : ℝ) ^ 2) - v ^ 2 =
              (α₁ : ℝ) * (β₁ : ℝ) * ((s.1 : ℝ) - (s.2 : ℝ)) ^ 2 := by
            dsimp only [v]; ring
          have hnn : 0 ≤ (α₁ : ℝ) * (β₁ : ℝ) * ((s.1 : ℝ) - (s.2 : ℝ)) ^ 2 := by positivity
          linarith
        exact hcs.trans (mul_le_mul_of_nonneg_right hsum (by positivity))
      have hav : ((α₀ : ℝ) + v) ^ 2 ≤ 4 * (α₀ : ℝ) ^ 2 + (4 / 3 : ℝ) * v ^ 2 := by
        nlinarith [sq_nonneg (v - 3 * (α₀ : ℝ))]
      have hcomb : ((α₀ : ℝ) + (α₁ : ℝ) * (s.1 : ℝ) + (β₁ : ℝ) * (s.2 : ℝ)) ^ 2 =
          ((α₀ : ℝ) + v) ^ 2 := by dsimp only [v]; ring
      rw [hcomb]
      linarith
    have hinner2 (s : ℕ × ℝ≥0) :
        ∫⁻ s', ENNReal.ofReal ((s'.2 : ℝ) ^ 2) ∂κ s =
          ENNReal.ofReal ((meanLinearNextMean α₀ α₁ β₁ s : ℝ) ^ 2) := by
      dsimp only [κ]
      rw [meanLinearPairKernel_apply, lintegral_map hm_sq2 measurable_prodMk_right]
      simp
    have hinner1_le (s : ℕ × ℝ≥0) :
        ∫⁻ s', ENNReal.ofReal ((s'.1 : ℝ) ^ 2) ∂κ s ≤
          ENNReal.ofReal ((9 / 4 : ℝ) * (meanLinearNextMean α₀ α₁ β₁ s : ℝ) ^ 2 + 1) := by
      dsimp only [κ]
      rw [meanLinearPairKernel_apply, lintegral_map hm_sq1 measurable_prodMk_right,
        lintegral_ofReal_sq_bellMeasure, meanLinearStepParam_apply]
      set z : ℝ≥0 := meanLinearNextMean α₀ α₁ β₁ s
      have hspec : (bellMeanInv z : ℝ) * Real.exp (bellMeanInv z : ℝ) = (z : ℝ) :=
        bellMeanInv_spec z
      have hle_z : (bellMeanInv z : ℝ) ≤ (z : ℝ) := NNReal.coe_le_coe.mpr (bellMeanInv_le z)
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 :
          (bellMeanInv z : ℝ) * (1 + (bellMeanInv z : ℝ)) * Real.exp (bellMeanInv z : ℝ) =
            (1 + (bellMeanInv z : ℝ)) * ((bellMeanInv z : ℝ) * Real.exp (bellMeanInv z : ℝ)) := by
        ring
      rw [h1, hspec]
      have h2 : (1 + (bellMeanInv z : ℝ)) * (z : ℝ) ≤ (1 + (z : ℝ)) * (z : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) z.coe_nonneg
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * (z : ℝ) - 1)]
    have hz_sq_bound :
        ∫⁻ s, ENNReal.ofReal ((meanLinearNextMean α₀ α₁ β₁ s : ℝ) ^ 2) ∂μn ≤
          ENNReal.ofReal ((1 / 3 : ℝ) * B + 4 * (α₀ : ℝ) ^ 2) := by
      have hmono : ∫⁻ s, ENNReal.ofReal ((meanLinearNextMean α₀ α₁ β₁ s : ℝ) ^ 2) ∂μn ≤
          ∫⁻ s, (ENNReal.ofReal (4 * (α₀ : ℝ) ^ 2) +
            ENNReal.ofReal ((2 / 3 : ℝ) * (α₁ : ℝ)) * ENNReal.ofReal ((s.1 : ℝ) ^ 2) +
            ENNReal.ofReal ((2 / 3 : ℝ) * (β₁ : ℝ)) * ENNReal.ofReal ((s.2 : ℝ) ^ 2)) ∂μn := by
        refine lintegral_mono fun s ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hquad_pt s)
      refine hmono.trans ?_
      rw [lintegral_add_right _ (by fun_prop), lintegral_add_left measurable_const,
        lintegral_const, measure_univ, mul_one,
        lintegral_const_mul _ hm_sq1, lintegral_const_mul _ hm_sq2]
      calc
        ENNReal.ofReal (4 * (α₀ : ℝ) ^ 2) +
            ENNReal.ofReal ((2 / 3 : ℝ) * (α₁ : ℝ)) * ∫⁻ s, ENNReal.ofReal ((s.1 : ℝ) ^ 2) ∂μn +
            ENNReal.ofReal ((2 / 3 : ℝ) * (β₁ : ℝ)) * ∫⁻ s, ENNReal.ofReal ((s.2 : ℝ) ^ 2) ∂μn
          ≤ ENNReal.ofReal (4 * (α₀ : ℝ) ^ 2) +
              ENNReal.ofReal ((2 / 3 : ℝ) * (α₁ : ℝ)) * ENNReal.ofReal B +
              ENNReal.ofReal ((2 / 3 : ℝ) * (β₁ : ℝ)) * ENNReal.ofReal B := by
            gcongr
            · exact ih.1
            · exact ih.2
        _ = ENNReal.ofReal (4 * (α₀ : ℝ) ^ 2 + (2 / 3 : ℝ) * ((α₁ : ℝ) + (β₁ : ℝ)) * B) := by
            have hB_nn : 0 ≤ B := by dsimp [B]; positivity
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
        _ ≤ ENNReal.ofReal ((1 / 3 : ℝ) * B + 4 * (α₀ : ℝ) ^ 2) := by
            have hB_nn : 0 ≤ B := by dsimp [B]; positivity
            exact ENNReal.ofReal_le_ofReal (by nlinarith)
    refine ⟨?_, ?_⟩
    · dsimp only [meanLinearPairStepDist]
      rw [Measure.lintegral_bind κ.aemeasurable hm_sq1.aemeasurable]
      refine (lintegral_mono hinner1_le).trans ?_
      have hsplit (s : ℕ × ℝ≥0) :
          ENNReal.ofReal ((9 / 4 : ℝ) * (meanLinearNextMean α₀ α₁ β₁ s : ℝ) ^ 2 + 1) =
            ENNReal.ofReal (9 / 4 : ℝ) *
              ENNReal.ofReal ((meanLinearNextMean α₀ α₁ β₁ s : ℝ) ^ 2) +
              ENNReal.ofReal 1 := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) zero_le_one]
      simp_rw [hsplit]
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (by fun_prop),
        lintegral_const, measure_univ, mul_one]
      calc
        ENNReal.ofReal (9 / 4 : ℝ) *
            ∫⁻ s, ENNReal.ofReal ((meanLinearNextMean α₀ α₁ β₁ s : ℝ) ^ 2) ∂μn +
            ENNReal.ofReal 1
          ≤ ENNReal.ofReal (9 / 4 : ℝ) *
              ENNReal.ofReal ((1 / 3 : ℝ) * B + 4 * (α₀ : ℝ) ^ 2) + ENNReal.ofReal 1 := by
            gcongr
        _ = ENNReal.ofReal ((9 / 4 : ℝ) * ((1 / 3 : ℝ) * B + 4 * (α₀ : ℝ) ^ 2) + 1) := by
            have hB_nn : 0 ≤ B := by dsimp [B]; positivity
            rw [← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add (by positivity) zero_le_one]
        _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (by dsimp [B]; linarith)
    · dsimp only [meanLinearPairStepDist]
      rw [Measure.lintegral_bind κ.aemeasurable hm_sq2.aemeasurable]
      simp_rw [hinner2]
      exact hz_sq_bound.trans (ENNReal.ofReal_le_ofReal (by dsimp [B]; nlinarith))

private def meanLinearPairStepSum (α₀ α₁ β₁ : ℝ≥0) : ℕ → Measure (ℕ × ℝ≥0)
  | 0 => 0
  | m + 1 => meanLinearPairStepSum α₀ α₁ β₁ m + meanLinearPairStepDist α₀ α₁ β₁ m

private lemma meanLinearPairStepSum_univ (α₀ α₁ β₁ : ℝ≥0) :
    ∀ m : ℕ, meanLinearPairStepSum α₀ α₁ β₁ m Set.univ = (m : ℝ≥0∞)
  | 0 => by simp [meanLinearPairStepSum]
  | m + 1 => by
    simp [meanLinearPairStepSum, add_apply, meanLinearPairStepSum_univ α₀ α₁ β₁ m]

private instance isFiniteMeasure_meanLinearPairStepSum (α₀ α₁ β₁ : ℝ≥0) (m : ℕ) :
    IsFiniteMeasure (meanLinearPairStepSum α₀ α₁ β₁ m) :=
  ⟨by rw [meanLinearPairStepSum_univ]; exact ENNReal.natCast_lt_top m⟩

private lemma lintegral_meanLinearPairStepSum (α₀ α₁ β₁ : ℝ≥0) (g : ℕ × ℝ≥0 → ℝ≥0∞) :
    ∀ m : ℕ, ∫⁻ s, g s ∂meanLinearPairStepSum α₀ α₁ β₁ m =
      ∑ k ∈ Finset.range m, ∫⁻ s, g s ∂meanLinearPairStepDist α₀ α₁ β₁ k
  | 0 => by simp [meanLinearPairStepSum]
  | m + 1 => by
    rw [meanLinearPairStepSum, lintegral_add_measure,
      lintegral_meanLinearPairStepSum α₀ α₁ β₁ g m, Finset.sum_range_succ]

private lemma integral_meanLinearPairStepSum_bcf (α₀ α₁ β₁ : ℝ≥0) (f : (ℕ × ℝ≥0) →ᵇ ℝ) :
    ∀ m : ℕ, ∫ s, f s ∂meanLinearPairStepSum α₀ α₁ β₁ m =
      ∑ k ∈ Finset.range m, ∫ s, f s ∂meanLinearPairStepDist α₀ α₁ β₁ k
  | 0 => by simp [meanLinearPairStepSum]
  | m + 1 => by
    have h1 : Integrable (fun s ↦ f s) (meanLinearPairStepSum α₀ α₁ β₁ m) :=
      Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun s ↦ f.norm_coe_le_norm s)
    have h2 : Integrable (fun s ↦ f s) (meanLinearPairStepDist α₀ α₁ β₁ m) :=
      Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun s ↦ f.norm_coe_le_norm s)
    rw [meanLinearPairStepSum, integral_add_measure h1 h2,
      integral_meanLinearPairStepSum_bcf α₀ α₁ β₁ f m, Finset.sum_range_succ]

private def meanLinearPairCesaro (α₀ α₁ β₁ : ℝ≥0) (N : ℕ) : Measure (ℕ × ℝ≥0) :=
  ENNReal.ofReal (((N : ℝ) + 1)⁻¹) • meanLinearPairStepSum α₀ α₁ β₁ (N + 1)

private instance isProbabilityMeasure_meanLinearPairCesaro (α₀ α₁ β₁ : ℝ≥0) (N : ℕ) :
    IsProbabilityMeasure (meanLinearPairCesaro α₀ α₁ β₁ N) := ⟨by
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [meanLinearPairCesaro, smul_apply, smul_eq_mul, meanLinearPairStepSum_univ]
  have hcast : ((N + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((N : ℝ) + 1) := by
    rw [ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
    push_cast; rfl
  rw [hcast, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne',
    ENNReal.ofReal_one]⟩

private lemma lintegral_cesaro_le {α₀ α₁ β₁ : ℝ≥0} {g : ℕ × ℝ≥0 → ℝ≥0∞} {C : ℝ}
    (hstep : ∀ k : ℕ, ∫⁻ s, g s ∂meanLinearPairStepDist α₀ α₁ β₁ k ≤ ENNReal.ofReal C) (N : ℕ) :
    ∫⁻ s, g s ∂meanLinearPairCesaro α₀ α₁ β₁ N ≤ ENNReal.ofReal C := by
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [meanLinearPairCesaro, lintegral_smul_measure, lintegral_meanLinearPairStepSum]
  calc
    ENNReal.ofReal (((N : ℝ) + 1)⁻¹) *
        ∑ k ∈ Finset.range (N + 1), ∫⁻ s, g s ∂meanLinearPairStepDist α₀ α₁ β₁ k
      ≤ ENNReal.ofReal (((N : ℝ) + 1)⁻¹) *
          ∑ _k ∈ Finset.range (N + 1), ENNReal.ofReal C := by
        gcongr with k
        exact hstep k
    _ = ENNReal.ofReal C := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hcast : ((N + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((N : ℝ) + 1) := by
          rw [ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one, ENNReal.ofReal_natCast,
            ENNReal.ofReal_one]
          push_cast; rfl
        rw [hcast, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]

private lemma integral_cesaro_bcf_eq (α₀ α₁ β₁ : ℝ≥0) (N : ℕ) (f : (ℕ × ℝ≥0) →ᵇ ℝ) :
    ∫ s, f s ∂meanLinearPairCesaro α₀ α₁ β₁ N =
      ((N : ℝ) + 1)⁻¹ *
        ∑ k ∈ Finset.range (N + 1), ∫ s, f s ∂meanLinearPairStepDist α₀ α₁ β₁ k := by
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [meanLinearPairCesaro, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le),
    smul_eq_mul, integral_meanLinearPairStepSum_bcf]

private lemma tendsto_integral_feller_sub_cesaro (α₀ α₁ β₁ : ℝ≥0) (f : (ℕ × ℝ≥0) →ᵇ ℝ) :
    Tendsto (fun N : ℕ ↦
      (∫ s, meanLinearFellerBCF α₀ α₁ β₁ f s ∂meanLinearPairCesaro α₀ α₁ β₁ N) -
        (∫ s, f s ∂meanLinearPairCesaro α₀ α₁ β₁ N)) atTop (nhds 0) := by
  have hstep_eq (k : ℕ) :
      ∫ s, meanLinearFellerBCF α₀ α₁ β₁ f s ∂meanLinearPairStepDist α₀ α₁ β₁ k =
        ∫ s, f s ∂meanLinearPairStepDist α₀ α₁ β₁ (k + 1) :=
    (integral_bind_meanLinearPairKernel_bcf α₀ α₁ β₁ (meanLinearPairStepDist α₀ α₁ β₁ k) f).symm
  have htel (N : ℕ) :
      (∫ s, meanLinearFellerBCF α₀ α₁ β₁ f s ∂meanLinearPairCesaro α₀ α₁ β₁ N) -
          (∫ s, f s ∂meanLinearPairCesaro α₀ α₁ β₁ N) =
        ((N : ℝ) + 1)⁻¹ *
          ((∫ s, f s ∂meanLinearPairStepDist α₀ α₁ β₁ (N + 1)) -
            (∫ s, f s ∂meanLinearPairStepDist α₀ α₁ β₁ 0)) := by
    rw [integral_cesaro_bcf_eq, integral_cesaro_bcf_eq]
    simp_rw [hstep_eq]
    rw [← mul_sub, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun k ↦ ∫ s, f s ∂meanLinearPairStepDist α₀ α₁ β₁ k)]
  have hbound (N : ℕ) :
      |((N : ℝ) + 1)⁻¹ *
          ((∫ s, f s ∂meanLinearPairStepDist α₀ α₁ β₁ (N + 1)) -
            (∫ s, f s ∂meanLinearPairStepDist α₀ α₁ β₁ 0))| ≤
        (2 * ‖f‖) / ((N : ℝ) + 1) := by
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hb (k : ℕ) : |∫ s, f s ∂meanLinearPairStepDist α₀ α₁ β₁ k| ≤ ‖f‖ := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      calc
        ∫ s, ‖f s‖ ∂meanLinearPairStepDist α₀ α₁ β₁ k
          ≤ ∫ _ : ℕ × ℝ≥0, ‖f‖ ∂meanLinearPairStepDist α₀ α₁ β₁ k :=
            integral_mono (Integrable.of_bound f.continuous.norm.aestronglyMeasurable ‖f‖
              (Eventually.of_forall fun s ↦ by
                rw [Real.norm_of_nonneg (norm_nonneg _)]; exact f.norm_coe_le_norm s))
              (integrable_const ‖f‖) fun s ↦ f.norm_coe_le_norm s
        _ = ‖f‖ := by simp
    rw [abs_mul, abs_of_pos (inv_pos.mpr hpos), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (by linarith [hb (N + 1), hb 0])) (inv_nonneg.mpr hpos.le)
  simp_rw [htel]
  refine squeeze_zero_norm (a := fun N : ℕ ↦ (2 * ‖f‖) / ((N : ℝ) + 1)) (fun N ↦ ?_) ?_
  · rw [Real.norm_eq_abs]
    exact hbound N
  · simpa using (tendsto_const_nhds (x := 2 * ‖f‖)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private def truncSqBCF (K : ℕ) : (ℕ × ℝ≥0) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s : ℕ × ℝ≥0 ↦ min ((s.1 : ℝ) ^ 2 + (s.2 : ℝ) ^ 2) (K : ℝ))
    ((((continuous_of_discreteTopology.comp continuous_fst).pow 2).add
      ((NNReal.continuous_coe.comp continuous_snd).pow 2)).min continuous_const)
    (K : ℝ) fun s ↦ by
      rw [Real.norm_of_nonneg (le_min (by positivity) (Nat.cast_nonneg K))]
      exact min_le_right _ _

private lemma exists_invariant_meanLinearPairKernel (α₀ α₁ β₁ : ℝ≥0)
    (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2) :
    ∃ π : Measure (ℕ × ℝ≥0), IsProbabilityMeasure π ∧
      (meanLinearPairKernel α₀ α₁ β₁).Invariant π ∧
      (∫⁻ s, ENNReal.ofReal ((s.1 : ℝ) ^ 2 + (s.2 : ℝ) ^ 2) ∂π ≤
        ENNReal.ofReal (2 * (36 * (α₀ : ℝ) ^ 2 + 4))) := by
  let ν : ℕ → ProbabilityMeasure (ℕ × ℝ≥0) :=
    fun N ↦ ⟨meanLinearPairCesaro α₀ α₁ β₁ N, inferInstance⟩
  have hl1 (N : ℕ) :
      ∫⁻ s, ENNReal.ofReal ((s.1 : ℝ) + (s.2 : ℝ)) ∂(ν N : Measure (ℕ × ℝ≥0)) ≤
        ENNReal.ofReal (4 * (α₀ : ℝ)) := by
    refine lintegral_cesaro_le (fun k ↦ ?_) N
    have hsplit (s : ℕ × ℝ≥0) :
        ENNReal.ofReal ((s.1 : ℝ) + (s.2 : ℝ)) =
          ENNReal.ofReal (s.1 : ℝ) + ENNReal.ofReal (s.2 : ℝ) :=
      ENNReal.ofReal_add (Nat.cast_nonneg _) s.2.coe_nonneg
    simp_rw [hsplit]
    rw [lintegral_add_left (by fun_prop)]
    have hk := lintegral_first_moments_stepDist α₀ α₁ β₁ hsum k
    calc
      (∫⁻ s, ENNReal.ofReal (s.1 : ℝ) ∂meanLinearPairStepDist α₀ α₁ β₁ k) +
          (∫⁻ s, ENNReal.ofReal (s.2 : ℝ) ∂meanLinearPairStepDist α₀ α₁ β₁ k)
        ≤ ENNReal.ofReal (2 * (α₀ : ℝ)) + ENNReal.ofReal (2 * (α₀ : ℝ)) :=
          add_le_add hk.1 hk.2
      _ = ENNReal.ofReal (4 * (α₀ : ℝ)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  let B : ℝ := 36 * (α₀ : ℝ) ^ 2 + 4
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hl2 (N : ℕ) :
      ∫⁻ s, ENNReal.ofReal ((s.1 : ℝ) ^ 2 + (s.2 : ℝ) ^ 2) ∂(ν N : Measure (ℕ × ℝ≥0)) ≤
        ENNReal.ofReal (2 * B) := by
    refine lintegral_cesaro_le (fun k ↦ ?_) N
    have hsplit (s : ℕ × ℝ≥0) :
        ENNReal.ofReal ((s.1 : ℝ) ^ 2 + (s.2 : ℝ) ^ 2) =
          ENNReal.ofReal ((s.1 : ℝ) ^ 2) + ENNReal.ofReal ((s.2 : ℝ) ^ 2) :=
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)
    simp_rw [hsplit]
    rw [lintegral_add_left (by fun_prop)]
    have hk := lintegral_second_moments_stepDist α₀ α₁ β₁ hsum k
    calc
      (∫⁻ s, ENNReal.ofReal ((s.1 : ℝ) ^ 2) ∂meanLinearPairStepDist α₀ α₁ β₁ k) +
          (∫⁻ s, ENNReal.ofReal ((s.2 : ℝ) ^ 2) ∂meanLinearPairStepDist α₀ α₁ β₁ k)
        ≤ ENNReal.ofReal B + ENNReal.ofReal B := add_le_add hk.1 hk.2
      _ = ENNReal.ofReal (2 * B) := by
          rw [← ENNReal.ofReal_add hB_pos.le hB_pos.le]
          congr 1; ring
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure (ℕ × ℝ≥0)) : Measure (ℕ × ℝ≥0)) | μ ∈ Set.range ν} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    let r : ℝ := if ε = ⊤ then 1 else ε.toReal / 2
    have hr_pos : 0 < r := by
      dsimp only [r]
      split_ifs with htop
      · exact zero_lt_one
      · exact half_pos (ENNReal.toReal_pos hε.ne' htop)
    have hofReal_lt : ENNReal.ofReal r < ε := by
      dsimp only [r]
      split_ifs with htop
      · rw [htop]; exact ENNReal.ofReal_lt_top
      · have hpos := ENNReal.toReal_pos hε.ne' htop
        conv_rhs => rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (half_lt_self hpos)
    obtain ⟨M, hM⟩ := exists_nat_gt (4 * (α₀ : ℝ) / r)
    let K : Set (ℕ × ℝ≥0) := Set.Iic M ×ˢ Set.Icc 0 (M + 1 : ℝ≥0)
    have hK_comp : IsCompact K := (Set.finite_Iic M).isCompact.prod isCompact_Icc
    refine ⟨K, hK_comp, ?_⟩
    rintro _ ⟨_, ⟨N, rfl⟩, rfl⟩
    have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hcompl_sub : Kᶜ ⊆ {s : ℕ × ℝ≥0 | ENNReal.ofReal ((M : ℝ) + 1) ≤
        ENNReal.ofReal ((s.1 : ℝ) + (s.2 : ℝ))} := by
      intro s hs
      simp only [K, Set.mem_compl_iff, Set.mem_prod, Set.mem_Iic, Set.mem_Icc, zero_le, true_and,
        not_and_or, not_le] at hs
      change ENNReal.ofReal ((M : ℝ) + 1) ≤ ENNReal.ofReal ((s.1 : ℝ) + (s.2 : ℝ))
      refine ENNReal.ofReal_le_ofReal ?_
      rcases hs with hs1 | hs2
      · have h1 : M + 1 ≤ s.1 := hs1
        have h1r : (M : ℝ) + 1 ≤ (s.1 : ℝ) := by exact_mod_cast h1
        linarith [s.2.coe_nonneg]
      · have h2r : (M : ℝ) + 1 < (s.2 : ℝ) := by exact_mod_cast hs2
        linarith [Nat.cast_nonneg (α := ℝ) s.1]
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := (ν N : Measure (ℕ × ℝ≥0)))
      (f := fun s : ℕ × ℝ≥0 ↦ ENNReal.ofReal ((s.1 : ℝ) + (s.2 : ℝ)))
      (by fun_prop) (ENNReal.ofReal ((M : ℝ) + 1))
    have hmeas_le : (ν N : Measure (ℕ × ℝ≥0)) Kᶜ ≤
        ENNReal.ofReal (4 * (α₀ : ℝ) / ((M : ℝ) + 1)) := by
      have hc_ne_zero : ENNReal.ofReal ((M : ℝ) + 1) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr hM1_pos).ne'
      have hc_ne_top : ENNReal.ofReal ((M : ℝ) + 1) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hdiv : (ν N : Measure (ℕ × ℝ≥0))
            {s | ENNReal.ofReal ((M : ℝ) + 1) ≤ ENNReal.ofReal ((s.1 : ℝ) + (s.2 : ℝ))} ≤
          ENNReal.ofReal (4 * (α₀ : ℝ)) / ENNReal.ofReal ((M : ℝ) + 1) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hc_ne_zero) (Or.inl hc_ne_top), mul_comm]
        exact hmarkov.trans (hl1 N)
      rw [← ENNReal.ofReal_div_of_pos hM1_pos] at hdiv
      exact (measure_mono hcompl_sub).trans hdiv
    have hfrac_le : 4 * (α₀ : ℝ) / ((M : ℝ) + 1) ≤ r := by
      rw [div_le_iff₀ hM1_pos]
      have hM' : 4 * (α₀ : ℝ) < (M : ℝ) * r := (div_lt_iff₀ hr_pos).mp hM
      nlinarith
    exact (hmeas_le.trans (ENNReal.ofReal_le_ofReal hfrac_le)).trans hofReal_lt.le
  have hcomp : IsCompact (closure (Set.range ν)) := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨π_pm, _, sub, hsub_mono, hsub⟩ :=
    hcomp.tendsto_subseq fun N ↦ subset_closure (Set.mem_range_self N)
  let π : Measure (ℕ × ℝ≥0) := (π_pm : Measure (ℕ × ℝ≥0))
  have hπ_prob : IsProbabilityMeasure π := π_pm.prop
  have h_inv : (meanLinearPairKernel α₀ α₁ β₁).Invariant π := by
    let π_bind : ProbabilityMeasure (ℕ × ℝ≥0) :=
      ⟨π.bind (meanLinearPairKernel α₀ α₁ β₁), inferInstance⟩
    have hf_eq (f : (ℕ × ℝ≥0) →ᵇ ℝ) :
        ∫ s, f s ∂(π_bind : Measure (ℕ × ℝ≥0)) = ∫ s, f s ∂π := by
      change ∫ s, f s ∂(π.bind (meanLinearPairKernel α₀ α₁ β₁)) = ∫ s, f s ∂π
      rw [integral_bind_meanLinearPairKernel_bcf]
      have hlim_P := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hsub)
        (meanLinearFellerBCF α₀ α₁ β₁ f)
      have hlim_f := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hsub) f
      have hdiff0 :=
        (tendsto_integral_feller_sub_cesaro α₀ α₁ β₁ f).comp hsub_mono.tendsto_atTop
      exact sub_eq_zero.mp (tendsto_nhds_unique (hlim_P.sub hlim_f) hdiff0)
    have hpm_eq : π_bind = π_pm := by
      let cseq : ℕ → ProbabilityMeasure (ℕ × ℝ≥0) := fun _ ↦ π_bind
      have ht1 : Tendsto cseq atTop (nhds π_bind) := tendsto_const_nhds
      have ht2 : Tendsto cseq atTop (nhds π_pm) :=
        ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ by
          dsimp only [cseq]
          simp_rw [hf_eq f]
          exact tendsto_const_nhds
      exact tendsto_nhds_unique ht1 ht2
    exact congrArg (fun μ : ProbabilityMeasure (ℕ × ℝ≥0) ↦ (μ : Measure (ℕ × ℝ≥0))) hpm_eq
  have hl2_π : ∫⁻ s, ENNReal.ofReal ((s.1 : ℝ) ^ 2 + (s.2 : ℝ) ^ 2) ∂π ≤
      ENNReal.ofReal (2 * B) := by
    have htrunc_le (K : ℕ) :
        ∫⁻ s, ENNReal.ofReal (truncSqBCF K s) ∂π ≤ ENNReal.ofReal (2 * B) := by
      have hnn (s : ℕ × ℝ≥0) : 0 ≤ truncSqBCF K s := by
        dsimp [truncSqBCF]
        exact le_min (by positivity) (Nat.cast_nonneg K)
      have hstep_le (m : ℕ) :
          ∫ s, truncSqBCF K s ∂(ν (sub m) : Measure (ℕ × ℝ≥0)) ≤ 2 * B := by
        have h_ofR :
            ENNReal.ofReal (∫ s, truncSqBCF K s ∂(ν (sub m) : Measure (ℕ × ℝ≥0))) ≤
              ENNReal.ofReal (2 * B) := by
          rw [ofReal_integral_eq_lintegral_ofReal
            (Integrable.of_bound (truncSqBCF K).continuous.aestronglyMeasurable ‖truncSqBCF K‖
              (Eventually.of_forall fun s ↦ (truncSqBCF K).norm_coe_le_norm s))
            (Eventually.of_forall hnn)]
          refine (lintegral_mono fun s ↦ ENNReal.ofReal_le_ofReal ?_).trans (hl2 (sub m))
          dsimp [truncSqBCF]
          exact min_le_left _ _
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_ofR
      have hπ_int_le : ∫ s, truncSqBCF K s ∂π ≤ 2 * B :=
        le_of_tendsto ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hsub)
          (truncSqBCF K)) (Eventually.of_forall hstep_le)
      rw [← ofReal_integral_eq_lintegral_ofReal
        (Integrable.of_bound (truncSqBCF K).continuous.aestronglyMeasurable ‖truncSqBCF K‖
          (Eventually.of_forall fun s ↦ (truncSqBCF K).norm_coe_le_norm s))
        (Eventually.of_forall hnn)]
      exact ENNReal.ofReal_le_ofReal hπ_int_le
    have hsup (s : ℕ × ℝ≥0) :
        (⨆ K : ℕ, ENNReal.ofReal (truncSqBCF K s)) =
          ENNReal.ofReal ((s.1 : ℝ) ^ 2 + (s.2 : ℝ) ^ 2) := by
      refine le_antisymm (iSup_le fun K ↦ ENNReal.ofReal_le_ofReal ?_) ?_
      · dsimp [truncSqBCF]; exact min_le_left _ _
      · obtain ⟨K₀, hK₀⟩ := exists_nat_ge ((s.1 : ℝ) ^ 2 + (s.2 : ℝ) ^ 2)
        refine le_iSup_of_le K₀ (le_of_eq ?_)
        dsimp [truncSqBCF]
        rw [min_eq_left hK₀]
    have hmono : Monotone (fun (K : ℕ) (s : ℕ × ℝ≥0) ↦ ENNReal.ofReal (truncSqBCF K s)) :=
      fun K₁ K₂ h12 s ↦ ENNReal.ofReal_le_ofReal (by
        dsimp [truncSqBCF]
        exact min_le_min_left _ (Nat.cast_le.mpr h12))
    simp_rw [← hsup]
    rw [lintegral_iSup (f := fun (K : ℕ) (s : ℕ × ℝ≥0) ↦ ENNReal.ofReal (truncSqBCF K s))
      (fun K ↦ ENNReal.measurable_ofReal.comp (truncSqBCF K).continuous.measurable) hmono]
    exact iSup_le htrunc_le
  exact ⟨π, hπ_prob, h_inv, hl2_π⟩

/-- Invariant probability measure on `ℕ × ℝ≥0` for `meanLinearPairKernel α₀ α₁ β₁` whenever
`(α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2`. -/
def meanLinearPairInvariant (α₀ α₁ β₁ : ℝ≥0)
    (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2) : Measure (ℕ × ℝ≥0) :=
  (exists_invariant_meanLinearPairKernel α₀ α₁ β₁ hsum).choose

/-- `meanLinearPairInvariant α₀ α₁ β₁ hsum` is a probability measure. -/
instance isProbabilityMeasure_meanLinearPairInvariant (α₀ α₁ β₁ : ℝ≥0)
    (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2) :
    IsProbabilityMeasure (meanLinearPairInvariant α₀ α₁ β₁ hsum) :=
  (exists_invariant_meanLinearPairKernel α₀ α₁ β₁ hsum).choose_spec.1

/-- `meanLinearPairInvariant α₀ α₁ β₁ hsum` is invariant under `meanLinearPairKernel α₀ α₁ β₁`. -/
theorem invariant_meanLinearPairKernel (α₀ α₁ β₁ : ℝ≥0)
    (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2) :
    (meanLinearPairKernel α₀ α₁ β₁).Invariant (meanLinearPairInvariant α₀ α₁ β₁ hsum) :=
  (exists_invariant_meanLinearPairKernel α₀ α₁ β₁ hsum).choose_spec.2.1

private lemma lintegral_sq_sum_meanLinearPairInvariant_le (α₀ α₁ β₁ : ℝ≥0)
    (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2) :
    ∫⁻ s, ENNReal.ofReal ((s.1 : ℝ) ^ 2 + (s.2 : ℝ) ^ 2)
        ∂meanLinearPairInvariant α₀ α₁ β₁ hsum ≤
      ENNReal.ofReal (2 * (36 * (α₀ : ℝ) ^ 2 + 4)) :=
  (exists_invariant_meanLinearPairKernel α₀ α₁ β₁ hsum).choose_spec.2.2

private lemma memLp_two_of_nonneg_lintegral_sq_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (hnn : ∀ x, 0 ≤ f x)
    (hlt : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ < ⊤) : MemLp f 2 μ := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by simp) hf]
  have hrpow (x : α) : ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal = ENNReal.ofReal (f x ^ 2) := by
    rw [Real.eNorm_eq_ofReal (hnn x), show (2 : ℝ≥0∞).toReal = 2 by norm_num,
      ← Real.rpow_two, ENNReal.ofReal_rpow_of_nonneg (hnn x) zero_le_two]
  simp_rw [hrpow]
  exact hlt

/-- First coordinate `s ↦ (s.1 : ℝ)` belongs to `L²(meanLinearPairInvariant α₀ α₁ β₁ hsum)`. -/
theorem memLp_fst_meanLinearPairInvariant (α₀ α₁ β₁ : ℝ≥0)
    (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2) :
    MemLp (fun s : ℕ × ℝ≥0 ↦ (s.1 : ℝ)) 2 (meanLinearPairInvariant α₀ α₁ β₁ hsum) := by
  refine memLp_two_of_nonneg_lintegral_sq_lt_top
    (continuous_of_discreteTopology.comp continuous_fst).aestronglyMeasurable
    (fun s ↦ Nat.cast_nonneg s.1) ?_
  refine lt_of_le_of_lt
    ((lintegral_mono fun s ↦ ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_right (sq_nonneg (s.2 : ℝ)))).trans
      (lintegral_sq_sum_meanLinearPairInvariant_le α₀ α₁ β₁ hsum))
    ENNReal.ofReal_lt_top

/-- Second coordinate `s ↦ (s.2 : ℝ)` belongs to `L²(meanLinearPairInvariant α₀ α₁ β₁ hsum)`. -/
theorem memLp_snd_meanLinearPairInvariant (α₀ α₁ β₁ : ℝ≥0)
    (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2) :
    MemLp (fun s : ℕ × ℝ≥0 ↦ (s.2 : ℝ)) 2 (meanLinearPairInvariant α₀ α₁ β₁ hsum) := by
  refine memLp_two_of_nonneg_lintegral_sq_lt_top
    (NNReal.continuous_coe.comp continuous_snd).aestronglyMeasurable
    (fun s ↦ s.2.coe_nonneg) ?_
  refine lt_of_le_of_lt
    ((lintegral_mono fun s ↦ ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_left (sq_nonneg (s.1 : ℝ)))).trans
      (lintegral_sq_sum_meanLinearPairInvariant_le α₀ α₁ β₁ hsum))
    ENNReal.ofReal_lt_top

/-! ### 3. Two-sided stationary realization on `ℤ → ℕ × ℝ≥0` -/

private lemma markovChainLaw_map_shift_one {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure α} [IsFiniteMeasure μ₀] {κ : Kernel α α} [IsMarkovKernel κ]
    (h_inv : κ.Invariant μ₀) :
    (TauCeti.Probability.markovChainLaw μ₀ κ).map (fun u n ↦ u (n + 1)) =
      TauCeti.Probability.markovChainLaw μ₀ κ := by
  let μ := TauCeti.Probability.markovChainLaw μ₀ κ
  let sh : (ℕ → α) → (ℕ → α) := fun u n ↦ u (n + 1)
  have hsh : Measurable sh := Measurable.of_eval fun n ↦ measurable_pi_apply (n + 1)
  refine Measure.eq_markovChainLaw μ₀ κ ?_ fun n ↦ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) hsh]
    change μ.map (fun u ↦ u 1) = μ₀
    rw [TauCeti.Probability.markovChainLaw_map_eval_succ,
      TauCeti.Probability.markovChainLaw_map_eval_zero]
    exact h_inv.def
  · let tail : (Fin (n + 2) → α) → (Fin (n + 1) → α) := fun w i ↦ w i.succ
    have htail : Measurable tail := Measurable.of_eval fun i ↦ measurable_pi_apply i.succ
    have hlhs : (μ.map sh).map (fun x ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) =
        (μ.map (fun u ↦ ((fun i : Fin (n + 2) ↦ u i.1), u (n + 2)))).map (Prod.map tail id) := by
      rw [Measure.map_map (by fun_prop) hsh,
        Measure.map_map (htail.prodMap measurable_id) (by fun_prop)]; rfl
    have hcomap : κ.comap (fun w : Fin (n + 2) → α ↦ w (Fin.last (n + 1)))
          (measurable_pi_apply (Fin.last (n + 1))) =
        (κ.comap (fun w : Fin (n + 1) → α ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n))).comap tail htail := by
      ext w s _; simp [tail, Kernel.comap_apply, Fin.succ_last]
    have hbase : (μ.map fun u (i : Fin (n + 2)) ↦ u i.1).map tail =
        (μ.map sh).map fun x (i : Fin (n + 1)) ↦ x i.1 := by
      rw [Measure.map_map htail (by fun_prop), Measure.map_map (by fun_prop) hsh]; rfl
    rw [hlhs, TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd μ₀ κ (n + 1),
      hcomap, Measure.map_prodMap_compProd_comap _ _ htail, hbase]

private lemma markovChainLaw_map_shift_add {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure α} [IsFiniteMeasure μ₀] {κ : Kernel α α} [IsMarkovKernel κ]
    (h_inv : κ.Invariant μ₀) (d : ℕ) :
    (TauCeti.Probability.markovChainLaw μ₀ κ).map (fun u n ↦ u (n + d)) =
      TauCeti.Probability.markovChainLaw μ₀ κ := by
  induction d with
  | zero => simp only [Nat.add_zero]; exact Measure.map_id
  | succ d ih =>
    let sh1 : (ℕ → α) → (ℕ → α) := fun u n ↦ u (n + 1)
    let shd : (ℕ → α) → (ℕ → α) := fun u n ↦ u (n + d)
    have hcomp : (fun (u : ℕ → α) n ↦ u (n + (d + 1))) = shd ∘ sh1 := rfl
    rw [hcomp, ← Measure.map_map (g := shd) (f := sh1)
      (Measurable.of_eval fun n ↦ measurable_pi_apply (n + d))
      (Measurable.of_eval fun n ↦ measurable_pi_apply (n + 1)),
      markovChainLaw_map_shift_one h_inv, ih]

private def minBoundFinsetPair (J : Finset ℤ) : ℤ := if hJ : J.Nonempty then J.min' hJ else 0

private lemma minBoundFinsetPair_le {J : Finset ℤ} {j : ℤ} (hj : j ∈ J) :
    minBoundFinsetPair J ≤ j := by
  rw [minBoundFinsetPair, dite_eq_left ⟨j, hj⟩]; exact Finset.min'_le J j hj

private def projFromNatPair (J : Finset ℤ) (a : ℤ) (u : ℕ → ℕ × ℝ≥0) (j : J) : ℕ × ℝ≥0 :=
  u (j.1 - a).natAbs

private lemma measurable_projFromNatPair (J : Finset ℤ) (a : ℤ) :
    Measurable (projFromNatPair J a) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply (j.1 - a).natAbs

/-- Projective family of finite-dimensional marginals on `ℤ` induced by the stationary Markov
chain `markovChainLaw (meanLinearPairInvariant α₀ α₁ β₁ hsum) (meanLinearPairKernel α₀ α₁ β₁)`. -/
def meanLinearPairFamily (α₀ α₁ β₁ : ℝ≥0) (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2)
    (J : Finset ℤ) : Measure (J → ℕ × ℝ≥0) :=
  (TauCeti.Probability.markovChainLaw (meanLinearPairInvariant α₀ α₁ β₁ hsum)
    (meanLinearPairKernel α₀ α₁ β₁)).map (projFromNatPair J (minBoundFinsetPair J))

/-- Each finite-dimensional marginal `meanLinearPairFamily α₀ α₁ β₁ hsum J` is a probability
measure. -/
instance isProbabilityMeasure_meanLinearPairFamily (α₀ α₁ β₁ : ℝ≥0)
    (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2) (J : Finset ℤ) :
    IsProbabilityMeasure (meanLinearPairFamily α₀ α₁ β₁ hsum J) :=
  ⟨by rw [meanLinearPairFamily, Measure.map_apply (measurable_projFromNatPair J _)
    MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma meanLinearPairFamily_eq_map_projFromNatPair (α₀ α₁ β₁ : ℝ≥0)
    (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2) (J : Finset ℤ) {a : ℤ} (ha : ∀ j ∈ J, a ≤ j) :
    meanLinearPairFamily α₀ α₁ β₁ hsum J =
      (TauCeti.Probability.markovChainLaw (meanLinearPairInvariant α₀ α₁ β₁ hsum)
        (meanLinearPairKernel α₀ α₁ β₁)).map (projFromNatPair J a) := by
  let μ_nat := TauCeti.Probability.markovChainLaw (meanLinearPairInvariant α₀ α₁ β₁ hsum)
    (meanLinearPairKernel α₀ α₁ β₁)
  have hshift_le {b c : ℤ} (hbc : b ≤ c) (hc : ∀ j ∈ J, c ≤ j) :
      μ_nat.map (projFromNatPair J b) = μ_nat.map (projFromNatPair J c) := by
    let d : ℕ := (c - b).natAbs
    let shd : (ℕ → ℕ × ℝ≥0) → (ℕ → ℕ × ℝ≥0) := fun u n ↦ u (n + d)
    have hcomp : projFromNatPair J b = projFromNatPair J c ∘ shd := by
      funext u j; have hjc : c ≤ j.1 := hc j.1 j.2
      change u (j.1 - b).natAbs = u ((j.1 - c).natAbs + d); congr 1; omega
    rw [hcomp, ← Measure.map_map (g := projFromNatPair J c) (f := shd)
      (measurable_projFromNatPair J c) (Measurable.of_eval fun n ↦ measurable_pi_apply (n + d)),
      markovChainLaw_map_shift_add (invariant_meanLinearPairKernel α₀ α₁ β₁ hsum) d]
  exact (hshift_le (min_le_left (minBoundFinsetPair J) a)
    fun _ hj ↦ minBoundFinsetPair_le hj).symm.trans
      (hshift_le (min_le_right (minBoundFinsetPair J) a) ha)

/-- `meanLinearPairFamily α₀ α₁ β₁ hsum` is a consistent projective measure family over
`Finset ℤ`. -/
theorem isProjectiveMeasureFamily_meanLinearPairFamily (α₀ α₁ β₁ : ℝ≥0)
    (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2) :
    IsProjectiveMeasureFamily (α := fun _ : ℤ ↦ ℕ × ℝ≥0)
      (meanLinearPairFamily α₀ α₁ β₁ hsum) := fun I J hJI ↦ by
  let a : ℤ := minBoundFinsetPair I
  rw [meanLinearPairFamily_eq_map_projFromNatPair α₀ α₁ β₁ hsum I
      fun _ hi ↦ minBoundFinsetPair_le hi,
    meanLinearPairFamily_eq_map_projFromNatPair α₀ α₁ β₁ hsum J
      fun _ hj ↦ minBoundFinsetPair_le (hJI hj),
    Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : ℤ ↦ ℕ × ℝ≥0) hJI)
      (measurable_projFromNatPair I a)]
  rfl

/-- Two-sided stationary path measure on `ℤ → ℕ × ℝ≥0` for the mean-linear Bell-INGARCH$(1, 1)$
pair kernel, constructed via Kolmogorov's projective extension
`MeasureTheory.projectiveLimitExtension`. -/
def meanLinearPairPathMeasure (α₀ α₁ β₁ : ℝ≥0)
    (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2) : Measure (ℤ → ℕ × ℝ≥0) :=
  projectiveLimitExtension (meanLinearPairFamily α₀ α₁ β₁ hsum)
    (isProjectiveMeasureFamily_meanLinearPairFamily α₀ α₁ β₁ hsum)

/-- Defining equation for `meanLinearPairPathMeasure`. -/
theorem meanLinearPairPathMeasure_def (α₀ α₁ β₁ : ℝ≥0)
    (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2) :
    meanLinearPairPathMeasure α₀ α₁ β₁ hsum =
      projectiveLimitExtension (meanLinearPairFamily α₀ α₁ β₁ hsum)
        (isProjectiveMeasureFamily_meanLinearPairFamily α₀ α₁ β₁ hsum) := by rfl

/-- `meanLinearPairPathMeasure α₀ α₁ β₁ hsum` is a probability measure on `ℤ → ℕ × ℝ≥0`. -/
instance isProbabilityMeasure_meanLinearPairPathMeasure (α₀ α₁ β₁ : ℝ≥0)
    (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2) :
    IsProbabilityMeasure (meanLinearPairPathMeasure α₀ α₁ β₁ hsum) := by
  rw [meanLinearPairPathMeasure_def]; infer_instance

private lemma map_fromZAt_meanLinearPairPathMeasure (α₀ α₁ β₁ : ℝ≥0)
    (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2) (a : ℤ) :
    (meanLinearPairPathMeasure α₀ α₁ β₁ hsum).map
        (fun (ω : ℤ → ℕ × ℝ≥0) (n : ℕ) ↦ ω (a + (n : ℤ))) =
      TauCeti.Probability.markovChainLaw (meanLinearPairInvariant α₀ α₁ β₁ hsum)
        (meanLinearPairKernel α₀ α₁ β₁) := by
  let fromZ : (ℤ → ℕ × ℝ≥0) → (ℕ → ℕ × ℝ≥0) := fun ω n ↦ ω (a + (n : ℤ))
  have hfromZ : Measurable fromZ := Measurable.of_eval fun n ↦ measurable_pi_apply (a + (n : ℤ))
  refine TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun m ↦ ?_
  let emb : ℕ ↪ ℤ := ⟨fun n ↦ a + (n : ℤ), fun x y hxy ↦ by dsimp at hxy; omega⟩
  let J : Finset ℤ := (Finset.range m).map emb
  have haJ : ∀ j ∈ J, a ≤ j := fun j hj ↦ by
    rcases Finset.mem_map.mp hj with ⟨n, _, rfl⟩; change a ≤ a + (n : ℤ); omega
  let readFin : (J → ℕ × ℝ≥0) → (Fin m → ℕ × ℝ≥0) := fun y i ↦
    y ⟨a + (i.1 : ℤ), Finset.mem_map.mpr ⟨i.1, Finset.mem_range.mpr i.isLt, rfl⟩⟩
  have hread : Measurable readFin := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hcomp_nat : readFin ∘ projFromNatPair J a =
      TauCeti.Probability.prefixProj (ℕ × ℝ≥0) m := by
    funext u i
    simp only [Function.comp_apply, readFin, projFromNatPair, TauCeti.Probability.prefixProj_apply]
    congr 1; omega
  rw [Measure.map_map (TauCeti.Probability.measurable_prefixProj m) hfromZ,
    show TauCeti.Probability.prefixProj (ℕ × ℝ≥0) m ∘ fromZ = readFin ∘ J.restrict from rfl,
    ← Measure.map_map hread (Finset.measurable_restrict J), meanLinearPairPathMeasure_def,
    map_restrict_projectiveLimit, meanLinearPairFamily_eq_map_projFromNatPair α₀ α₁ β₁ hsum J haJ,
    Measure.map_map hread (measurable_projFromNatPair J a), hcomp_nat]

/-- Strict shift invariance of `meanLinearPairPathMeasure α₀ α₁ β₁ hsum` under time translation
`t ↦ t + k` for every `k : ℤ`. -/
theorem map_shift_meanLinearPairPathMeasure (α₀ α₁ β₁ : ℝ≥0)
    (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2) (k : ℤ) :
    (meanLinearPairPathMeasure α₀ α₁ β₁ hsum).map (fun (ω : ℤ → ℕ × ℝ≥0) (t : ℤ) ↦ ω (t + k)) =
      meanLinearPairPathMeasure α₀ α₁ β₁ hsum := by
  let shZ : (ℤ → ℕ × ℝ≥0) → (ℤ → ℕ × ℝ≥0) := fun ω t ↦ ω (t + k)
  have hshZ : Measurable shZ := Measurable.of_eval fun t ↦ measurable_pi_apply (t + k)
  refine (projectiveLimit_eq_of_isProjectiveLimit
    (isProjectiveMeasureFamily_meanLinearPairFamily α₀ α₁ β₁ hsum) fun J ↦ ?_).trans
    (meanLinearPairPathMeasure_def α₀ α₁ β₁ hsum).symm
  let a : ℤ := minBoundFinsetPair J
  have haJ : ∀ j ∈ J, a ≤ j := fun _ hj ↦ minBoundFinsetPair_le hj
  let fromZ : (ℤ → ℕ × ℝ≥0) → (ℕ → ℕ × ℝ≥0) := fun ω n ↦ ω ((a + k) + (n : ℤ))
  have hfromZ : Measurable fromZ :=
    Measurable.of_eval fun n ↦ measurable_pi_apply ((a + k) + (n : ℤ))
  have hcomp : J.restrict ∘ shZ = projFromNatPair J a ∘ fromZ := by
    funext ω j; have hja : a ≤ j.1 := haJ j.1 j.2
    simp only [Function.comp_apply, Finset.restrict_def, shZ, projFromNatPair, fromZ]
    congr 1; omega
  rw [Measure.map_map (Finset.measurable_restrict J) hshZ, hcomp,
    ← Measure.map_map (measurable_projFromNatPair J a) hfromZ,
    map_fromZAt_meanLinearPairPathMeasure α₀ α₁ β₁ hsum (a + k),
    ← meanLinearPairFamily_eq_map_projFromNatPair α₀ α₁ β₁ hsum J haJ]

/-- At every time `t : ℤ`, `ω ↦ ω t` under `meanLinearPairPathMeasure α₀ α₁ β₁ hsum` has marginal
law `meanLinearPairInvariant α₀ α₁ β₁ hsum`. -/
theorem map_eval_meanLinearPairPathMeasure (α₀ α₁ β₁ : ℝ≥0)
    (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2) (t : ℤ) :
    (meanLinearPairPathMeasure α₀ α₁ β₁ hsum).map (fun ω : ℤ → ℕ × ℝ≥0 ↦ ω t) =
      meanLinearPairInvariant α₀ α₁ β₁ hsum := by
  let fromZ : (ℤ → ℕ × ℝ≥0) → (ℕ → ℕ × ℝ≥0) := fun ω n ↦ ω (t + (n : ℤ))
  have hfromZ : Measurable fromZ := Measurable.of_eval fun n ↦ measurable_pi_apply (t + (n : ℤ))
  rw [show (fun ω : ℤ → ℕ × ℝ≥0 ↦ ω t) = (fun u : ℕ → ℕ × ℝ≥0 ↦ u 0) ∘ fromZ by
      funext ω; simp [fromZ],
    ← Measure.map_map (measurable_pi_apply 0) hfromZ,
    map_fromZAt_meanLinearPairPathMeasure α₀ α₁ β₁ hsum t,
    TauCeti.Probability.markovChainLaw_map_eval_zero]

/-- At every time `t : ℤ`, `(ω t, ω (t + 1))` under `meanLinearPairPathMeasure α₀ α₁ β₁ hsum` has
joint law `meanLinearPairInvariant α₀ α₁ β₁ hsum ⊗ₘ meanLinearPairKernel α₀ α₁ β₁`. -/
theorem map_pair_meanLinearPairPathMeasure (α₀ α₁ β₁ : ℝ≥0)
    (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2) (t : ℤ) :
    (meanLinearPairPathMeasure α₀ α₁ β₁ hsum).map (fun ω : ℤ → ℕ × ℝ≥0 ↦ (ω t, ω (t + 1))) =
      meanLinearPairInvariant α₀ α₁ β₁ hsum ⊗ₘ meanLinearPairKernel α₀ α₁ β₁ := by
  let fromZ : (ℤ → ℕ × ℝ≥0) → (ℕ → ℕ × ℝ≥0) := fun ω n ↦ ω (t + (n : ℤ))
  have hfromZ : Measurable fromZ := Measurable.of_eval fun n ↦ measurable_pi_apply (t + (n : ℤ))
  rw [show (fun ω : ℤ → ℕ × ℝ≥0 ↦ (ω t, ω (t + 1))) =
        (fun u : ℕ → ℕ × ℝ≥0 ↦ (u 0, u 1)) ∘ fromZ by funext ω; simp [fromZ],
    ← Measure.map_map ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) hfromZ,
    map_fromZAt_meanLinearPairPathMeasure α₀ α₁ β₁ hsum t,
    TauCeti.Probability.markovChainLaw_map_pair_succ,
    TauCeti.Probability.markovChainLaw_map_eval_zero]

/-- Under `meanLinearPairPathMeasure α₀ α₁ β₁ hsum`, the second coordinate `(ω t).2` satisfies
`(ω t).2 = meanLinearNextMean α₀ α₁ β₁ (ω (t - 1))` almost surely at every `t : ℤ`. -/
theorem snd_ae_eq_meanLinearNextMean (α₀ α₁ β₁ : ℝ≥0)
    (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2) (t : ℤ) :
    ∀ᵐ ω ∂meanLinearPairPathMeasure α₀ α₁ β₁ hsum,
      (ω t).2 = meanLinearNextMean α₀ α₁ β₁ (ω (t - 1)) := by
  let νZ := meanLinearPairPathMeasure α₀ α₁ β₁ hsum
  let invM := meanLinearPairInvariant α₀ α₁ β₁ hsum
  let κ := meanLinearPairKernel α₀ α₁ β₁
  let badPair : Set ((ℕ × ℝ≥0) × (ℕ × ℝ≥0)) :=
    {p | p.2.2 ≠ meanLinearNextMean α₀ α₁ β₁ p.1}
  have hbad_meas : MeasurableSet badPair :=
    (isOpen_ne_fun (continuous_snd.comp continuous_snd)
      ((continuous_meanLinearNextMean α₀ α₁ β₁).comp continuous_fst)).measurableSet
  have hpair_meas : Measurable (fun ω : ℤ → ℕ × ℝ≥0 ↦ (ω (t - 1), ω t)) :=
    (measurable_pi_apply (t - 1)).prodMk (measurable_pi_apply t)
  have hpair_law : νZ.map (fun ω : ℤ → ℕ × ℝ≥0 ↦ (ω (t - 1), ω t)) = invM ⊗ₘ κ := by
    simpa only [sub_add_cancel] using map_pair_meanLinearPairPathMeasure α₀ α₁ β₁ hsum (t - 1)
  rw [ae_iff]
  change νZ ((fun ω : ℤ → ℕ × ℝ≥0 ↦ (ω (t - 1), ω t)) ⁻¹' badPair) = 0
  rw [← Measure.map_apply hpair_meas hbad_meas, hpair_law, Measure.compProd_apply hbad_meas]
  have hslice (s : ℕ × ℝ≥0) : κ s (Prod.mk s ⁻¹' badPair) = 0 := by
    dsimp only [κ]
    rw [meanLinearPairKernel_apply,
      Measure.map_apply measurable_prodMk_right (hbad_meas.preimage measurable_prodMk_left)]
    have hempty : (fun x' : ℕ ↦ (x', meanLinearNextMean α₀ α₁ β₁ s)) ⁻¹'
        (Prod.mk s ⁻¹' badPair) = ∅ := by
      ext x'; simp [badPair]
    rw [hempty, measure_empty]
  simp_rw [hslice]
  simp

/-- First-coordinate observable `ω ↦ ((ω t).1 : ℝ)` belongs to
`L²(meanLinearPairPathMeasure α₀ α₁ β₁ hsum)` for every `t : ℤ`. -/
theorem memLp_fst_meanLinearPairPathMeasure (α₀ α₁ β₁ : ℝ≥0)
    (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2) (t : ℤ) :
    MemLp (fun ω : ℤ → ℕ × ℝ≥0 ↦ ((ω t).1 : ℝ)) 2
      (meanLinearPairPathMeasure α₀ α₁ β₁ hsum) := by
  have hinv : MemLp (fun s : ℕ × ℝ≥0 ↦ (s.1 : ℝ)) 2
      ((meanLinearPairPathMeasure α₀ α₁ β₁ hsum).map (fun ω ↦ ω t)) := by
    rw [map_eval_meanLinearPairPathMeasure α₀ α₁ β₁ hsum t]
    exact memLp_fst_meanLinearPairInvariant α₀ α₁ β₁ hsum
  exact (memLp_map_measure_iff
    (continuous_of_discreteTopology.comp continuous_fst).aestronglyMeasurable
    (measurable_pi_apply t).aemeasurable).mp hinv

/-- Second-coordinate observable `ω ↦ ((ω t).2 : ℝ)` belongs to
`L²(meanLinearPairPathMeasure α₀ α₁ β₁ hsum)` for every `t : ℤ`. -/
theorem memLp_snd_meanLinearPairPathMeasure (α₀ α₁ β₁ : ℝ≥0)
    (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2) (t : ℤ) :
    MemLp (fun ω : ℤ → ℕ × ℝ≥0 ↦ ((ω t).2 : ℝ)) 2
      (meanLinearPairPathMeasure α₀ α₁ β₁ hsum) := by
  have hinv : MemLp (fun s : ℕ × ℝ≥0 ↦ (s.2 : ℝ)) 2
      ((meanLinearPairPathMeasure α₀ α₁ β₁ hsum).map (fun ω ↦ ω t)) := by
    rw [map_eval_meanLinearPairPathMeasure α₀ α₁ β₁ hsum t]
    exact memLp_snd_meanLinearPairInvariant α₀ α₁ β₁ hsum
  exact (memLp_map_measure_iff
    (NNReal.continuous_coe.comp continuous_snd).aestronglyMeasurable
    (measurable_pi_apply t).aemeasurable).mp hinv

/-- Predictable Bell parameter process `lam_t(ω) = meanLinearStepParam α₀ α₁ β₁ (ω (t - 1))` on
`ℤ → ℕ × ℝ≥0`. -/
def meanLinearPairIntensity (α₀ α₁ β₁ : ℝ≥0) (t : ℤ) (ω : ℤ → ℕ × ℝ≥0) : ℝ≥0 :=
  meanLinearStepParam α₀ α₁ β₁ (ω (t - 1))

/-- Exact pointwise conditional-mean evaluation
`condMeanBell (meanLinearPairIntensity α₀ α₁ β₁) t ω = meanLinearNextMean α₀ α₁ β₁ (ω (t - 1))`. -/
@[grind =]
theorem condMeanBell_meanLinearPairIntensity (α₀ α₁ β₁ : ℝ≥0) (t : ℤ) (ω : ℤ → ℕ × ℝ≥0) :
    condMeanBell (meanLinearPairIntensity α₀ α₁ β₁) t ω =
      (meanLinearNextMean α₀ α₁ β₁ (ω (t - 1)) : ℝ) := by
  rw [condMeanBell_apply, meanLinearPairIntensity, meanLinearStepParam_apply, bellMeanInv_spec]

/-- Second-order (weak) stationarity of the count coordinate process `X t ω = ((ω t).1 : ℝ)` under
`meanLinearPairPathMeasure α₀ α₁ β₁ hsum`. -/
theorem isWeaklyStationary_meanLinearPairCount (α₀ α₁ β₁ : ℝ≥0)
    (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2) :
    IsWeaklyStationary (fun t (ω : ℤ → ℕ × ℝ≥0) ↦ ((ω t).1 : ℝ))
      (meanLinearPairPathMeasure α₀ α₁ β₁ hsum) := by
  let νZ := meanLinearPairPathMeasure α₀ α₁ β₁ hsum
  have hf_meas : Measurable (fun s : ℕ × ℝ≥0 ↦ (s.1 : ℝ)) :=
    (continuous_of_discreteTopology.comp continuous_fst).measurable
  rw [isWeaklyStationary_iff]
  refine ⟨fun t ↦ memLp_fst_meanLinearPairPathMeasure α₀ α₁ β₁ hsum t, fun t ↦ ?_, fun t s ↦ ?_⟩
  · have hm0 : ∫ p : ℕ × ℝ≥0, (p.1 : ℝ) ∂νZ.map (fun ω ↦ ω 0) = ∫ ω, ((ω 0).1 : ℝ) ∂νZ :=
      integral_map (measurable_pi_apply 0).aemeasurable hf_meas.aestronglyMeasurable
    have hmt : ∫ p : ℕ × ℝ≥0, (p.1 : ℝ) ∂νZ.map (fun ω ↦ ω t) = ∫ ω, ((ω t).1 : ℝ) ∂νZ :=
      integral_map (measurable_pi_apply t).aemeasurable hf_meas.aestronglyMeasurable
    rw [map_eval_meanLinearPairPathMeasure α₀ α₁ β₁ hsum 0] at hm0
    rw [map_eval_meanLinearPairPathMeasure α₀ α₁ β₁ hsum t] at hmt
    exact hmt.symm.trans hm0
  · let sh : (ℤ → ℕ × ℝ≥0) → (ℤ → ℕ × ℝ≥0) := fun ω u ↦ ω (u + s)
    have hsh : Measurable sh := Measurable.of_eval fun u ↦ measurable_pi_apply (u + s)
    have hcov := covariance_map_fun
      (X := fun ω : ℤ → ℕ × ℝ≥0 ↦ ((ω (t - s)).1 : ℝ))
      (Y := fun ω : ℤ → ℕ × ℝ≥0 ↦ ((ω 0).1 : ℝ))
      (Z := sh) (μ := νZ)
      (hf_meas.comp (measurable_pi_apply (t - s))).aestronglyMeasurable
      (hf_meas.comp (measurable_pi_apply 0)).aestronglyMeasurable hsh.aemeasurable
    rw [map_shift_meanLinearPairPathMeasure α₀ α₁ β₁ hsum s] at hcov
    simpa only [sh, sub_add_cancel, zero_add] using hcov.symm

/-- Second-order (weak) stationarity of the conditional mean process
`condMeanBell (meanLinearPairIntensity α₀ α₁ β₁)` under `meanLinearPairPathMeasure α₀ α₁ β₁ hsum`.
-/
theorem isWeaklyStationary_meanLinearPairCondMean (α₀ α₁ β₁ : ℝ≥0)
    (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2) :
    IsWeaklyStationary (condMeanBell (meanLinearPairIntensity α₀ α₁ β₁))
      (meanLinearPairPathMeasure α₀ α₁ β₁ hsum) := by
  let νZ := meanLinearPairPathMeasure α₀ α₁ β₁ hsum
  let g : ℕ × ℝ≥0 → ℝ := fun p ↦ (meanLinearNextMean α₀ α₁ β₁ p : ℝ)
  have hg_meas : Measurable g :=
    (NNReal.continuous_coe.comp (continuous_meanLinearNextMean α₀ α₁ β₁)).measurable
  have hZ_meas (u : ℤ) : Measurable (condMeanBell (meanLinearPairIntensity α₀ α₁ β₁) u) := by
    rw [show condMeanBell (meanLinearPairIntensity α₀ α₁ β₁) u = fun ω ↦ g (ω (u - 1)) from
      funext (condMeanBell_meanLinearPairIntensity α₀ α₁ β₁ u)]
    exact hg_meas.comp (measurable_pi_apply (u - 1))
  have hZ_mem (t : ℤ) : MemLp (condMeanBell (meanLinearPairIntensity α₀ α₁ β₁) t) 2 νZ := by
    have heq : condMeanBell (meanLinearPairIntensity α₀ α₁ β₁) t =
        fun ω : ℤ → ℕ × ℝ≥0 ↦ (α₀ : ℝ) + (α₁ : ℝ) * ((ω (t - 1)).1 : ℝ) +
          (β₁ : ℝ) * ((ω (t - 1)).2 : ℝ) := by
      ext ω
      rw [condMeanBell_meanLinearPairIntensity]
      simp [meanLinearNextMean_apply]
    rw [heq]
    exact ((memLp_const (α₀ : ℝ)).add
      ((memLp_fst_meanLinearPairPathMeasure α₀ α₁ β₁ hsum (t - 1)).const_mul (α₁ : ℝ))).add
      ((memLp_snd_meanLinearPairPathMeasure α₀ α₁ β₁ hsum (t - 1)).const_mul (β₁ : ℝ))
  rw [isWeaklyStationary_iff]
  refine ⟨hZ_mem, fun t ↦ ?_, fun t s ↦ ?_⟩
  · have hm0 : ∫ p : ℕ × ℝ≥0, g p ∂νZ.map (fun ω ↦ ω (0 - 1)) =
        ∫ ω, condMeanBell (meanLinearPairIntensity α₀ α₁ β₁) 0 ω ∂νZ := by
      simpa only [g, condMeanBell_meanLinearPairIntensity] using
        integral_map (measurable_pi_apply (0 - 1)).aemeasurable hg_meas.aestronglyMeasurable
    have hmt : ∫ p : ℕ × ℝ≥0, g p ∂νZ.map (fun ω ↦ ω (t - 1)) =
        ∫ ω, condMeanBell (meanLinearPairIntensity α₀ α₁ β₁) t ω ∂νZ := by
      simpa only [g, condMeanBell_meanLinearPairIntensity] using
        integral_map (measurable_pi_apply (t - 1)).aemeasurable hg_meas.aestronglyMeasurable
    rw [map_eval_meanLinearPairPathMeasure α₀ α₁ β₁ hsum (0 - 1)] at hm0
    rw [map_eval_meanLinearPairPathMeasure α₀ α₁ β₁ hsum (t - 1)] at hmt
    exact hmt.symm.trans hm0
  · let sh : (ℤ → ℕ × ℝ≥0) → (ℤ → ℕ × ℝ≥0) := fun ω u ↦ ω (u + s)
    have hsh : Measurable sh := Measurable.of_eval fun u ↦ measurable_pi_apply (u + s)
    have hcov := covariance_map_fun
      (X := condMeanBell (meanLinearPairIntensity α₀ α₁ β₁) (t - s))
      (Y := condMeanBell (meanLinearPairIntensity α₀ α₁ β₁) 0)
      (Z := sh) (μ := νZ)
      (hZ_meas (t - s)).aestronglyMeasurable (hZ_meas 0).aestronglyMeasurable hsh.aemeasurable
    rw [map_shift_meanLinearPairPathMeasure α₀ α₁ β₁ hsum s] at hcov
    have hcomp1 : (fun ω ↦ condMeanBell (meanLinearPairIntensity α₀ α₁ β₁) (t - s) (sh ω)) =
        condMeanBell (meanLinearPairIntensity α₀ α₁ β₁) t := by
      ext ω
      rw [condMeanBell_meanLinearPairIntensity, condMeanBell_meanLinearPairIntensity]
      dsimp only [sh]
      have hi1 : t - s - 1 + s = t - 1 := by omega
      rw [hi1]
    have hcomp2 : (fun ω ↦ condMeanBell (meanLinearPairIntensity α₀ α₁ β₁) 0 (sh ω)) =
        condMeanBell (meanLinearPairIntensity α₀ α₁ β₁) s := by
      ext ω
      rw [condMeanBell_meanLinearPairIntensity, condMeanBell_meanLinearPairIntensity]
      dsimp only [sh]
      have hi2 : (0 : ℤ) - 1 + s = s - 1 := by omega
      rw [hi2]
    rw [hcomp1, hcomp2] at hcov
    exact hcov.symm

private lemma condExp_singleton_meanLinearPairPathMeasure (α₀ α₁ β₁ : ℝ≥0)
    (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2) (t : ℤ) (k : ℕ) :
    (meanLinearPairPathMeasure α₀ α₁ β₁ hsum)[
        Set.indicator {ω : ℤ → ℕ × ℝ≥0 | (ω t).1 = k} (fun _ ↦ (1 : ℝ)) |
          Filtration.piLE (t - 1)] =ᵐ[meanLinearPairPathMeasure α₀ α₁ β₁ hsum]
      fun ω ↦ (bellMeasure (meanLinearPairIntensity α₀ α₁ β₁ t ω)).real {k} := by
  let νZ := meanLinearPairPathMeasure α₀ α₁ β₁ hsum
  let κ := meanLinearPairKernel α₀ α₁ β₁
  let invM := meanLinearPairInvariant α₀ α₁ β₁ hsum
  let Ak : Set (ℕ × ℝ≥0) := Prod.fst ⁻¹' ({k} : Set ℕ)
  have hAk : MeasurableSet Ak := (measurableSet_singleton k).preimage measurable_fst
  have hEv : MeasurableSet {ω : ℤ → ℕ × ℝ≥0 | (ω t).1 = k} :=
    hAk.preimage (measurable_pi_apply t)
  have hcond := condExp_indicator_of_forall_setLIntegral_eq (μ := νZ)
    (Filtration.piLE.le (t - 1)) hEv
    ((κ.measurable_coe hAk).comp
      (Filtration.adapted_piLE (X := fun _ : ℤ ↦ ℕ × ℝ≥0) (t - 1)))
    (fun _ ↦ prob_le_one) fun E hE ↦ by
      obtain ⟨B, hB, rfl⟩ := hE
      let fL : (ℤ → ℕ × ℝ≥0) → ℝ≥0∞ :=
        Set.indicator {ω : ℤ → ℕ × ℝ≥0 | (ω t).1 = k} (fun _ ↦ 1)
      let fR : (ℤ → ℕ × ℝ≥0) → ℝ≥0∞ := fun ω ↦ κ (ω (t - 1)) Ak
      let rLe := Preorder.restrictLe (π := fun _ : ℤ ↦ ℕ × ℝ≥0) (t - 1)
      have hrLe : Measurable rLe := Preorder.measurable_restrictLe (t - 1)
      let μL : Measure (Set.Iic (t - 1) → ℕ × ℝ≥0) := (νZ.withDensity fL).map rLe
      let μR : Measure (Set.Iic (t - 1) → ℕ × ℝ≥0) := (νZ.withDensity fR).map rLe
      have hwdL : IsFiniteMeasure (νZ.withDensity fL) :=
        isFiniteMeasure_withDensity_le_one νZ fun ω ↦ by
          by_cases hω : (ω t).1 = k <;> simp [fL, hω]
      have hwdR : IsFiniteMeasure (νZ.withDensity fR) :=
        isFiniteMeasure_withDensity_le_one νZ fun _ ↦ prob_le_one
      have hμL_fin : IsFiniteMeasure μL := Measure.isFiniteMeasure_map _ _
      have hμR_fin : IsFiniteMeasure μR := Measure.isFiniteMeasure_map _ _
      have hcyl_eq :
          ∀ C ∈ measurableCylinders (fun _ : Set.Iic (t - 1) ↦ ℕ × ℝ≥0), μL C = μR C := by
        intro C hC
        have hC_meas : MeasurableSet C := MeasurableSet.of_mem_measurableCylinders hC
        obtain ⟨J₀, S₀, hS₀, rfl⟩ := (mem_measurableCylinders C).mp hC
        let a : ℤ := min (t - 1) (minBoundFinsetPair (J₀.image Subtype.val))
        have ha_t : a ≤ t - 1 := min_le_left _ _
        have ha_J₀ : ∀ j ∈ J₀, a ≤ j.1 := fun j hj ↦
          (min_le_right _ _).trans
            (minBoundFinsetPair_le (Finset.mem_image_of_mem Subtype.val hj))
        let n : ℕ := (t - 1 - a).natAbs
        have han : a + (n : ℤ) = t - 1 := by omega
        have han1 : a + ((n : ℤ) + 1) = t := by omega
        let fromZ : (ℤ → ℕ × ℝ≥0) → (ℕ → ℕ × ℝ≥0) := fun ω m ↦ ω (a + (m : ℤ))
        have hfromZ : Measurable fromZ :=
          Measurable.of_eval fun m ↦ measurable_pi_apply (a + (m : ℤ))
        let projPre : (Fin (n + 1) → ℕ × ℝ≥0) → (J₀ → ℕ × ℝ≥0) := fun w j ↦
          w ⟨(j.1.1 - a).natAbs, by
            have hj_le : j.1.1 ≤ t - 1 := j.1.2
            have hj_ge : a ≤ j.1.1 := ha_J₀ j.1 j.2
            omega⟩
        have hA_nat : MeasurableSet (projPre ⁻¹' S₀) :=
          hS₀.preimage (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
        let E_nat : Set (ℕ → ℕ × ℝ≥0) :=
          (fun u (i : Fin (n + 1)) ↦ u i.1) ⁻¹' (projPre ⁻¹' S₀)
        have hE_nat_amb : MeasurableSet E_nat := hA_nat.preimage (by fun_prop)
        have hpre_cyl : rLe ⁻¹' cylinder J₀ S₀ = fromZ ⁻¹' E_nat := by
          ext ω
          simp only [Set.mem_preimage, mem_cylinder, E_nat, projPre, Finset.restrict_def, rLe,
            Preorder.restrictLe, fromZ]
          refine Iff.of_eq (congrArg (· ∈ S₀) (funext fun j ↦ ?_))
          have hj_ge : a ≤ j.1.1 := ha_J₀ j.1 j.2
          change ω j.1.1 = ω (a + ((j.1.1 - a).natAbs : ℤ)); congr 1; omega
        let gL : (ℕ → ℕ × ℝ≥0) → ℝ≥0∞ :=
          Set.indicator {u' : ℕ → ℕ × ℝ≥0 | u' (n + 1) ∈ Ak} (fun _ ↦ 1)
        have hgL : Measurable gL :=
          measurable_const.indicator (hAk.preimage (measurable_pi_apply (n + 1)))
        let gR : (ℕ → ℕ × ℝ≥0) → ℝ≥0∞ := fun u ↦ κ (u n) Ak
        have hgR : Measurable gR := (κ.measurable_coe hAk).comp (measurable_pi_apply n)
        have hmap_a : νZ.map fromZ = TauCeti.Probability.markovChainLaw invM κ :=
          map_fromZAt_meanLinearPairPathMeasure α₀ α₁ β₁ hsum a
        have hL_eval : μL (cylinder J₀ S₀) =
            ∫⁻ u in E_nat, gL u ∂TauCeti.Probability.markovChainLaw invM κ := by
          rw [Measure.map_apply hrLe hC_meas, withDensity_apply _ (hC_meas.preimage hrLe),
            hpre_cyl, ← hmap_a, setLIntegral_map hE_nat_amb hgL hfromZ]
          exact setLIntegral_congr_fun (hE_nat_amb.preimage hfromZ) fun ω _ ↦ by
            simp [fL, gL, Ak, fromZ, Set.indicator_apply, han1]
        have hR_eval : μR (cylinder J₀ S₀) =
            ∫⁻ u in E_nat, gR u ∂TauCeti.Probability.markovChainLaw invM κ := by
          rw [Measure.map_apply hrLe hC_meas, withDensity_apply _ (hC_meas.preimage hrLe),
            hpre_cyl, ← hmap_a, setLIntegral_map hE_nat_amb hgR hfromZ]
          exact setLIntegral_congr_fun (hE_nat_amb.preimage hfromZ) fun ω _ ↦ by
            simp [fR, gR, fromZ, han]
        rw [hL_eval, hR_eval]
        exact markovChainLaw_setLIntegral_next_mem invM κ n hA_nat hAk
      have hμ_eq : μL = μR :=
        ext_of_generate_finite (measurableCylinders (fun _ : Set.Iic (t - 1) ↦ ℕ × ℝ≥0))
          generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders hcyl_eq
          (hcyl_eq Set.univ (univ_mem_measurableCylinders _))
      have hB_eq : μL B = μR B := congrArg (fun m ↦ m B) hμ_eq
      rw [Measure.map_apply hrLe hB, withDensity_apply _ (hB.preimage hrLe),
        Measure.map_apply hrLe hB, withDensity_apply _ (hB.preimage hrLe)] at hB_eq
      exact hB_eq
  filter_upwards [hcond] with ω hω
  rw [hω, Function.comp_apply, ← measureReal_def]
  dsimp only [Measure.real, κ, meanLinearPairIntensity]
  rw [meanLinearPairKernel_apply, Measure.map_apply measurable_prodMk_right hAk]
  have hpre : (fun x' : ℕ ↦ (x', meanLinearNextMean α₀ α₁ β₁ (ω (t - 1)))) ⁻¹' Ak = {k} := by
    ext x'; simp [Ak]
  rw [hpre]

/-- For every `0 < α₀` and `(α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2`, the two-sided stationary process on
`(ℤ → ℕ × ℝ≥0, Filtration.piLE, meanLinearPairPathMeasure α₀ α₁ β₁ hsum)` satisfies
`IsMeanLinearBellIngarch 1 1 α₀ (fun _ ↦ α₁) (fun _ ↦ β₁)`. -/
theorem isMeanLinearBellIngarch_meanLinearPairProcess {α₀ α₁ β₁ : ℝ≥0} (hα₀ : 0 < α₀)
    (hsum : (α₁ : ℝ) + (β₁ : ℝ) ≤ 1 / 2) :
    IsMeanLinearBellIngarch 1 1 α₀ (fun _ ↦ α₁) (fun _ ↦ β₁)
      (Filtration.piLE (X := fun _ : ℤ ↦ ℕ × ℝ≥0))
      (fun t ω ↦ (ω t).1)
      (meanLinearPairIntensity α₀ α₁ β₁)
      (meanLinearPairPathMeasure α₀ α₁ β₁ hsum) := by
  rw [isMeanLinearBellIngarch_iff]
  refine ⟨⟨fun t ↦ measurable_fst.comp (Filtration.adapted_piLE (X := fun _ : ℤ ↦ ℕ × ℝ≥0) t),
    fun t ↦ (measurable_meanLinearStepParam α₀ α₁ β₁).comp
      (Filtration.adapted_piLE (X := fun _ : ℤ ↦ ℕ × ℝ≥0) (t - 1)),
    fun t ↦ Eventually.of_forall fun ω ↦ meanLinearStepParam_pos hα₀ α₁ β₁ (ω (t - 1)),
    fun t k ↦ condExp_singleton_meanLinearPairPathMeasure α₀ α₁ β₁ hsum t k⟩, fun t ↦ ?_⟩
  filter_upwards [snd_ae_eq_meanLinearNextMean α₀ α₁ β₁ hsum (t - 1)] with ω hω
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, CharP.cast_eq_zero, zero_add,
    Finset.sum_singleton]
  rw [condMeanBell_meanLinearPairIntensity, condMeanBell_meanLinearPairIntensity,
    meanLinearNextMean_apply, hω]
  simp

end Papers.arxiv_2311_11352
