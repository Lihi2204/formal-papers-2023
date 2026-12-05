module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Dang, Jasper C. H. Lee, Maoyuan Song,
   Paul Valiant, "Optimality in Mean Estimation: Beyond Worst-Case, Beyond Sub-Gaussian, and
   Beyond $1+\alpha$ Moments", arXiv:2311.12784, https://arxiv.org/abs/2311.12784. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Monotone
import TauCeti.MeasureTheory.Measure.Atom
import TauCeti.Probability.Cdf
import TauCeti.Probability.ConditionalProbability

/-!
# Trimmed Distributions and the Instance Error Function

Formalization of `def:trimmed` from Dang–Lee–Song–Valiant (`arXiv:2311.12784`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `IsFiniteMeanDist`, `IsAtomlessFiniteMeanDist`: real probability distributions with finite
  first moment, optionally assumed atomless (`NullSingletonClass`).
* `distMean`, `distStdDev`: mean and standard deviation of a measure on `ℝ`.
* `trimmingRadius`, `trimmedInterval`, `trimmedDist`: centered symmetric interval
  `[μ_p - r, μ_p + r]` capturing mass `1 - t` and the conditional distribution `p[|...]` on it.
* `stdTrimLevel`, `stdTrimmed`, `errorFn` (plus real-indexed `realTrimLevel`, `realErrorFn`):
  the standard `0.45 * log (1 / δ) / n`-trimmed distribution `p^*_{n,δ}` and instance error
  function `ε_{n,δ}(p)`.
-/

public section

namespace Papers.arxiv_2311_12784

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Distribution predicates -/

/-- A probability measure on `ℝ` with a finite first moment. -/
def IsFiniteMeanDist (p : Measure ℝ) : Prop := IsProbabilityMeasure p ∧ Integrable id p
/-- Simp characterization of `IsFiniteMeanDist`. -/
@[simp] theorem isFiniteMeanDist_iff (p : Measure ℝ) :
    IsFiniteMeanDist p ↔ IsProbabilityMeasure p ∧ Integrable id p := by rw [IsFiniteMeanDist]
/-- A finite-mean distribution is a probability measure. -/
theorem IsFiniteMeanDist.isProbabilityMeasure {p : Measure ℝ} (hp : IsFiniteMeanDist p) :
    IsProbabilityMeasure p := hp.1
/-- The identity map is integrable under a finite-mean distribution. -/
theorem IsFiniteMeanDist.integrable_id {p : Measure ℝ} (hp : IsFiniteMeanDist p) :
    Integrable id p := hp.2

/-- An atomless probability measure on `ℝ` with a finite first moment. -/
def IsAtomlessFiniteMeanDist (p : Measure ℝ) : Prop :=
  IsProbabilityMeasure p ∧ NullSingletonClass p ∧ Integrable id p
/-- Simp characterization of `IsAtomlessFiniteMeanDist`. -/
@[simp] theorem isAtomlessFiniteMeanDist_iff (p : Measure ℝ) :
    IsAtomlessFiniteMeanDist p ↔
      IsProbabilityMeasure p ∧ NullSingletonClass p ∧ Integrable id p := by
  rw [IsAtomlessFiniteMeanDist]
/-- An atomless finite-mean distribution is a probability measure. -/
theorem IsAtomlessFiniteMeanDist.isProbabilityMeasure {p : Measure ℝ}
    (hp : IsAtomlessFiniteMeanDist p) : IsProbabilityMeasure p := hp.1
/-- An atomless finite-mean distribution assigns zero mass to singletons. -/
theorem IsAtomlessFiniteMeanDist.nullSingletonClass {p : Measure ℝ}
    (hp : IsAtomlessFiniteMeanDist p) : NullSingletonClass p := hp.2.1
/-- The identity map is integrable under an atomless finite-mean distribution. -/
theorem IsAtomlessFiniteMeanDist.integrable_id {p : Measure ℝ}
    (hp : IsAtomlessFiniteMeanDist p) : Integrable id p := hp.2.2
/-- Every atomless finite-mean distribution has finite mean. -/
theorem IsAtomlessFiniteMeanDist.toIsFiniteMeanDist {p : Measure ℝ}
    (hp : IsAtomlessFiniteMeanDist p) : IsFiniteMeanDist p := ⟨hp.1, hp.2.2⟩

/-- Translation preserves `IsFiniteMeanDist`. -/
theorem isFiniteMeanDist_map_add_const {p : Measure ℝ} (hp : IsFiniteMeanDist p) (c : ℝ) :
    IsFiniteMeanDist (p.map (· + c)) :=
  have := hp.isProbabilityMeasure
  ⟨inferInstance, (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
    (hp.integrable_id.add (integrable_const c))⟩

/-- Negation preserves `IsFiniteMeanDist`. -/
theorem isFiniteMeanDist_map_neg {p : Measure ℝ} (hp : IsFiniteMeanDist p) :
    IsFiniteMeanDist (p.map (- ·)) :=
  have := hp.isProbabilityMeasure
  ⟨inferInstance, (integrable_map_measure (by fun_prop) (by fun_prop)).mpr hp.integrable_id.neg⟩

/-- Scaling preserves `IsFiniteMeanDist`. -/
theorem isFiniteMeanDist_map_const_mul {p : Measure ℝ} (hp : IsFiniteMeanDist p) (a : ℝ) :
    IsFiniteMeanDist (p.map (a * ·)) :=
  have := hp.isProbabilityMeasure
  ⟨inferInstance,
    (integrable_map_measure (by fun_prop) (by fun_prop)).mpr (hp.integrable_id.const_mul a)⟩

/-- Translation preserves `IsAtomlessFiniteMeanDist`. -/
theorem isAtomlessFiniteMeanDist_map_add_const {p : Measure ℝ}
    (hp : IsAtomlessFiniteMeanDist p) (c : ℝ) : IsAtomlessFiniteMeanDist (p.map (· + c)) :=
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  have hf := isFiniteMeanDist_map_add_const hp.toIsFiniteMeanDist c
  ⟨hf.1, Measure.nullSingletonClass_map_of_injective (by fun_prop) (add_left_injective c), hf.2⟩

/-- Negation preserves `IsAtomlessFiniteMeanDist`. -/
theorem isAtomlessFiniteMeanDist_map_neg {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p) :
    IsAtomlessFiniteMeanDist (p.map (- ·)) :=
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  have hf := isFiniteMeanDist_map_neg hp.toIsFiniteMeanDist
  ⟨hf.1, Measure.nullSingletonClass_map_of_injective (by fun_prop) neg_injective, hf.2⟩

/-- Nonzero scaling preserves `IsAtomlessFiniteMeanDist`. -/
theorem isAtomlessFiniteMeanDist_map_const_mul {p : Measure ℝ}
    (hp : IsAtomlessFiniteMeanDist p) {a : ℝ} (ha : a ≠ 0) :
    IsAtomlessFiniteMeanDist (p.map (a * ·)) :=
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  have hf := isFiniteMeanDist_map_const_mul hp.toIsFiniteMeanDist a
  ⟨hf.1, Measure.nullSingletonClass_map_of_injective (by fun_prop)
    (mul_right_injective₀ ha), hf.2⟩

/-! ### Mean and standard deviation -/

/-- The mean of a measure on `ℝ`. -/
noncomputable def distMean (p : Measure ℝ) : ℝ := ∫ x, x ∂p
/-- Defining equation for `distMean`. -/
theorem distMean_def (p : Measure ℝ) : distMean p = ∫ x, x ∂p := by rw [distMean]

/-- Translation shifts `distMean` by the translation constant. -/
theorem distMean_map_add_const {p : Measure ℝ} [IsProbabilityMeasure p] (hp : Integrable id p)
    (c : ℝ) : distMean (p.map (· + c)) = distMean p + c := by
  rw [distMean_def, distMean_def, integral_map (by fun_prop) (by fun_prop)]
  have hp' : Integrable (fun x : ℝ ↦ x) p := hp
  rw [integral_add hp' (integrable_const c), integral_const, probReal_univ, one_smul]

/-- Negation negates `distMean`. -/
theorem distMean_map_neg (p : Measure ℝ) : distMean (p.map (- ·)) = -distMean p := by
  rw [distMean_def, distMean_def, integral_map (by fun_prop) (by fun_prop), integral_neg]

/-- Scaling multiplies `distMean` by the scale factor. -/
theorem distMean_map_const_mul (p : Measure ℝ) (a : ℝ) :
    distMean (p.map (a * ·)) = a * distMean p := by
  rw [distMean_def, distMean_def, integral_map (by fun_prop) (by fun_prop), integral_const_mul]

/-- The standard deviation of a measure on `ℝ`. -/
noncomputable def distStdDev (p : Measure ℝ) : ℝ := Real.sqrt (variance id p)
/-- Defining equation for `distStdDev`. -/
theorem distStdDev_def (p : Measure ℝ) : distStdDev p = Real.sqrt (variance id p) := by
  rw [distStdDev]

/-- The standard deviation is nonnegative. -/
theorem distStdDev_nonneg (p : Measure ℝ) : 0 ≤ distStdDev p := Real.sqrt_nonneg _

/-- Squaring `distStdDev` recovers `variance id`. -/
@[simp] theorem distStdDev_sq (p : Measure ℝ) : distStdDev p ^ 2 = variance id p := by
  rw [distStdDev_def, Real.sq_sqrt (variance_nonneg id p)]

/-- Translation leaves `distStdDev` invariant. -/
theorem distStdDev_map_add_const {p : Measure ℝ} [IsProbabilityMeasure p] (c : ℝ) :
    distStdDev (p.map (· + c)) = distStdDev p := by
  rw [distStdDev_def, distStdDev_def, variance_map (by fun_prop) (by fun_prop),
    show (id ∘ fun x : ℝ ↦ x + c) = fun x ↦ id x + c from rfl, variance_add_const (by fun_prop)]

/-- Negation leaves `distStdDev` invariant. -/
theorem distStdDev_map_neg (p : Measure ℝ) : distStdDev (p.map (- ·)) = distStdDev p := by
  rw [distStdDev_def, distStdDev_def, variance_map (by fun_prop) (by fun_prop),
    show (id ∘ fun x : ℝ ↦ -x) = -id from rfl, variance_neg]

/-- Scaling multiplies `distStdDev` by `|a|`. -/
theorem distStdDev_map_const_mul_abs (p : Measure ℝ) (a : ℝ) :
    distStdDev (p.map (a * ·)) = |a| * distStdDev p := by
  rw [distStdDev_def, distStdDev_def, variance_map (by fun_prop) (by fun_prop),
    show (id ∘ fun x : ℝ ↦ a * x) = fun x ↦ a * id x from rfl, variance_const_mul,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

/-- Nonnegative scaling multiplies `distStdDev` by the scale factor. -/
theorem distStdDev_map_const_mul (p : Measure ℝ) {a : ℝ} (ha : 0 ≤ a) :
    distStdDev (p.map (a * ·)) = a * distStdDev p := by
  rw [distStdDev_map_const_mul_abs, abs_of_nonneg ha]

/-- Mean squared error around any center is at least the variance. -/
theorem variance_id_le_integral_sub_sq {q : Measure ℝ} [IsProbabilityMeasure q]
    (hq : MemLp id 2 q) (c : ℝ) : variance id q ≤ ∫ x, (x - c) ^ 2 ∂q := by
  have h1 : Integrable (fun x : ℝ ↦ x) q := hq.integrable one_le_two
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) q := hq.integrable_sq
  have hc : Integrable (fun x : ℝ ↦ 2 * c * x) q := h1.const_mul (2 * c)
  have hsub : Integrable (fun x : ℝ ↦ x ^ 2 - 2 * c * x) q := h2.sub hc
  have heq : ∫ x, (x - c) ^ 2 ∂q = ∫ x, ((x ^ 2 - 2 * c * x) + c ^ 2) ∂q :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  rw [heq, integral_add hsub (integrable_const _), integral_sub h2 hc, integral_const_mul,
    integral_const, probReal_univ, one_smul, variance_eq_sub hq]
  simp only [Pi.pow_apply, id_eq]; nlinarith [sq_nonneg ((∫ x, x ∂q) - c)]

/-! ### Trimming radius and trimmed interval -/

/-- The `t`-trimming radius of a distribution `p` around its mean. -/
noncomputable def trimmingRadius (p : Measure ℝ) (t : ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ 1 - t ≤ p.real (Icc (distMean p - r) (distMean p + r))}
/-- Defining equation for `trimmingRadius`. -/
theorem trimmingRadius_def (p : Measure ℝ) (t : ℝ) : trimmingRadius p t =
    sInf {r : ℝ | 0 ≤ r ∧ 1 - t ≤ p.real (Icc (distMean p - r) (distMean p + r))} := by
  rw [trimmingRadius]

/-- The symmetric interval around the mean used for `t`-trimming. -/
noncomputable def trimmedInterval (p : Measure ℝ) (t : ℝ) : Set ℝ :=
  Icc (distMean p - trimmingRadius p t) (distMean p + trimmingRadius p t)
/-- Defining equation for `trimmedInterval`. -/
theorem trimmedInterval_def (p : Measure ℝ) (t : ℝ) : trimmedInterval p t =
    Icc (distMean p - trimmingRadius p t) (distMean p + trimmingRadius p t) := by
  rw [trimmedInterval]

/-- The trimmed interval is measurable. -/
@[simp] theorem measurableSet_trimmedInterval (p : Measure ℝ) (t : ℝ) :
    MeasurableSet (trimmedInterval p t) := by rw [trimmedInterval_def]; exact measurableSet_Icc

/-- The trimming radius is always nonnegative. -/
theorem trimmingRadius_nonneg (p : Measure ℝ) (t : ℝ) : 0 ≤ trimmingRadius p t := by
  rw [trimmingRadius_def]; exact Real.sInf_nonneg fun _ hr ↦ hr.1

/-- Any radius capturing at least `1 - t` mass upper-bounds `trimmingRadius`. -/
theorem trimmingRadius_le_of_le_measureReal (p : Measure ℝ) {t r : ℝ} (hr : 0 ≤ r)
    (hm : 1 - t ≤ p.real (Icc (distMean p - r) (distMean p + r))) : trimmingRadius p t ≤ r := by
  rw [trimmingRadius_def]; exact csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hr, hm⟩

private theorem measureReal_Icc_symm_eq_cdf_sub (p : Measure ℝ) [IsProbabilityMeasure p]
    [NullSingletonClass p] {μ r : ℝ} (hr : 0 ≤ r) :
    p.real (Icc (μ - r) (μ + r)) = cdf p (μ + r) - cdf p (μ - r) := by
  rw [measureReal_congr (Ioc_ae_eq_Icc.symm), Measure.measureReal_Ioc_eq_cdf_sub p (by linarith)]

private theorem continuous_cdf_symm (p : Measure ℝ) [IsProbabilityMeasure p]
    [NullSingletonClass p] (μ : ℝ) : Continuous fun r : ℝ ↦ cdf p (μ + r) - cdf p (μ - r) :=
  let hc := Measure.continuous_cdf_of_noAtoms p
  (hc.comp (continuous_const.add continuous_id)).sub
    (hc.comp (continuous_const.sub continuous_id))

private theorem trimmingSet_nonempty (p : Measure ℝ) [IsProbabilityMeasure p]
    [NullSingletonClass p] {t : ℝ} (ht0 : 0 < t) :
    {r : ℝ | 0 ≤ r ∧ 1 - t ≤ p.real (Icc (distMean p - r) (distMean p + r))}.Nonempty := by
  have hbot : Filter.Tendsto (fun r : ℝ ↦ distMean p - r) Filter.atTop Filter.atBot :=
    Filter.tendsto_atBot.2 fun b ↦
      Filter.eventually_atTop.2 ⟨distMean p - b, fun _ _ ↦ by linarith⟩
  have htop : Filter.Tendsto (fun r : ℝ ↦ cdf p (distMean p + r) - cdf p (distMean p - r))
      Filter.atTop (𝓝 (1 - 0)) :=
    ((tendsto_cdf_atTop p).comp (Filter.tendsto_atTop_add_const_left _ _ Filter.tendsto_id)).sub
      ((tendsto_cdf_atBot p).comp hbot)
  rw [sub_zero] at htop
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
    (htop.eventually (eventually_gt_nhds (by linarith : 1 - t < 1)))
  refine ⟨max R 0, le_max_right _ _, ?_⟩
  rw [measureReal_Icc_symm_eq_cdf_sub p (le_max_right _ _)]
  exact (hR (max R 0) (le_max_left _ _)).le

private theorem trimmingSet_isClosed (p : Measure ℝ) [IsProbabilityMeasure p]
    [NullSingletonClass p] (t : ℝ) :
    IsClosed {r : ℝ | 0 ≤ r ∧ 1 - t ≤ p.real (Icc (distMean p - r) (distMean p + r))} := by
  have hEq :
      {r : ℝ | 0 ≤ r ∧ 1 - t ≤ p.real (Icc (distMean p - r) (distMean p + r))} =
        Ici 0 ∩ (fun r : ℝ ↦ cdf p (distMean p + r) - cdf p (distMean p - r)) ⁻¹'
          Ici (1 - t) := by
    ext r; simp only [mem_ofPred_eq, mem_inter_iff, mem_Ici, mem_preimage]
    exact ⟨fun ⟨hr, hm⟩ ↦ ⟨hr, by rwa [← measureReal_Icc_symm_eq_cdf_sub p hr]⟩,
      fun ⟨hr, hm⟩ ↦ ⟨hr, by rwa [measureReal_Icc_symm_eq_cdf_sub p hr]⟩⟩
  rw [hEq]; exact isClosed_Ici.inter (isClosed_Ici.preimage (continuous_cdf_symm p (distMean p)))

private theorem trimmingRadius_mem_trimmingSet {p : Measure ℝ} [IsProbabilityMeasure p]
    [NullSingletonClass p] {t : ℝ} (ht0 : 0 < t) : trimmingRadius p t ∈
    {r : ℝ | 0 ≤ r ∧ 1 - t ≤ p.real (Icc (distMean p - r) (distMean p + r))} := by
  rw [trimmingRadius_def]
  exact (trimmingSet_isClosed p t).csInf_mem (trimmingSet_nonempty p ht0) ⟨0, fun _ h ↦ h.1⟩

/-- For an atomless probability measure and `t ∈ (0, 1)`, the trimming radius is positive. -/
theorem trimmingRadius_pos {p : Measure ℝ} [IsProbabilityMeasure p] [NullSingletonClass p]
    {t : ℝ} (ht : t ∈ Ioo 0 1) : 0 < trimmingRadius p t := by
  have hmem := trimmingRadius_mem_trimmingSet (p := p) ht.1
  refine lt_of_le_of_ne hmem.1 (fun h0 ↦ ?_)
  have hz :
      p.real (Icc (distMean p - trimmingRadius p t) (distMean p + trimmingRadius p t)) = 0 := by
    rw [← h0, sub_zero, add_zero, Icc_self, Measure.real, measure_singleton (distMean p),
      ENNReal.toReal_zero]
  linarith [hmem.2, ht.2]

/-- The closed interval of radius `trimmingRadius p t` has exact mass `1 - t`. -/
theorem measureReal_Icc_trimmingRadius {p : Measure ℝ} [IsProbabilityMeasure p]
    [NullSingletonClass p] {t : ℝ} (ht : t ∈ Ioo 0 1) :
    p.real (Icc (distMean p - trimmingRadius p t) (distMean p + trimmingRadius p t)) = 1 - t := by
  have hmem := trimmingRadius_mem_trimmingSet (p := p) ht.1
  refine le_antisymm ?_ hmem.2
  by_contra hlt; push Not at hlt; set r₀ := trimmingRadius p t
  have hr₀ : 0 < r₀ := trimmingRadius_pos ht
  have hlt_cdf : 1 - t < cdf p (distMean p + r₀) - cdf p (distMean p - r₀) := by
    rwa [← measureReal_Icc_symm_eq_cdf_sub p hr₀.le]
  obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhds_nhds.mp
    ((continuous_cdf_symm p (distMean p)).continuousAt (x := r₀))
    ((cdf p (distMean p + r₀) - cdf p (distMean p - r₀)) - (1 - t)) (sub_pos.mpr hlt_cdf)
  set ε := min (δ / 2) (r₀ / 2); have hε0 : 0 < ε := lt_min (half_pos hδ0) (half_pos hr₀)
  have hdist : dist (r₀ - ε) r₀ < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [min_le_left (δ / 2) (r₀ / 2)]
  have hval := hδ (x := r₀ - ε) hdist; rw [Real.dist_eq, abs_lt] at hval
  have hr'_nonneg : 0 ≤ r₀ - ε := by linarith [min_le_right (δ / 2) (r₀ / 2)]
  have hr'_mass : 1 - t ≤ p.real (Icc (distMean p - (r₀ - ε)) (distMean p + (r₀ - ε))) := by
    rw [measureReal_Icc_symm_eq_cdf_sub p hr'_nonneg]; linarith
  linarith [trimmingRadius_le_of_le_measureReal p hr'_nonneg hr'_mass]

/-- `trimmedInterval p t` has exact real mass `1 - t`. -/
theorem measureReal_trimmedInterval {p : Measure ℝ} [IsProbabilityMeasure p]
    [NullSingletonClass p] {t : ℝ} (ht : t ∈ Ioo 0 1) : p.real (trimmedInterval p t) = 1 - t := by
  rw [trimmedInterval_def, measureReal_Icc_trimmingRadius ht]

/-- The closed interval of radius `trimmingRadius p t` has measure `ENNReal.ofReal (1 - t)`. -/
theorem measure_Icc_trimmingRadius {p : Measure ℝ} [IsProbabilityMeasure p]
    [NullSingletonClass p] {t : ℝ} (ht : t ∈ Ioo 0 1) :
    p (Icc (distMean p - trimmingRadius p t) (distMean p + trimmingRadius p t)) =
      ENNReal.ofReal (1 - t) := by
  rw [← ofReal_measureReal (measure_ne_top p _), measureReal_Icc_trimmingRadius ht]

/-- `trimmedInterval p t` has measure `ENNReal.ofReal (1 - t)`. -/
theorem measure_trimmedInterval {p : Measure ℝ} [IsProbabilityMeasure p]
    [NullSingletonClass p] {t : ℝ} (ht : t ∈ Ioo 0 1) :
    p (trimmedInterval p t) = ENNReal.ofReal (1 - t) := by
  rw [trimmedInterval_def, measure_Icc_trimmingRadius ht]

/-- The complement of the trimming interval has real mass `t`. -/
theorem measureReal_compl_Icc_trimmingRadius {p : Measure ℝ} [IsProbabilityMeasure p]
    [NullSingletonClass p] {t : ℝ} (ht : t ∈ Ioo 0 1) :
    p.real (Icc (distMean p - trimmingRadius p t) (distMean p + trimmingRadius p t))ᶜ = t := by
  rw [probReal_compl_eq_one_sub measurableSet_Icc, measureReal_Icc_trimmingRadius ht]; ring

/-- The complement of `trimmedInterval p t` has real mass `t`. -/
theorem measureReal_compl_trimmedInterval {p : Measure ℝ} [IsProbabilityMeasure p]
    [NullSingletonClass p] {t : ℝ} (ht : t ∈ Ioo 0 1) : p.real (trimmedInterval p t)ᶜ = t := by
  rw [trimmedInterval_def, measureReal_compl_Icc_trimmingRadius ht]

/-- The complement of `trimmedInterval p t` has measure `ENNReal.ofReal t`. -/
theorem measure_compl_trimmedInterval {p : Measure ℝ} [IsProbabilityMeasure p]
    [NullSingletonClass p] {t : ℝ} (ht : t ∈ Ioo 0 1) :
    p (trimmedInterval p t)ᶜ = ENNReal.ofReal t := by
  rw [← ofReal_measureReal (measure_ne_top p _), measureReal_compl_trimmedInterval ht]

/-- Any radius `< trimmingRadius p t` captures strictly less than `1 - t` mass. -/
theorem measureReal_Icc_lt_of_lt_trimmingRadius (p : Measure ℝ) {t r : ℝ} (ht : t < 1)
    (hr : r < trimmingRadius p t) : p.real (Icc (distMean p - r) (distMean p + r)) < 1 - t := by
  by_cases hr0 : 0 ≤ r
  · by_contra hle; exact hr.not_ge (trimmingRadius_le_of_le_measureReal p hr0 (not_lt.mp hle))
  · rw [Icc_eq_empty (by linarith), measureReal_empty]; linarith

/-- The complement of any interval with radius `< trimmingRadius p t` has mass `> t`. -/
theorem lt_measureReal_compl_Icc_of_lt_trimmingRadius {p : Measure ℝ} [IsProbabilityMeasure p]
    {t r : ℝ} (ht : t < 1) (hr : r < trimmingRadius p t) :
    t < p.real (Icc (distMean p - r) (distMean p + r))ᶜ := by
  rw [probReal_compl_eq_one_sub measurableSet_Icc]
  linarith [measureReal_Icc_lt_of_lt_trimmingRadius p ht hr]

private theorem preimage_add_const_Icc (μ c r : ℝ) :
    (· + c) ⁻¹' Icc (μ + c - r) (μ + c + r) = Icc (μ - r) (μ + r) := by
  ext x; simp only [mem_preimage, mem_Icc]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

private theorem preimage_neg_Icc (μ r : ℝ) :
    (- ·) ⁻¹' Icc (-μ - r) (-μ + r) = Icc (μ - r) (μ + r) := by
  ext x; simp only [mem_preimage, mem_Icc]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

private theorem preimage_const_mul_Icc {a : ℝ} (ha : 0 < a) (μ r : ℝ) :
    (a * ·) ⁻¹' Icc (a * μ - r) (a * μ + r) = Icc (μ - r / a) (μ + r / a) := by
  ext x; simp only [mem_preimage, mem_Icc]; have hd := div_mul_cancel₀ r ha.ne'
  exact ⟨fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩

/-- Translation leaves `trimmingRadius` invariant. -/
theorem trimmingRadius_map_add_const {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : Integrable id p) (t c : ℝ) : trimmingRadius (p.map (· + c)) t = trimmingRadius p t := by
  simp only [trimmingRadius_def, distMean_map_add_const hp c]; congr 1; ext r
  simp only [mem_ofPred_eq]
  rw [map_measureReal_apply (by fun_prop) measurableSet_Icc, preimage_add_const_Icc]

/-- Negation leaves `trimmingRadius` invariant. -/
theorem trimmingRadius_map_neg (p : Measure ℝ) (t : ℝ) :
    trimmingRadius (p.map (- ·)) t = trimmingRadius p t := by
  simp only [trimmingRadius_def, distMean_map_neg]; congr 1; ext r; simp only [mem_ofPred_eq]
  rw [map_measureReal_apply (by fun_prop) measurableSet_Icc, preimage_neg_Icc]

/-- Positive scaling multiplies `trimmingRadius` by the scale factor. -/
theorem trimmingRadius_map_const_mul (p : Measure ℝ) (t : ℝ) {a : ℝ} (ha : 0 < a) :
    trimmingRadius (p.map (a * ·)) t = a * trimmingRadius p t := by
  set S := {r : ℝ | 0 ≤ r ∧ 1 - t ≤ p.real (Icc (distMean p - r) (distMean p + r))}
  set T := {r : ℝ | 0 ≤ r ∧ 1 - t ≤ (p.map (a * ·)).real
    (Icc (distMean (p.map (a * ·)) - r) (distMean (p.map (a * ·)) + r))}
  have hT_eq : T = (a * ·) '' S := by
    ext r; simp only [T, S, mem_ofPred_eq, mem_image, distMean_map_const_mul]
    rw [map_measureReal_apply (by fun_prop) measurableSet_Icc, preimage_const_mul_Icc ha]
    exact ⟨fun ⟨hr, hm⟩ ↦ ⟨r / a, ⟨div_nonneg hr ha.le, hm⟩, mul_div_cancel₀ r ha.ne'⟩,
      fun ⟨s, ⟨hs, hm⟩, hsr⟩ ↦ hsr ▸ ⟨mul_nonneg ha.le hs,
        by simpa [mul_div_cancel_left₀ s ha.ne'] using hm⟩⟩
  simp only [trimmingRadius_def]; change sInf T = a * sInf S; rw [hT_eq]
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · refine le_antisymm ?_ (le_csInf (hS.image (a * ·)) fun _ hy ↦ by
      rcases hy with ⟨u, hu, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le ⟨0, fun _ h ↦ h.1⟩ hu) ha.le)
    rw [← div_le_iff₀' ha]; refine le_csInf hS fun u hu ↦ ?_; rw [div_le_iff₀' ha]
    exact csInf_le ⟨0, by rintro _ ⟨v, hv, rfl⟩; exact mul_nonneg ha.le hv.1⟩ ⟨u, hu, rfl⟩

/-- Preimage of the translated trimmed interval equals the original trimmed interval. -/
theorem preimage_add_const_trimmedInterval {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : Integrable id p) (t c : ℝ) :
    (· + c) ⁻¹' trimmedInterval (p.map (· + c)) t = trimmedInterval p t := by
  simp only [trimmedInterval_def, distMean_map_add_const hp c,
    trimmingRadius_map_add_const hp t c, preimage_add_const_Icc]

/-- Preimage of the reflected trimmed interval equals the original trimmed interval. -/
theorem preimage_neg_trimmedInterval (p : Measure ℝ) (t : ℝ) :
    (- ·) ⁻¹' trimmedInterval (p.map (- ·)) t = trimmedInterval p t := by
  simp only [trimmedInterval_def, distMean_map_neg, trimmingRadius_map_neg, preimage_neg_Icc]

/-- Preimage of the scaled trimmed interval equals the original trimmed interval. -/
theorem preimage_const_mul_trimmedInterval (p : Measure ℝ) (t : ℝ) {a : ℝ} (ha : 0 < a) :
    (a * ·) ⁻¹' trimmedInterval (p.map (a * ·)) t = trimmedInterval p t := by
  simp only [trimmedInterval_def, distMean_map_const_mul, trimmingRadius_map_const_mul p t ha,
    preimage_const_mul_Icc ha, mul_div_cancel_left₀ _ ha.ne']

/-! ### The trimmed distribution -/

/-- The `t`-trimmed distribution `p[|trimmedInterval p t]`. -/
noncomputable def trimmedDist (p : Measure ℝ) (t : ℝ) : Measure ℝ := p[|trimmedInterval p t]
/-- Defining equation for `trimmedDist`. -/
theorem trimmedDist_def (p : Measure ℝ) (t : ℝ) : trimmedDist p t = p[|trimmedInterval p t] := by
  rw [trimmedDist]

/-- `trimmedDist p t` is always a zero-or-probability measure. -/
instance isZeroOrProbabilityMeasure_trimmedDist (p : Measure ℝ) (t : ℝ) :
    IsZeroOrProbabilityMeasure (trimmedDist p t) := by rw [trimmedDist_def]; infer_instance

/-- `trimmedDist p t` is absolutely continuous with respect to `p`. -/
theorem trimmedDist_absolutelyContinuous (p : Measure ℝ) (t : ℝ) : trimmedDist p t ≪ p := by
  rw [trimmedDist_def]; exact cond_absolutelyContinuous

/-- `trimmedDist` preserves `NullSingletonClass`. -/
instance nullSingletonClass_trimmedDist (p : Measure ℝ) [NullSingletonClass p] (t : ℝ) :
    NullSingletonClass (trimmedDist p t) :=
  ⟨fun x ↦ trimmedDist_absolutelyContinuous p t (measure_singleton x)⟩

/-- For atomless `p` and `t ∈ (0, 1)`, `trimmedDist p t` is a probability measure. -/
theorem isProbabilityMeasure_trimmedDist {p : Measure ℝ} [IsProbabilityMeasure p]
    [NullSingletonClass p] {t : ℝ} (ht : t ∈ Ioo 0 1) :
    IsProbabilityMeasure (trimmedDist p t) := by
  rw [trimmedDist_def]; refine cond_isProbabilityMeasure ?_
  rw [measure_trimmedInterval ht]; simp [ht.2]

/-- `trimmedDist p t` equals `(ENNReal.ofReal (1 - t))⁻¹ • p.restrict (trimmedInterval p t)`. -/
theorem trimmedDist_eq_smul_restrict {p : Measure ℝ} [IsProbabilityMeasure p]
    [NullSingletonClass p] {t : ℝ} (ht : t ∈ Ioo 0 1) :
    trimmedDist p t = (ENNReal.ofReal (1 - t))⁻¹ • p.restrict (trimmedInterval p t) := by
  rw [trimmedDist_def, ProbabilityTheory.cond, measure_trimmedInterval ht]

/-- Measure evaluation for `trimmedDist p t`. -/
theorem trimmedDist_apply {p : Measure ℝ} [IsProbabilityMeasure p] [NullSingletonClass p]
    {t : ℝ} (ht : t ∈ Ioo 0 1) (s : Set ℝ) :
    trimmedDist p t s = (ENNReal.ofReal (1 - t))⁻¹ * p (trimmedInterval p t ∩ s) := by
  rw [trimmedDist_def, cond_apply (measurableSet_trimmedInterval p t), measure_trimmedInterval ht]

/-- Real-valued measure evaluation for `trimmedDist p t`. -/
theorem trimmedDist_real_apply {p : Measure ℝ} [IsProbabilityMeasure p] [NullSingletonClass p]
    {t : ℝ} (ht : t ∈ Ioo 0 1) (s : Set ℝ) :
    (trimmedDist p t).real s = p.real (trimmedInterval p t ∩ s) / (1 - t) := by
  rw [Measure.real, trimmedDist_apply ht, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by linarith [ht.2]), inv_mul_eq_div]; rfl

/-- `trimmedDist p t` is dominated by `(ENNReal.ofReal (1 - t))⁻¹ • p`. -/
theorem trimmedDist_le_inv_smul {p : Measure ℝ} [IsProbabilityMeasure p] [NullSingletonClass p]
    {t : ℝ} (ht : t ∈ Ioo 0 1) : trimmedDist p t ≤ (ENNReal.ofReal (1 - t))⁻¹ • p := by
  rw [trimmedDist_eq_smul_restrict ht]
  exact Measure.le_iff.mpr fun s _ ↦ by
    simp only [smul_apply, smul_eq_mul]; exact mul_le_mul_right (Measure.restrict_le_self s) _

/-- Indicator form of the Radon–Nikodym derivative of `trimmedDist p t` with respect to `p`. -/
theorem rnDeriv_trimmedDist_ae_indicator {p : Measure ℝ} [IsProbabilityMeasure p]
    [NullSingletonClass p] {t : ℝ} (ht : t ∈ Ioo 0 1) : (trimmedDist p t).rnDeriv p =ᵐ[p]
      (trimmedInterval p t).indicator (fun _ ↦ (ENNReal.ofReal (1 - t))⁻¹) := by
  rw [trimmedDist_eq_smul_restrict ht, ← withDensity_const,
    ← withDensity_indicator (measurableSet_trimmedInterval p t)]
  exact Measure.rnDeriv_withDensity p
    (measurable_const.indicator (measurableSet_trimmedInterval p t))

/-- Radon–Nikodym derivative of `trimmedDist p t` on and off `trimmedInterval p t`. -/
theorem rnDeriv_trimmedDist_ae {p : Measure ℝ} [IsProbabilityMeasure p] [NullSingletonClass p]
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ∀ᵐ x ∂p,
      (x ∈ trimmedInterval p t → (trimmedDist p t).rnDeriv p x = (ENNReal.ofReal (1 - t))⁻¹) ∧
      (x ∉ trimmedInterval p t → (trimmedDist p t).rnDeriv p x = 0) := by
  filter_upwards [rnDeriv_trimmedDist_ae_indicator ht] with x hx
  rw [hx]
  exact ⟨fun h ↦ Set.indicator_of_mem h _, fun h ↦ Set.indicator_of_notMem h _⟩

/-- Upper bound on the Radon–Nikodym derivative of `trimmedDist p t`. -/
theorem rnDeriv_trimmedDist_le {p : Measure ℝ} [IsProbabilityMeasure p] [NullSingletonClass p]
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ∀ᵐ x ∂p, (trimmedDist p t).rnDeriv p x ≤ (ENNReal.ofReal (1 - t))⁻¹ := by
  filter_upwards [rnDeriv_trimmedDist_ae_indicator ht] with x hx
  rw [hx]; exact Set.indicator_apply_le fun _ ↦ le_rfl

/-- Almost every sample of `trimmedDist p t` lies in `trimmedInterval p t`. -/
theorem ae_mem_trimmedInterval_trimmedDist (p : Measure ℝ) (t : ℝ) :
    ∀ᵐ x ∂trimmedDist p t, x ∈ trimmedInterval p t := by
  rw [trimmedDist_def]; exact ae_cond_mem (measurableSet_trimmedInterval p t)

/-- The identity map is in `L²` under `trimmedDist p t`. -/
theorem memLp_id_trimmedDist (p : Measure ℝ) (t : ℝ) : MemLp id 2 (trimmedDist p t) := by
  refine MemLp.of_bound (by fun_prop) (|distMean p| + trimmingRadius p t) ?_
  filter_upwards [ae_mem_trimmedInterval_trimmedDist p t] with x hx
  rw [trimmedInterval_def, mem_Icc] at hx; rw [id_eq, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [le_abs_self (distMean p), neg_le_abs (distMean p)]

/-- The identity map is integrable under `trimmedDist p t`. -/
theorem integrable_id_trimmedDist (p : Measure ℝ) (t : ℝ) : Integrable id (trimmedDist p t) :=
  (memLp_id_trimmedDist p t).integrable one_le_two

/-- `trimmedDist p t` has strictly positive variance when `p` is atomless and `t ∈ (0, 1)`. -/
theorem variance_pos_trimmedDist {p : Measure ℝ} [IsProbabilityMeasure p] [NullSingletonClass p]
    {t : ℝ} (ht : t ∈ Ioo 0 1) : 0 < variance id (trimmedDist p t) := by
  have : IsProbabilityMeasure (trimmedDist p t) := isProbabilityMeasure_trimmedDist ht
  refine lt_of_le_of_ne (variance_nonneg id _) fun h0 ↦ ?_
  have hae := ae_eq_integral_of_variance_eq_zero (memLp_id_trimmedDist p t) h0.symm
  set m := ∫ x, x ∂trimmedDist p t
  have hnull : trimmedDist p t {m}ᶜ = 0 := by
    rw [ae_iff] at hae; convert hae using 2; ext x; simp [m]
  exact absurd ((prob_compl_eq_zero_iff (measurableSet_singleton m)).mp hnull)
    (by rw [measure_singleton m]; exact zero_ne_one)

/-- `trimmedDist p t` has strictly positive standard deviation for atomless `p`, `t ∈ (0, 1)`. -/
theorem distStdDev_pos_trimmedDist {p : Measure ℝ} [IsProbabilityMeasure p] [NullSingletonClass p]
    {t : ℝ} (ht : t ∈ Ioo 0 1) : 0 < distStdDev (trimmedDist p t) := by
  rw [distStdDev_def]; exact Real.sqrt_pos.mpr (variance_pos_trimmedDist ht)

/-- The standard deviation of `trimmedDist p t` is at most `trimmingRadius p t`. -/
theorem distStdDev_trimmedDist_le_trimmingRadius {p : Measure ℝ} [IsProbabilityMeasure p]
    [NullSingletonClass p] {t : ℝ} (ht : t ∈ Ioo 0 1) :
    distStdDev (trimmedDist p t) ≤ trimmingRadius p t := by
  have : IsProbabilityMeasure (trimmedDist p t) := isProbabilityMeasure_trimmedDist ht
  have hbd : ∀ᵐ x ∂trimmedDist p t,
      id x ∈ Icc (distMean p - trimmingRadius p t) (distMean p + trimmingRadius p t) := by
    simpa only [id_eq, trimmedInterval_def] using ae_mem_trimmedInterval_trimmedDist p t
  have hle := variance_le_sq_of_bounded hbd measurable_id.aemeasurable
  rw [show ((distMean p + trimmingRadius p t) - (distMean p - trimmingRadius p t)) / 2 =
    trimmingRadius p t by ring] at hle
  rw [distStdDev_def]; exact Real.sqrt_le_iff.mpr ⟨trimmingRadius_nonneg p t, hle⟩

/-- The trimmed mean stays within `trimmingRadius p t` of `distMean p`. -/
theorem distMean_trimmedDist_sub_le_trimmingRadius {p : Measure ℝ} [IsProbabilityMeasure p]
    [NullSingletonClass p] {t : ℝ} (ht : t ∈ Ioo 0 1) :
    |distMean (trimmedDist p t) - distMean p| ≤ trimmingRadius p t := by
  have : IsProbabilityMeasure (trimmedDist p t) := isProbabilityMeasure_trimmedDist ht
  have hint : Integrable id (trimmedDist p t) := integrable_id_trimmedDist p t
  have hconst : ∀ c : ℝ, c = ∫ _, c ∂trimmedDist p t := fun c ↦ by
    rw [integral_const, probReal_univ, one_smul]
  rw [distMean_def (trimmedDist p t)]; refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr ?_,
    sub_le_iff_le_add'.mpr ?_⟩
  · rw [add_comm, hconst (distMean p + trimmingRadius p t)]
    exact integral_mono_ae hint (integrable_const _) (by
      filter_upwards [ae_mem_trimmedInterval_trimmedDist p t] with x hx
      rw [trimmedInterval_def] at hx; exact hx.2)
  · linarith [show distMean p - trimmingRadius p t ≤ ∫ x, x ∂trimmedDist p t from by
      rw [hconst (distMean p - trimmingRadius p t)]
      exact integral_mono_ae (integrable_const _) hint (by
        filter_upwards [ae_mem_trimmedInterval_trimmedDist p t] with x hx
        rw [trimmedInterval_def] at hx; exact hx.1)]

/-- Integration against `trimmedDist p t` rescales the set integral on `trimmedInterval p t`. -/
theorem integral_trimmedDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Measure ℝ} [IsProbabilityMeasure p] [NullSingletonClass p] {t : ℝ} (ht : t ∈ Ioo 0 1)
    (f : ℝ → E) : ∫ x, f x ∂trimmedDist p t = (1 - t)⁻¹ • ∫ x in trimmedInterval p t, f x ∂p := by
  rw [trimmedDist_eq_smul_restrict ht, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by linarith [ht.2])]

/-- Mean shift identity relating `distMean p - distMean (trimmedDist p t)` to the exterior
tail integral. -/
theorem distMean_sub_trimmedDist_eq_setIntegral {p : Measure ℝ} [IsProbabilityMeasure p]
    [NullSingletonClass p] (hp : Integrable id p) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    (1 - t) * (distMean p - distMean (trimmedDist p t)) =
      ∫ x in (trimmedInterval p t)ᶜ, (x - distMean p) ∂p := by
  have : IsProbabilityMeasure (trimmedDist p t) := isProbabilityMeasure_trimmedDist ht
  have hp' : Integrable (fun x : ℝ ↦ x) p := hp
  have hti : Integrable (fun x : ℝ ↦ x) (trimmedDist p t) := integrable_id_trimmedDist p t
  have hsub : Integrable (fun x : ℝ ↦ x - distMean p) p := hp'.sub (integrable_const _)
  have hzero : ∫ x, (x - distMean p) ∂p = 0 := by
    rw [integral_sub hp' (integrable_const _), integral_const, probReal_univ, one_smul,
      ← distMean_def, sub_self]
  have hsplit := integral_add_compl (measurableSet_trimmedInterval p t) hsub; rw [hzero] at hsplit
  have htrim : (1 - t)⁻¹ * ∫ x in trimmedInterval p t, (x - distMean p) ∂p =
      distMean (trimmedDist p t) - distMean p := by
    rw [← smul_eq_mul, ← integral_trimmedDist ht, integral_sub hti (integrable_const _),
      integral_const, probReal_univ, one_smul, ← distMean_def]
  have h1t : (1 - t : ℝ) ≠ 0 := by linarith [ht.2]
  rw [eq_neg_of_add_eq_zero_right hsplit, show distMean p - distMean (trimmedDist p t) =
    -(distMean (trimmedDist p t) - distMean p) by ring, ← htrim]; field_simp

private theorem trimmedDist_map_of_preimage {p : Measure ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    {t : ℝ} (hpre : f ⁻¹' trimmedInterval (p.map f) t = trimmedInterval p t) :
    trimmedDist (p.map f) t = (trimmedDist p t).map f := by
  rw [trimmedDist_def, trimmedDist_def]
  have hm := map_cond_preimage (μ := p) (ν := p.map f) (f := f) hf (k := 1) one_ne_zero
    ENNReal.one_ne_top (fun A hA ↦ by rw [Measure.map_apply hf hA, one_mul])
    (measurableSet_trimmedInterval (p.map f) t)
  rwa [hpre, eq_comm] at hm

/-- Translation commutes with `trimmedDist`. -/
theorem trimmedDist_map_add_const {p : Measure ℝ} [IsProbabilityMeasure p] (hp : Integrable id p)
    (t c : ℝ) : trimmedDist (p.map (· + c)) t = (trimmedDist p t).map (· + c) :=
  trimmedDist_map_of_preimage (by fun_prop) (preimage_add_const_trimmedInterval hp t c)

/-- Negation commutes with `trimmedDist`. -/
theorem trimmedDist_map_neg (p : Measure ℝ) (t : ℝ) :
    trimmedDist (p.map (- ·)) t = (trimmedDist p t).map (- ·) :=
  trimmedDist_map_of_preimage (by fun_prop) (preimage_neg_trimmedInterval p t)

/-- Positive scaling commutes with `trimmedDist`. -/
theorem trimmedDist_map_const_mul (p : Measure ℝ) (t : ℝ) {a : ℝ} (ha : 0 < a) :
    trimmedDist (p.map (a * ·)) t = (trimmedDist p t).map (a * ·) :=
  trimmedDist_map_of_preimage (by fun_prop) (preimage_const_mul_trimmedInterval p t ha)

/-! ### Standard trimmed distribution and instance error function -/

/-- Real-indexed standard trimming level `0.45 * log (1 / δ) / m`. -/
noncomputable def realTrimLevel (m δ : ℝ) : ℝ := 0.45 * Real.log (1 / δ) / m
/-- Defining equation for `realTrimLevel`. -/
theorem realTrimLevel_def (m δ : ℝ) : realTrimLevel m δ = 0.45 * Real.log (1 / δ) / m := by
  rw [realTrimLevel]

/-- Standard trimming level `0.45 * log (1 / δ) / n` for sample size `n`. -/
noncomputable def stdTrimLevel (n : ℕ) (δ : ℝ) : ℝ := 0.45 * Real.log (1 / δ) / (n : ℝ)
/-- Defining equation for `stdTrimLevel`. -/
theorem stdTrimLevel_def (n : ℕ) (δ : ℝ) :
    stdTrimLevel n δ = 0.45 * Real.log (1 / δ) / (n : ℝ) := by rw [stdTrimLevel]

/-- `stdTrimLevel n δ` coincides with `realTrimLevel (n : ℝ) δ`. -/
theorem stdTrimLevel_eq_realTrimLevel (n : ℕ) (δ : ℝ) :
    stdTrimLevel n δ = realTrimLevel (n : ℝ) δ := by rw [stdTrimLevel_def, realTrimLevel_def]

/-- Positivity of `realTrimLevel m δ` when `0 < m` and `δ ∈ (0, 1)`. -/
theorem realTrimLevel_pos {m δ : ℝ} (hm : 0 < m) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < realTrimLevel m δ := by
  rw [realTrimLevel_def]
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1); positivity

/-- Positivity of `stdTrimLevel n δ` when `0 < n` and `δ ∈ (0, 1)`. -/
theorem stdTrimLevel_pos {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < stdTrimLevel n δ := by
  rw [stdTrimLevel_eq_realTrimLevel]; exact realTrimLevel_pos (Nat.cast_pos.mpr hn) hδ0 hδ1

/-- Membership of `stdTrimLevel n δ` in `(0, 1)`. -/
theorem stdTrimLevel_mem_Ioo {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hbd : stdTrimLevel n δ < 1) : stdTrimLevel n δ ∈ Ioo 0 1 :=
  ⟨stdTrimLevel_pos hn hδ0 hδ1, hbd⟩

/-- When `log (1 / δ) / n ≤ 1`, `stdTrimLevel n δ < 1`. -/
theorem stdTrimLevel_lt_one_of_le {n : ℕ} {δ : ℝ} (hbd : Real.log (1 / δ) / (n : ℝ) ≤ 1) :
    stdTrimLevel n δ < 1 := by rw [stdTrimLevel_def, mul_div_assoc]; nlinarith

/-- Real-indexed trimming level at effective sample size `n / 3`. -/
theorem realTrimLevel_div_three (n : ℕ) (δ : ℝ) :
    realTrimLevel ((n : ℝ) / 3) δ = 1.35 * Real.log (1 / δ) / (n : ℝ) := by
  rw [realTrimLevel_def]; ring

/-- Standard trimmed distribution `p^*_{n,δ}` for sample size `n`. -/
noncomputable def stdTrimmed (n : ℕ) (δ : ℝ) (p : Measure ℝ) : Measure ℝ :=
  trimmedDist p (stdTrimLevel n δ)
/-- Defining equation for `stdTrimmed`. -/
theorem stdTrimmed_def (n : ℕ) (δ : ℝ) (p : Measure ℝ) :
    stdTrimmed n δ p = trimmedDist p (stdTrimLevel n δ) := by rw [stdTrimmed]

/-- Real-indexed instance error function `ε_{m,δ}(p)`. -/
noncomputable def realErrorFn (m δ : ℝ) (p : Measure ℝ) : ℝ :=
  |distMean p - distMean (trimmedDist p (realTrimLevel m δ))| +
    distStdDev (trimmedDist p (realTrimLevel m δ)) * Real.sqrt (4.5 * Real.log (1 / δ) / m)
/-- Defining equation for `realErrorFn`. -/
theorem realErrorFn_def (m δ : ℝ) (p : Measure ℝ) : realErrorFn m δ p =
    |distMean p - distMean (trimmedDist p (realTrimLevel m δ))| +
      distStdDev (trimmedDist p (realTrimLevel m δ)) *
        Real.sqrt (4.5 * Real.log (1 / δ) / m) := by rw [realErrorFn]

/-- Instance error function `ε_{n,δ}(p)` from `def:trimmed`. -/
noncomputable def errorFn (n : ℕ) (δ : ℝ) (p : Measure ℝ) : ℝ :=
  |distMean p - distMean (stdTrimmed n δ p)| +
    distStdDev (stdTrimmed n δ p) * Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ))
/-- Defining equation for `errorFn`. -/
theorem errorFn_def (n : ℕ) (δ : ℝ) (p : Measure ℝ) : errorFn n δ p =
    |distMean p - distMean (stdTrimmed n δ p)| +
      distStdDev (stdTrimmed n δ p) * Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) := by
  rw [errorFn]

/-- `errorFn n δ p` coincides with `realErrorFn (n : ℝ) δ p`. -/
theorem errorFn_eq_realErrorFn (n : ℕ) (δ : ℝ) (p : Measure ℝ) :
    errorFn n δ p = realErrorFn (n : ℝ) δ p := by
  rw [errorFn_def, realErrorFn_def, stdTrimmed_def, stdTrimLevel_eq_realTrimLevel]

/-- `realErrorFn` is always nonnegative. -/
theorem realErrorFn_nonneg (m δ : ℝ) (p : Measure ℝ) : 0 ≤ realErrorFn m δ p := by
  rw [realErrorFn_def]
  exact add_nonneg (abs_nonneg _) (mul_nonneg (distStdDev_nonneg _) (Real.sqrt_nonneg _))

/-- `errorFn` is always nonnegative. -/
theorem errorFn_nonneg (n : ℕ) (δ : ℝ) (p : Measure ℝ) : 0 ≤ errorFn n δ p := by
  rw [errorFn_eq_realErrorFn]; exact realErrorFn_nonneg (n : ℝ) δ p

/-- `realErrorFn` is strictly positive for atomless `p`, `0 < m`, `δ ∈ (0, 1)`, and
`realTrimLevel m δ < 1`. -/
theorem realErrorFn_pos {p : Measure ℝ} [IsProbabilityMeasure p] [NullSingletonClass p]
    {m δ : ℝ} (hm : 0 < m) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hbd : realTrimLevel m δ < 1) :
    0 < realErrorFn m δ p := by
  rw [realErrorFn_def]
  have hsd := distStdDev_pos_trimmedDist (p := p) ⟨realTrimLevel_pos hm hδ0 hδ1, hbd⟩
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  linarith [abs_nonneg (distMean p - distMean (trimmedDist p (realTrimLevel m δ))),
    mul_pos hsd (Real.sqrt_pos.mpr (by positivity : 0 < 4.5 * Real.log (1 / δ) / m))]

/-- `errorFn` is strictly positive for atomless `p`, `0 < n`, `δ ∈ (0, 1)`, and
`stdTrimLevel n δ < 1`. -/
theorem errorFn_pos {p : Measure ℝ} [IsProbabilityMeasure p] [NullSingletonClass p]
    {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hbd : stdTrimLevel n δ < 1) :
    0 < errorFn n δ p := by
  rw [errorFn_eq_realErrorFn]; rw [stdTrimLevel_eq_realTrimLevel] at hbd
  exact realErrorFn_pos (Nat.cast_pos.mpr hn) hδ0 hδ1 hbd

/-- Translation leaves `realErrorFn` invariant. -/
theorem realErrorFn_map_add_const {p : Measure ℝ} [IsProbabilityMeasure p] [NullSingletonClass p]
    (hp : Integrable id p) {m δ : ℝ} (hm : 0 < m) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hbd : realTrimLevel m δ < 1) (c : ℝ) :
    realErrorFn m δ (p.map (· + c)) = realErrorFn m δ p := by
  have : IsProbabilityMeasure (trimmedDist p (realTrimLevel m δ)) :=
    isProbabilityMeasure_trimmedDist ⟨realTrimLevel_pos hm hδ0 hδ1, hbd⟩
  simp only [realErrorFn_def]
  rw [trimmedDist_map_add_const hp _ c, distMean_map_add_const hp c,
    distMean_map_add_const (integrable_id_trimmedDist p _) c, distStdDev_map_add_const c]
  congr 2; ring_nf

/-- Translation leaves `errorFn` invariant. -/
theorem errorFn_map_add_const {p : Measure ℝ} [IsProbabilityMeasure p] [NullSingletonClass p]
    (hp : Integrable id p) {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hbd : stdTrimLevel n δ < 1) (c : ℝ) : errorFn n δ (p.map (· + c)) = errorFn n δ p := by
  rw [errorFn_eq_realErrorFn, errorFn_eq_realErrorFn]
  exact realErrorFn_map_add_const hp (Nat.cast_pos.mpr hn) hδ0 hδ1
    (by rwa [← stdTrimLevel_eq_realTrimLevel]) c

/-- Negation leaves `realErrorFn` invariant. -/
theorem realErrorFn_map_neg (m δ : ℝ) (p : Measure ℝ) :
    realErrorFn m δ (p.map (- ·)) = realErrorFn m δ p := by
  simp only [realErrorFn_def, trimmedDist_map_neg, distMean_map_neg, distStdDev_map_neg]
  rw [show |-distMean p - -distMean (trimmedDist p (realTrimLevel m δ))| =
    |distMean p - distMean (trimmedDist p (realTrimLevel m δ))| by rw [← abs_neg]; congr 1; ring]

/-- Negation leaves `errorFn` invariant. -/
theorem errorFn_map_neg (n : ℕ) (δ : ℝ) (p : Measure ℝ) :
    errorFn n δ (p.map (- ·)) = errorFn n δ p := by
  rw [errorFn_eq_realErrorFn, errorFn_eq_realErrorFn, realErrorFn_map_neg]

/-- Positive scaling multiplies `realErrorFn` by the scale factor. -/
theorem realErrorFn_map_const_mul (m δ : ℝ) (p : Measure ℝ) {a : ℝ} (ha : 0 < a) :
    realErrorFn m δ (p.map (a * ·)) = a * realErrorFn m δ p := by
  simp only [realErrorFn_def, trimmedDist_map_const_mul _ _ ha, distMean_map_const_mul,
    distStdDev_map_const_mul _ ha.le, ← mul_sub, abs_mul, abs_of_pos ha]; ring

/-- Positive scaling multiplies `errorFn` by the scale factor. -/
theorem errorFn_map_const_mul (n : ℕ) (δ : ℝ) (p : Measure ℝ) {a : ℝ} (ha : 0 < a) :
    errorFn n δ (p.map (a * ·)) = a * errorFn n δ p := by
  rw [errorFn_eq_realErrorFn, errorFn_eq_realErrorFn, realErrorFn_map_const_mul _ _ _ ha]

/-! ### Non-vacuity witness -/

/-- Every uniform measure on an interval has null singletons. -/
theorem nullSingletonClass_uniformMeasure (a b : ℝ) :
    NullSingletonClass (TauCeti.Probability.uniformMeasure a b) := ⟨fun x ↦ by
  rw [TauCeti.Probability.uniformMeasure_apply,
    measure_mono_null inter_subset_left Real.volume_singleton, mul_zero]⟩

/-- The standard uniform distribution on `[0, 1]` is an atomless finite-mean distribution. -/
theorem isAtomlessFiniteMeanDist_uniformMeasure_zero_one :
    IsAtomlessFiniteMeanDist (TauCeti.Probability.uniformMeasure 0 1) :=
  ⟨inferInstance, nullSingletonClass_uniformMeasure 0 1,
    TauCeti.Probability.integrable_uniformMeasure
      (continuousOn_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self)⟩

/-- Explicit non-vacuity witness on `TauCeti.Probability.uniformMeasure 0 1` at `n = 100`,
`δ = Real.exp (-2)`. -/
theorem exists_atomlessFiniteMeanDist_trimmed_witness :
    ∃ p : Measure ℝ, IsAtomlessFiniteMeanDist p ∧ stdTrimLevel 100 (Real.exp (-2)) ∈ Ioo 0 1 ∧
      0 < variance id (stdTrimmed 100 (Real.exp (-2)) p) ∧ 0 < errorFn 100 (Real.exp (-2)) p := by
  have hlog : Real.log (1 / Real.exp (-2)) = 2 := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have ht : stdTrimLevel 100 (Real.exp (-2)) ∈ Ioo 0 1 := by rw [stdTrimLevel_def, hlog]; norm_num
  have := nullSingletonClass_uniformMeasure 0 1
  refine ⟨TauCeti.Probability.uniformMeasure 0 1,
    isAtomlessFiniteMeanDist_uniformMeasure_zero_one, ht,
    by rw [stdTrimmed_def]; exact variance_pos_trimmedDist ht,
    errorFn_pos (by norm_num) (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by norm_num)) ht.2⟩

end Papers.arxiv_2311_12784
