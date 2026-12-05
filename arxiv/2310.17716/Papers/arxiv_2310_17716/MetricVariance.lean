module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Nietner, "Unifying (Quantum)
   Statistical and Parametrized (Quantum) Algorithms", arXiv:2310.17716,
   https://arxiv.org/abs/2310.17716. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.Measure.FrechetMean.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Metric Variance, Metric Mean, Chebyshev's Inequality, and Variance Bounds for `q_nt` (Appendix C)

Formalization of Appendix C (`\label{app:metric-variance}`,
`main.tex`, lines 925–1005) of Alexander Nietner, *Unifying
(Quantum) Statistical and Parametrized (Quantum) Algorithms* (`arXiv:2310.17716`).

## Main definitions

* `Papers.arxiv_2310_17716.metricEVariance`, `Papers.arxiv_2310_17716.metricVariance`,
  `Papers.arxiv_2310_17716.rvMetricEVariance`, `Papers.arxiv_2310_17716.rvMetricVariance`:
  the metric variance `(1/2) E_{X₁, X₂ ~ λ}[d(X₁, X₂)^2]` from Definition C.1
  (`main.tex:936–942`).
* `Papers.arxiv_2310_17716.IsMetricMean`: the unique metric mean
  `argmin_{v ∈ M} E_{X ~ λ}[d(v, X)^2]` from Definition C.1 (`main.tex:943–949`), defined directly
  via `TauCeti.frechetBarycenters 2`.
* `Papers.arxiv_2310_17716.evalFrac`, `Papers.arxiv_2310_17716.qnt`: the worst-case
  non-trivial fraction `frac(μ, f, τ)` and non-trivial query lower-bound parameter `q_nt(μ, τ)`
  from Corollary C.2 (`cor:variance-bound-qnt-metric`, `main.tex:981–1005`).

## Main results

* `Papers.arxiv_2310_17716.metricVariance_hilbert_eq_integral_norm_sub_sq`,
  `Papers.arxiv_2310_17716.metricVariance_hilbert_eq_sub`,
  `Papers.arxiv_2310_17716.metricVariance_real_eq_variance`,
  `Papers.arxiv_2310_17716.rvMetricVariance_real_eq_variance`, and
  `Papers.arxiv_2310_17716.isMetricMean_hilbert_integral`: reduction of metric variance and metric
  mean to conventional variance and Bochner expectation on any Hilbert space over `ℝ` or `ℂ`
  (covering `ℝ`, `ℝ^n`, and `ℂ^n`; `main.tex:933, 954`).
* `Papers.arxiv_2310_17716.metric_chebyshev_ennreal_sharp`,
  `Papers.arxiv_2310_17716.metric_chebyshev_ennreal`,
  `Papers.arxiv_2310_17716.metric_chebyshev_real_sharp`, and
  `Papers.arxiv_2310_17716.metric_chebyshev_real`: Lemma C.1 (`lem:metric-chebyshev`,
  `main.tex:961–976`), both the sharp `/ (2 τ^2)` form and the paper's `/ τ^2` bound.
* `Papers.arxiv_2310_17716.qnt_ge_half_tau_sq_mul_inv_metricEVariance` and
  `Papers.arxiv_2310_17716.qnt_ge_quarter_tau_sq_mul_inv_metricEVariance`: Corollary C.2 Part 1
  (`cor:variance-bound-qnt-metric`, `main.tex:984`).
* `Papers.arxiv_2310_17716.pointwise_mean_symmetry_false_for_all_real_measures` and
  `Papers.arxiv_2310_17716.pointwise_mean_symmetry_false_bernoulli`: counterexamples showing the
  literal pointwise condition `∀ v ∈ M, d(v, m)^2 ≤ (1/2) E_X[d(v, X)^2]` (`main.tex:986, 992`)
  fails on `ℝ` for every probability measure with finite second moment.
* `Papers.arxiv_2310_17716.qnt_ge_tau_sq_mul_inv_metricEVariance_of_integrated`,
  `Papers.arxiv_2310_17716.qnt_ge_tau_sq_mul_inv_metricEVariance_hilbert`, and
  `Papers.arxiv_2310_17716.qnt_ge_tau_sq_mul_inv_metricEVariance_of_pointwise`: Corollary C.2
  Part 2 (`cor:variance-bound-qnt-metric`, `main.tex:986–1005`) under the integrated inequality
  actually used in line 1002, its unconditional Hilbert-space specialization, and its consequence
  from the literal pointwise hypothesis (with a non-degenerate 4-point star-metric witness).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2310_17716

section MetricVarianceDefs

/-- Extended metric variance `(1/2) ∫⁻ d(x₁, x₂)^2 d(μ ⊗ μ)` in `ℝ≥0∞` for a measure `μ` on a
pseudometric space `(M, d)` (Definition C.1, `main.tex:936–942`). -/
noncomputable def metricEVariance {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    (μ : Measure M) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * ∫⁻ p : M × M, edist p.1 p.2 ^ 2 ∂(μ.prod μ)

/-- Real-valued metric variance `(1/2) ∫ d(x₁, x₂)^2 d(μ ⊗ μ)` for a measure `μ` on `(M, d)`
(Definition C.1, `main.tex:936–942`). -/
noncomputable def metricVariance {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    (μ : Measure M) : ℝ :=
  (1 / 2 : ℝ) * ∫ p : M × M, dist p.1 p.2 ^ 2 ∂(μ.prod μ)

/-- Extended metric variance of an `M`-valued random variable `X : Ω → M` under `P`. -/
noncomputable def rvMetricEVariance {Ω M : Type*} [MeasurableSpace Ω] [PseudoMetricSpace M]
    (X : Ω → M) (P : Measure Ω) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * ∫⁻ p : Ω × Ω, edist (X p.1) (X p.2) ^ 2 ∂(P.prod P)

/-- Real-valued metric variance of an `M`-valued random variable `X : Ω → M` under `P`. -/
noncomputable def rvMetricVariance {Ω M : Type*} [MeasurableSpace Ω] [PseudoMetricSpace M]
    (X : Ω → M) (P : Measure Ω) : ℝ :=
  (1 / 2 : ℝ) * ∫ p : Ω × Ω, dist (X p.1) (X p.2) ^ 2 ∂(P.prod P)

/-- Definition C.1 (`main.tex:943–949`): `m : M` is the *metric mean* of `μ` if it is the unique
Fréchet 2-barycenter of `μ`, i.e., `TauCeti.frechetBarycenters 2 μ = {m}`. -/
def IsMetricMean {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    (μ : Measure M) (m : M) : Prop :=
  TauCeti.frechetBarycenters 2 μ = {m}

/-- Characterization of `IsMetricMean μ m`: `m` is the unique point with finite second moment
`∫⁻ y, edist v y ^ 2 ∂μ` minimizing `v ↦ ∫⁻ y, edist v y ^ 2 ∂μ` (Definition C.1,
`main.tex:943–949`). -/
theorem isMetricMean_iff_unique_frechetPower_minimizer {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] {μ : Measure M} {m : M}
    (hm : ∀ z : M, AEMeasurable (fun y ↦ edist z y) μ) :
    IsMetricMean μ m ↔
      (TauCeti.frechetPower 2 μ m ≠ ⊤ ∧
        ∀ z : M, TauCeti.frechetPower 2 μ m ≤ TauCeti.frechetPower 2 μ z) ∧
      ∀ v : M, (TauCeti.frechetPower 2 μ v ≠ ⊤ ∧
        ∀ z : M, TauCeti.frechetPower 2 μ v ≤ TauCeti.frechetPower 2 μ z) → v = m := by
  have h2_ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_netop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h2_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hrad_iff : ∀ v : M, TauCeti.frechetRadius 2 μ v ≠ ⊤ ↔ TauCeti.frechetPower 2 μ v ≠ ⊤ := by
    intro v
    have hpow := TauCeti.frechetRadius_rpow_eq_frechetPower h2_ne0 h2_netop (hm v)
    rw [h2_toReal] at hpow
    rw [← hpow]
    constructor
    · intro h
      exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) h
    · intro h htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h
      exact h rfl
  have hmem_iff : ∀ v : M, v ∈ TauCeti.frechetBarycenters 2 μ ↔
      TauCeti.frechetPower 2 μ v ≠ ⊤ ∧
        ∀ z : M, TauCeti.frechetPower 2 μ v ≤ TauCeti.frechetPower 2 μ z := by
    intro v
    rw [TauCeti.mem_frechetBarycenters,
      TauCeti.isFrechetBarycenter_iff_forall_frechetPower_le h2_ne0 h2_netop hm, hrad_iff v]
  unfold IsMetricMean
  constructor
  · intro heq
    have hm_in : m ∈ TauCeti.frechetBarycenters 2 μ := by rw [heq]; exact Set.mem_singleton m
    refine ⟨(hmem_iff m).mp hm_in, fun v hv ↦ ?_⟩
    have hv_in : v ∈ TauCeti.frechetBarycenters 2 μ := (hmem_iff v).mpr hv
    rw [heq] at hv_in
    exact Set.mem_singleton_iff.mp hv_in
  · rintro ⟨hm_min, huniq⟩
    ext v
    rw [hmem_iff v, Set.mem_singleton_iff]
    exact ⟨huniq v, fun h ↦ h ▸ hm_min⟩

/-- `metricVariance μ ≥ 0`. -/
theorem metricVariance_nonneg {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    (μ : Measure M) : 0 ≤ metricVariance μ := by
  unfold metricVariance
  exact mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- `rvMetricEVariance X P` equals `metricEVariance (P.map X)` for measurable `X` and s-finite
`P`. -/
theorem rvMetricEVariance_eq_metricEVariance_map {Ω M : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace M] [MeasurableSpace M] [SecondCountableTopology M] [OpensMeasurableSpace M]
    {P : Measure Ω} [SFinite P] {X : Ω → M} (hX : Measurable X) :
    rvMetricEVariance X P = metricEVariance (P.map X) := by
  unfold rvMetricEVariance metricEVariance
  congr 1
  rw [Measure.map_prod_map P P hX hX]
  have hmeas_edist : Measurable (fun p : M × M ↦ edist p.1 p.2 ^ 2) :=
    (continuous_edist.measurable.pow_const 2)
  rw [lintegral_map hmeas_edist (hX.prodMap hX)]
  rfl

/-- `rvMetricVariance X P` equals `metricVariance (P.map X)` for measurable `X` and s-finite `P`. -/
theorem rvMetricVariance_eq_metricVariance_map {Ω M : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace M] [MeasurableSpace M] [SecondCountableTopology M] [OpensMeasurableSpace M]
    {P : Measure Ω} [SFinite P] {X : Ω → M} (hX : Measurable X) :
    rvMetricVariance X P = metricVariance (P.map X) := by
  unfold rvMetricVariance metricVariance
  congr 1
  rw [Measure.map_prod_map P P hX hX]
  have hmeas_dist : AEStronglyMeasurable (fun p : M × M ↦ dist p.1 p.2 ^ 2)
      ((P.prod P).map (Prod.map X X)) :=
    (continuous_dist.pow 2).aestronglyMeasurable
  rw [integral_map (hX.prodMap hX).aemeasurable hmeas_dist]
  rfl

/-- When `dist p.1 p.2 ^ 2` is integrable on `μ.prod μ`, `metricEVariance μ` equals
`ENNReal.ofReal (metricVariance μ)`. -/
theorem metricEVariance_eq_ofReal_metricVariance {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] {μ : Measure M}
    (hint : Integrable (fun p : M × M ↦ dist p.1 p.2 ^ 2) (μ.prod μ)) :
    metricEVariance μ = ENNReal.ofReal (metricVariance μ) := by
  unfold metricEVariance metricVariance
  have hnonneg : 0 ≤ᵐ[μ.prod μ] fun p : M × M ↦ dist p.1 p.2 ^ 2 :=
    Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
  have hlin := ofReal_integral_eq_lintegral_ofReal hint hnonneg
  have hfun : (fun p : M × M ↦ ENNReal.ofReal (dist p.1 p.2 ^ 2)) =
      fun p : M × M ↦ edist p.1 p.2 ^ 2 := by
    ext p
    rw [edist_dist, ENNReal.ofReal_pow dist_nonneg]
  rw [hfun] at hlin
  rw [ENNReal.ofReal_mul (by norm_num), hlin]
  congr 1
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

end MetricVarianceDefs

section HilbertReduction

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [InnerProductSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] [MeasurableSpace E]

omit [NormedSpace ℝ E] [InnerProductSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
private lemma integrable_norm_sq_of_memLp_id {μ : Measure E} (hμ : MemLp (id : E → E) 2 μ) :
    Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
  have h := hμ.integrable_norm_rpow (by norm_num) (by norm_num)
  simpa using h

omit [CompleteSpace E] in
private lemma integrable_inner_const_left {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : MemLp (id : E → E) 2 μ) (v : E) :
    Integrable (fun x : E ↦ RCLike.re ⟪v, x⟫_𝕜) μ := by
  have h1 : Integrable (id : E → E) μ := hμ.integrable one_le_two
  exact (RCLike.reCLM.comp ((innerSL 𝕜 v).restrictScalars ℝ)).integrable_comp h1

private lemma integral_re_inner_const_left {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : MemLp (id : E → E) 2 μ) (v : E) :
    ∫ x, RCLike.re ⟪v, x⟫_𝕜 ∂μ = RCLike.re ⟪v, ∫ x, x ∂μ⟫_𝕜 := by
  have h1 : Integrable (id : E → E) μ := hμ.integrable one_le_two
  have hcomp := (RCLike.reCLM.comp ((innerSL 𝕜 v).restrictScalars ℝ)).integral_comp_comm h1
  simpa using hcomp

include 𝕜 in
/-- Bias-variance / parallel-axis identity in any Hilbert space `E` over `ℝ` or `ℂ`:
`∫ ‖v - x‖^2 dμ = ‖v - m‖^2 + (∫ ‖x‖^2 dμ - ‖m‖^2)` where `m = ∫ x dμ`. -/
theorem hilbert_integral_norm_sub_sq {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : MemLp (id : E → E) 2 μ) (v : E) :
    ∫ x, ‖v - x‖ ^ 2 ∂μ = ‖v - ∫ y, y ∂μ‖ ^ 2 + ((∫ x, ‖x‖ ^ 2 ∂μ) - ‖∫ y, y ∂μ‖ ^ 2) := by
  let m : E := ∫ y, y ∂μ
  have hsq : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := integrable_norm_sq_of_memLp_id hμ
  have hre : Integrable (fun x : E ↦ RCLike.re ⟪v, x⟫_𝕜) μ :=
    integrable_inner_const_left (𝕜 := 𝕜) hμ v
  have hexp : ∀ x : E, ‖v - x‖ ^ 2 = ‖v‖ ^ 2 - 2 * RCLike.re ⟪v, x⟫_𝕜 + ‖x‖ ^ 2 := fun x ↦ by
    rw [norm_sub_sq (𝕜 := 𝕜) v x]
  simp_rw [hexp]
  have hsub_int : Integrable (fun x : E ↦ ‖v‖ ^ 2 - 2 * RCLike.re ⟪v, x⟫_𝕜) μ :=
    (integrable_const (‖v‖ ^ 2)).sub (hre.const_mul 2)
  rw [integral_add hsub_int hsq,
    integral_sub (integrable_const (‖v‖ ^ 2)) (hre.const_mul 2),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_re_inner_const_left (𝕜 := 𝕜) hμ v]
  have hm : ‖v - m‖ ^ 2 = ‖v‖ ^ 2 - 2 * RCLike.re ⟪v, m⟫_𝕜 + ‖m‖ ^ 2 := norm_sub_sq (𝕜 := 𝕜) v m
  dsimp only [m] at hm ⊢
  linarith

include 𝕜 in
/-- Specialization of `hilbert_integral_norm_sub_sq` at `v = ∫ y, y ∂μ`:
`∫ ‖x - m‖^2 dμ = (∫ ‖x‖^2 dμ) - ‖m‖^2`. -/
theorem hilbert_integral_norm_sub_mean_sq {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : MemLp (id : E → E) 2 μ) :
    ∫ x, ‖x - ∫ y, y ∂μ‖ ^ 2 ∂μ = (∫ x, ‖x‖ ^ 2 ∂μ) - ‖∫ y, y ∂μ‖ ^ 2 := by
  have h := hilbert_integral_norm_sub_sq (𝕜 := 𝕜) hμ (∫ y, y ∂μ)
  have hsym : (fun x : E ↦ ‖x - ∫ y, y ∂μ‖ ^ 2) = fun x : E ↦ ‖(∫ y, y ∂μ) - x‖ ^ 2 := by
    ext x; rw [norm_sub_rev]
  rw [hsym, h, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]

include 𝕜 in
/-- Prose claim (`main.tex:933, 954`): in any Hilbert space `E` over `ℝ` or `ℂ` (in particular
`ℝ`, `ℝ^n`, and `ℂ^n` with Euclidean metric `d(a, b) = ‖a - b‖_2`), the metric variance reduces to
the conventional variance `(∫ ‖x‖^2 dμ) - ‖∫ x dμ‖^2`. -/
theorem metricVariance_hilbert_eq_sub [SecondCountableTopology E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : MemLp (id : E → E) 2 μ) :
    metricVariance μ = (∫ x, ‖x‖ ^ 2 ∂μ) - ‖∫ x, x ∂μ‖ ^ 2 := by
  have hsq : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := integrable_norm_sq_of_memLp_id hμ
  have hprod_int : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2) (μ.prod μ) := by
    have h1 : Integrable (fun p : E × E ↦ 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2) (μ.prod μ) :=
      ((hsq.const_mul 2).comp_fst μ).add ((hsq.const_mul 2).comp_snd μ)
    refine h1.mono' (((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable) ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le p.1 p.2
    nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖), norm_nonneg (p.1 - p.2)]
  unfold metricVariance
  simp_rw [dist_eq_norm]
  rw [integral_prod _ hprod_int]
  have hinner : ∀ x : E, ∫ y, ‖x - y‖ ^ 2 ∂μ =
      ‖x - ∫ z, z ∂μ‖ ^ 2 + ((∫ z, ‖z‖ ^ 2 ∂μ) - ‖∫ z, z ∂μ‖ ^ 2) :=
    fun x ↦ hilbert_integral_norm_sub_sq (𝕜 := 𝕜) hμ x
  simp_rw [hinner]
  have hsub_int : Integrable (fun x : E ↦ ‖x - ∫ z, z ∂μ‖ ^ 2) μ := by
    have hsub : MemLp (fun x : E ↦ x - ∫ z, z ∂μ) 2 μ := hμ.sub (memLp_const _)
    simpa using hsub.integrable_norm_rpow (by norm_num) (by norm_num)
  rw [integral_add hsub_int (integrable_const _), integral_const, probReal_univ, one_smul,
    hilbert_integral_norm_sub_mean_sq (𝕜 := 𝕜) hμ]
  ring

include 𝕜 in
/-- Prose claim (`main.tex:954`): in any Hilbert space `E` over `ℝ` or `ℂ`, the metric variance
equals `∫ ‖x - ∫ y dμ‖^2 dμ`. -/
theorem metricVariance_hilbert_eq_integral_norm_sub_sq [SecondCountableTopology E]
    [OpensMeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : MemLp (id : E → E) 2 μ) :
    metricVariance μ = ∫ x, ‖x - ∫ y, y ∂μ‖ ^ 2 ∂μ := by
  rw [metricVariance_hilbert_eq_sub (𝕜 := 𝕜) hμ, hilbert_integral_norm_sub_mean_sq (𝕜 := 𝕜) hμ]

include 𝕜 in
/-- In any Hilbert space `E` over `ℝ` or `ℂ`, the Bochner expectation `m = ∫ x dμ` satisfies
`TauCeti.frechetPower 2 μ m = metricEVariance μ`. -/
theorem frechetPower_two_hilbert_integral_eq_metricEVariance [SecondCountableTopology E]
    [OpensMeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : MemLp (id : E → E) 2 μ) :
    TauCeti.frechetPower 2 μ (∫ y, y ∂μ) = metricEVariance μ := by
  have hsq : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := integrable_norm_sq_of_memLp_id hμ
  have hprod_int : Integrable (fun p : E × E ↦ dist p.1 p.2 ^ 2) (μ.prod μ) := by
    simp_rw [dist_eq_norm]
    have h1 : Integrable (fun p : E × E ↦ 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2) (μ.prod μ) :=
      ((hsq.const_mul 2).comp_fst μ).add ((hsq.const_mul 2).comp_snd μ)
    refine h1.mono' (((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable) ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le p.1 p.2
    nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖), norm_nonneg (p.1 - p.2)]
  rw [metricEVariance_eq_ofReal_metricVariance hprod_int,
    metricVariance_hilbert_eq_integral_norm_sub_sq (𝕜 := 𝕜) hμ, TauCeti.frechetPower_def]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2]
  have hsub_int : Integrable (fun x : E ↦ ‖x - ∫ y, y ∂μ‖ ^ 2) μ := by
    have hsub : MemLp (fun x : E ↦ x - ∫ y, y ∂μ) 2 μ := hμ.sub (memLp_const _)
    simpa using hsub.integrable_norm_rpow (by norm_num) (by norm_num)
  rw [ofReal_integral_eq_lintegral_ofReal hsub_int
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun x ↦ ?_
  rw [edist_dist, dist_eq_norm, norm_sub_rev, ENNReal.ofReal_pow (norm_nonneg _)]
  norm_cast

include 𝕜 in
/-- In any Hilbert space `E` over `ℝ` or `ℂ`, the Bochner expectation `∫ x dμ` is the unique
metric mean (`IsMetricMean`) of any probability measure `μ` with finite second moment. -/
theorem isMetricMean_hilbert_integral [OpensMeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : MemLp (id : E → E) 2 μ) :
    IsMetricMean μ (∫ y, y ∂μ) := by
  have hm : ∀ z : E, AEMeasurable (fun y ↦ edist z y) μ :=
    fun z ↦ (continuous_edist.comp (continuous_const.prodMk continuous_id)).aemeasurable
  rw [isMetricMean_iff_unique_frechetPower_minimizer hm]
  have hfp_eq : ∀ v : E, TauCeti.frechetPower 2 μ v =
      ENNReal.ofReal (‖v - ∫ y, y ∂μ‖ ^ 2 + ∫ x, ‖x - ∫ y, y ∂μ‖ ^ 2 ∂μ) := by
    intro v
    rw [TauCeti.frechetPower_def]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2, hilbert_integral_norm_sub_mean_sq (𝕜 := 𝕜) hμ,
      ← hilbert_integral_norm_sub_sq (𝕜 := 𝕜) hμ v]
    have hint : Integrable (fun x : E ↦ ‖v - x‖ ^ 2) μ := by
      have hsub : MemLp (fun x : E ↦ v - x) 2 μ := (memLp_const v).sub hμ
      simpa using hsub.integrable_norm_rpow (by norm_num) (by norm_num)
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    norm_cast
  have hvar_nn : 0 ≤ ∫ x, ‖x - ∫ y, y ∂μ‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨⟨?_, fun z ↦ ?_⟩, fun v ⟨_, hv_min⟩ ↦ ?_⟩
  · rw [hfp_eq]; exact ENNReal.ofReal_ne_top
  · rw [hfp_eq, hfp_eq, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
    exact ENNReal.ofReal_le_ofReal (by linarith [sq_nonneg ‖z - ∫ y, y ∂μ‖])
  · have hle := hv_min (∫ y, y ∂μ)
    rw [hfp_eq v, hfp_eq (∫ y, y ∂μ), sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
      ENNReal.ofReal_le_ofReal_iff hvar_nn] at hle
    have hnorm0 : ‖v - ∫ y, y ∂μ‖ = 0 := by nlinarith [sq_nonneg ‖v - ∫ y, y ∂μ‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Specialization to `ℝ`: `metricVariance μ` equals Mathlib's `ProbabilityTheory.variance id μ`
(`main.tex:933`). -/
theorem metricVariance_real_eq_variance {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp (id : ℝ → ℝ) 2 μ) :
    metricVariance μ = ProbabilityTheory.variance id μ := by
  rw [metricVariance_hilbert_eq_sub (𝕜 := ℝ) hμ, ProbabilityTheory.variance_eq_sub hμ]
  simp [Real.norm_eq_abs]

/-- Specialization to real-valued random variables `X : Ω → ℝ`: `rvMetricVariance X P` equals
Mathlib's `ProbabilityTheory.variance X P` (`main.tex:933`). -/
theorem rvMetricVariance_real_eq_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) (hLp : MemLp X 2 P) :
    rvMetricVariance X P = ProbabilityTheory.variance X P := by
  have hlaw : HasLaw X (P.map X) P := ⟨hX.aemeasurable, rfl⟩
  have hid : MemLp (id : ℝ → ℝ) 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hLp
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  rw [rvMetricVariance_eq_metricVariance_map hX, metricVariance_real_eq_variance hid,
    ← hlaw.variance_eq]

end HilbertReduction

section MetricChebyshev

/-- Lemma C.1 (`lem:metric-chebyshev`, `main.tex:961–976`, sharp extended-real form):
`Pr_{X₁, X₂ ~ μ}[d(X₁, X₂) > 2τ] ≤ Var[X] / (2 τ^2)`. -/
theorem metric_chebyshev_ennreal_sharp {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    {μ : Measure M} (hm : AEMeasurable (fun p : M × M ↦ edist p.1 p.2) (μ.prod μ))
    {τ : ℝ≥0∞} (hτ0 : 0 < τ) (hτtop : τ ≠ ⊤) :
    (μ.prod μ) {p : M × M | 2 * τ < edist p.1 p.2} ≤ metricEVariance μ / (2 * τ ^ 2) := by
  have hsub : {p : M × M | 2 * τ < edist p.1 p.2} ⊆
      {p : M × M | (2 * τ) ^ 2 ≤ edist p.1 p.2 ^ 2} := by
    intro p hp
    change 2 * τ < edist p.1 p.2 at hp
    change (2 * τ) ^ 2 ≤ edist p.1 p.2 ^ 2
    exact pow_le_pow_left' (le_of_lt hp) 2
  have hmarkov := MeasureTheory.mul_meas_ge_le_lintegral₀ (hm.pow_const 2) ((2 * τ) ^ 2)
  have h2τ_ne0 : (2 * τ) ^ 2 ≠ 0 := by
    have : 2 * τ ≠ 0 := mul_ne_zero (by norm_num) hτ0.ne'
    exact pow_ne_zero 2 this
  have h2τ_netop : (2 * τ) ^ 2 ≠ ⊤ := by
    have : 2 * τ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hτtop
    exact ENNReal.pow_ne_top this
  have h4 : (2 * τ) ^ 2 = 4 * τ ^ 2 := by ring
  have hstep : (μ.prod μ) {p : M × M | 2 * τ < edist p.1 p.2} ≤
      (∫⁻ p : M × M, edist p.1 p.2 ^ 2 ∂(μ.prod μ)) / (2 * τ) ^ 2 := by
    refine le_trans (measure_mono hsub) ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl h2τ_ne0) (Or.inl h2τ_netop), mul_comm]
    exact hmarkov
  refine le_trans hstep ?_
  unfold metricEVariance
  rw [h4, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc]
  have hconst : (4 * τ ^ 2)⁻¹ = (2 * τ ^ 2)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    ring
  rw [hconst]

/-- Lemma C.1 (`lem:metric-chebyshev`, `main.tex:961–976`, exact extended-real statement):
`Pr_{X₁, X₂ ~ μ}[d(X₁, X₂) > 2τ] ≤ Var[X] / τ^2`. -/
theorem metric_chebyshev_ennreal {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    {μ : Measure M} (hm : AEMeasurable (fun p : M × M ↦ edist p.1 p.2) (μ.prod μ))
    {τ : ℝ≥0∞} (hτ0 : 0 < τ) (hτtop : τ ≠ ⊤) :
    (μ.prod μ) {p : M × M | 2 * τ < edist p.1 p.2} ≤ metricEVariance μ / τ ^ 2 := by
  refine (metric_chebyshev_ennreal_sharp hm hτ0 hτtop).trans ?_
  have hle : τ ^ 2 ≤ 2 * τ ^ 2 := by
    calc τ ^ 2 = 1 * τ ^ 2 := (one_mul _).symm
      _ ≤ 2 * τ ^ 2 := mul_le_mul_left (by norm_num) (τ ^ 2)
  exact ENNReal.div_le_div_left hle (metricEVariance μ)

/-- Lemma C.1 (`lem:metric-chebyshev`, `main.tex:961–976`, sharp real-valued form):
`Pr_{X₁, X₂ ~ μ}[d(X₁, X₂) > 2τ] ≤ metricVariance μ / (2 τ^2)`. -/
theorem metric_chebyshev_real_sharp {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    {μ : Measure M} (hint : Integrable (fun p : M × M ↦ dist p.1 p.2 ^ 2) (μ.prod μ))
    {τ : ℝ} (hτ : 0 < τ) :
    (μ.prod μ).real {p : M × M | 2 * τ < dist p.1 p.2} ≤ metricVariance μ / (2 * τ ^ 2) := by
  have hsub : {p : M × M | 2 * τ < dist p.1 p.2} ⊆
      {p : M × M | (2 * τ) ^ 2 ≤ dist p.1 p.2 ^ 2} := by
    intro p hp
    have hle : 2 * τ ≤ dist p.1 p.2 := le_of_lt hp
    exact pow_le_pow_left₀ (by positivity) hle 2
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun p : M × M ↦ sq_nonneg (dist p.1 p.2)) hint ((2 * τ) ^ 2)
  have hmono : (μ.prod μ).real {p : M × M | 2 * τ < dist p.1 p.2} ≤
      (μ.prod μ).real {p : M × M | (2 * τ) ^ 2 ≤ dist p.1 p.2 ^ 2} := by
    have hfin : (μ.prod μ) {p : M × M | (2 * τ) ^ 2 ≤ dist p.1 p.2 ^ 2} ≠ ⊤ := by
      have hpos : 0 < (2 * τ) ^ 2 := by positivity
      have hfin_int : ∫⁻ p : M × M, ENNReal.ofReal (dist p.1 p.2 ^ 2) ∂(μ.prod μ) ≠ ⊤ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_ne_top
      have hmk := MeasureTheory.mul_meas_ge_le_lintegral₀
        (hint.aemeasurable.ennreal_ofReal) (ENNReal.ofReal ((2 * τ) ^ 2))
      have hset : {p : M × M | (2 * τ) ^ 2 ≤ dist p.1 p.2 ^ 2} ⊆
          {p : M × M | ENNReal.ofReal ((2 * τ) ^ 2) ≤ ENNReal.ofReal (dist p.1 p.2 ^ 2)} :=
        fun _ hp ↦ ENNReal.ofReal_le_ofReal hp
      intro htop
      have htop' : (μ.prod μ)
          {p : M × M | ENNReal.ofReal ((2 * τ) ^ 2) ≤ ENNReal.ofReal (dist p.1 p.2 ^ 2)} = ⊤ :=
        top_unique (htop ▸ measure_mono hset)
      rw [htop', ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne'] at hmk
      exact hfin_int (top_unique hmk)
    exact measureReal_mono hsub hfin
  have hmul : (2 * τ) ^ 2 * (μ.prod μ).real {p : M × M | 2 * τ < dist p.1 p.2} ≤
      ∫ p : M × M, dist p.1 p.2 ^ 2 ∂(μ.prod μ) :=
    le_trans (mul_le_mul_of_nonneg_left hmono (by positivity)) hmarkov
  unfold metricVariance
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Lemma C.1 (`lem:metric-chebyshev`, `main.tex:961–976`, exact real-valued statement):
`Pr_{X₁, X₂ ~ μ}[d(X₁, X₂) > 2τ] ≤ metricVariance μ / τ^2`. -/
theorem metric_chebyshev_real {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    {μ : Measure M} (hint : Integrable (fun p : M × M ↦ dist p.1 p.2 ^ 2) (μ.prod μ))
    {τ : ℝ} (hτ : 0 < τ) :
    (μ.prod μ).real {p : M × M | 2 * τ < dist p.1 p.2} ≤ metricVariance μ / τ ^ 2 := by
  refine (metric_chebyshev_real_sharp hint hτ).trans ?_
  have hvar : 0 ≤ metricVariance μ := metricVariance_nonneg μ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end MetricChebyshev

section QntVarianceBounds

/-- Worst-case non-trivial fraction `frac(μ, f, τ) = sup_{x ∈ X} Pr_{s ~ μ}[d(eval s x, f x) > τ]`
(`main.tex:995`). -/
noncomputable def evalFrac {Ω X M : Type*} [MeasurableSpace Ω] [PseudoMetricSpace M]
    (μ : Measure Ω) (eval : Ω → X → M) (f : X → M) (τ : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ x : X, μ {s : Ω | τ < edist (eval s x) (f x)}

/-- The non-trivial query complexity lower-bound parameter
`q_nt(μ, τ) = sup_{f : X → M} frac(μ, f, τ)⁻¹` (`main.tex:981–995`). -/
noncomputable def qnt {Ω X M : Type*} [MeasurableSpace Ω] [PseudoMetricSpace M]
    (μ : Measure Ω) (eval : Ω → X → M) (τ : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ f : X → M, (evalFrac μ eval f τ)⁻¹

/-- Probabilistic-method / averaging lemma in `ℝ≥0∞`: for a probability measure `μ` and measurable
`g : Ω → ℝ≥0∞`, there exists `ω : Ω` with `g ω ≤ ∫⁻ x, g x ∂μ`. -/
private lemma exists_le_lintegral_of_prob {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ≥0∞} (hg : Measurable g) :
    ∃ ω : Ω, g ω ≤ ∫⁻ x, g x ∂μ := by
  by_contra h
  push Not at h
  set I : ℝ≥0∞ := ∫⁻ x, g x ∂μ
  have hne : Nonempty Ω := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h0 : μ Set.univ = 0 := by simp [Set.eq_empty_of_isEmpty (Set.univ : Set Ω)]
    have h1 : μ Set.univ = 1 := measure_univ
    exact zero_ne_one (h0.symm.trans h1)
  obtain ⟨ω₀⟩ := hne
  have hI_top : I ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le (h ω₀) le_top)
  have hdiff_pos : ∀ ω : Ω, 0 < g ω - I := fun ω ↦ tsub_pos_iff_lt.mpr (h ω)
  have hsupp : Function.support (fun ω ↦ g ω - I) = Set.univ := by
    ext ω
    simp [(hdiff_pos ω).ne']
  have hmeas_sub : Measurable (fun ω ↦ g ω - I) := hg.sub measurable_const
  have hpos_int : 0 < ∫⁻ ω, (g ω - I) ∂μ := by
    rw [lintegral_pos_iff_support hmeas_sub, hsupp, measure_univ]
    exact zero_lt_one
  have hsum : I = I + ∫⁻ ω, (g ω - I) ∂μ := by
    calc I = ∫⁻ ω, g ω ∂μ := rfl
      _ = ∫⁻ ω, (I + (g ω - I)) ∂μ :=
          lintegral_congr fun ω ↦ (add_tsub_cancel_of_le (h ω).le).symm
      _ = ∫⁻ ω, I ∂μ + ∫⁻ ω, (g ω - I) ∂μ := lintegral_add_left measurable_const _
      _ = I + ∫⁻ ω, (g ω - I) ∂μ := by rw [lintegral_const, measure_univ, mul_one]
  have hlt : I < I + ∫⁻ ω, (g ω - I) ∂μ := ENNReal.lt_add_right hI_top hpos_int.ne'
  rw [← hsum] at hlt
  exact lt_irrefl I hlt

/-- Auxiliary bound: for any `x : X`, there exists a reference value `v : M` such that
`Pr_{s ~ μ}[d(eval s x, v) > τ] ≤ 2 * metricEVariance (μ.map (eval · x)) / τ^2`. -/
private lemma exists_ref_tail_le_two_mul_metricEVariance_div {Ω M : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace M] [MeasurableSpace M] [SecondCountableTopology M] [OpensMeasurableSpace M]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → M} (hY : Measurable Y)
    {τ : ℝ≥0∞} (hτ0 : 0 < τ) (hτtop : τ ≠ ⊤) :
    ∃ v : M, μ {s : Ω | τ < edist (Y s) v} ≤ 2 * metricEVariance (μ.map Y) / τ ^ 2 := by
  have : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  -- Step 1: apply metric Chebyshev at τ / 2 to the pushforward μ.map Y
  have hhalf0 : 0 < τ / 2 := ENNReal.div_pos hτ0.ne' (by norm_num)
  have hhalftop : τ / 2 ≠ ⊤ := ENNReal.div_ne_top hτtop (by norm_num)
  have h2half : 2 * (τ / 2) = τ := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  have hmeas_edist : Measurable (fun p : M × M ↦ edist p.1 p.2) := continuous_edist.measurable
  have hcheb := metric_chebyshev_ennreal_sharp (μ := μ.map Y) hmeas_edist.aemeasurable
    hhalf0 hhalftop
  rw [h2half] at hcheb
  have hdenom : 2 * (τ / 2) ^ 2 = τ ^ 2 / 2 := by
    rw [ENNReal.div_eq_inv_mul, mul_pow, ← mul_assoc, ENNReal.div_eq_inv_mul,
      show ((2 : ℝ≥0∞)⁻¹) ^ 2 = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ by ring,
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hrhs_eq : metricEVariance (μ.map Y) / (2 * (τ / 2) ^ 2) =
      2 * metricEVariance (μ.map Y) / τ ^ 2 := by
    rw [hdenom, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), inv_inv]
    ring
  rw [hrhs_eq] at hcheb
  -- Step 2: rewrite product measure via Tonelli
  let E : Set (M × M) := {p : M × M | τ < edist p.1 p.2}
  have hset_meas : MeasurableSet E := measurableSet_lt measurable_const hmeas_edist
  have hind_meas : Measurable (E.indicator (1 : M × M → ℝ≥0∞)) :=
    measurable_const.indicator hset_meas
  have htonelli :
      ((μ.map Y).prod (μ.map Y)) E =
        ∫⁻ y₂ : M, (μ.map Y) {y₁ : M | τ < edist y₁ y₂} ∂(μ.map Y) := by
    rw [← lintegral_indicator_one hset_meas, lintegral_prod_symm _ hind_meas.aemeasurable]
    refine lintegral_congr fun y₂ ↦ ?_
    have hslice : MeasurableSet {y₁ : M | τ < edist y₁ y₂} :=
      measurableSet_lt measurable_const
        (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable
    rw [← lintegral_indicator_one hslice]
    refine lintegral_congr fun y₁ ↦ ?_
    by_cases h : τ < edist y₁ y₂ <;> simp [E, h]
  have hg_meas : Measurable (fun y₂ : M ↦ (μ.map Y) {y₁ : M | τ < edist y₁ y₂}) := by
    let g2 : M → M → ℝ≥0∞ := fun y₁ y₂ ↦ E.indicator (1 : M × M → ℝ≥0∞) (y₁, y₂)
    have hfn : (fun y₂ : M ↦ (μ.map Y) {y₁ : M | τ < edist y₁ y₂}) =
        fun y₂ ↦ ∫⁻ y₁, g2 y₁ y₂ ∂(μ.map Y) := by
      ext y₂
      have hslice : MeasurableSet {y₁ : M | τ < edist y₁ y₂} :=
        measurableSet_lt measurable_const
          (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable
      rw [← lintegral_indicator_one hslice]
      refine lintegral_congr fun y₁ ↦ ?_
      by_cases h : τ < edist y₁ y₂ <;> simp [g2, E, h]
    rw [hfn]
    exact Measurable.lintegral_prod_left (f := g2) hind_meas
  obtain ⟨v, hv⟩ := exists_le_lintegral_of_prob (μ := μ.map Y) hg_meas
  rw [← htonelli] at hv
  refine ⟨v, ?_⟩
  have hslice : MeasurableSet {y₁ : M | τ < edist y₁ v} :=
    measurableSet_lt measurable_const
      (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable
  have hmap : (μ.map Y) {y₁ : M | τ < edist y₁ v} = μ {s : Ω | τ < edist (Y s) v} := by
    rw [Measure.map_apply hY hslice]; rfl
  rw [← hmap]
  exact le_trans hv hcheb

/-- Corollary C.2 Part 1 (`cor:variance-bound-qnt-metric`, `main.tex:984`, sharper factor `1/2`):
`τ^2 / 2 * (sup_x metricEVariance (μ.map (eval · x)))⁻¹ ≤ qnt μ eval τ`. -/
theorem qnt_ge_half_tau_sq_mul_inv_metricEVariance {Ω X M : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace M] [MeasurableSpace M] [SecondCountableTopology M] [OpensMeasurableSpace M]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {eval : Ω → X → M}
    (heval : ∀ x : X, Measurable (fun s : Ω ↦ eval s x))
    {τ : ℝ≥0∞} (hτ0 : 0 < τ) (hτtop : τ ≠ ⊤) :
    (τ ^ 2 / 2) * (⨆ x : X, metricEVariance (μ.map (fun s ↦ eval s x)))⁻¹ ≤
      qnt μ eval τ := by
  classical
  let V : ℝ≥0∞ := ⨆ x : X, metricEVariance (μ.map (fun s ↦ eval s x))
  have hex : ∀ x : X, ∃ v : M,
      μ {s : Ω | τ < edist (eval s x) v} ≤ 2 * metricEVariance (μ.map (fun s ↦ eval s x)) / τ ^ 2 :=
    fun x ↦ exists_ref_tail_le_two_mul_metricEVariance_div (heval x) hτ0 hτtop
  let f : X → M := fun x ↦ (hex x).choose
  have hfrac_le : evalFrac μ eval f τ ≤ 2 * V / τ ^ 2 := by
    refine iSup_le fun x ↦ ?_
    refine le_trans (hex x).choose_spec ?_
    exact ENNReal.div_le_div_right (mul_le_mul_right (le_iSup (fun x ↦
      metricEVariance (μ.map (fun s ↦ eval s x))) x) 2) (τ ^ 2)
  have hinv_le : (2 * V / τ ^ 2)⁻¹ ≤ (evalFrac μ eval f τ)⁻¹ :=
    ENNReal.inv_le_inv.mpr hfrac_le
  refine le_trans ?_ (le_trans hinv_le (le_iSup (fun g : X → M ↦ (evalFrac μ eval g τ)⁻¹) f))
  have hτ2_0 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ0.ne'
  have hτ2_top : τ ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hτtop
  have hrhs_eq : (2 * V / τ ^ 2)⁻¹ = (τ ^ 2 / 2) * V⁻¹ := by
    rw [ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hτ2_top))
        (Or.inl (ENNReal.inv_ne_top.mpr hτ2_0)),
      inv_inv, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ENNReal.div_eq_inv_mul]
    ring
  rw [hrhs_eq]

/-- Corollary C.2 Part 1 (`cor:variance-bound-qnt-metric`, `main.tex:984`, exact paper statement):
`τ^2 / 4 * (sup_x metricEVariance (μ.map (eval · x)))⁻¹ ≤ qnt μ eval τ`. -/
theorem qnt_ge_quarter_tau_sq_mul_inv_metricEVariance {Ω X M : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace M] [MeasurableSpace M] [SecondCountableTopology M] [OpensMeasurableSpace M]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {eval : Ω → X → M}
    (heval : ∀ x : X, Measurable (fun s : Ω ↦ eval s x))
    {τ : ℝ≥0∞} (hτ0 : 0 < τ) (hτtop : τ ≠ ⊤) :
    (τ ^ 2 / 4) * (⨆ x : X, metricEVariance (μ.map (fun s ↦ eval s x)))⁻¹ ≤
      qnt μ eval τ := by
  refine le_trans ?_ (qnt_ge_half_tau_sq_mul_inv_metricEVariance heval hτ0 hτtop)
  exact mul_le_mul_left (ENNReal.div_le_div_left (by norm_num) (τ ^ 2)) _

/-- Counterexample (Formalization Note on Corollary C.2, `main.tex:986, 992`): on `ℝ` (a convex
metric space / Hilbert space), for **every** probability measure `μ` with finite second moment and
**every** candidate point `m : ℝ`, the literal pointwise inequality
`∀ v : ℝ, dist v m ^ 2 ≤ (1/2) * ∫ x, dist v x ^ 2 ∂μ` is **false**. -/
theorem pointwise_mean_symmetry_false_for_all_real_measures {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : MemLp (id : ℝ → ℝ) 2 μ) (m : ℝ) :
    ¬ ∀ v : ℝ, dist v m ^ 2 ≤ (1 / 2 : ℝ) * ∫ x, dist v x ^ 2 ∂μ := by
  intro hall
  let bar : ℝ := ∫ y, y ∂μ
  let σ2 : ℝ := (∫ x, ‖x‖ ^ 2 ∂μ) - ‖bar‖ ^ 2
  have hexpr : ∀ v : ℝ, ∫ x, dist v x ^ 2 ∂μ = (v - bar) ^ 2 + σ2 := by
    intro v
    have h := hilbert_integral_norm_sub_sq (𝕜 := ℝ) hμ v
    simpa [dist_eq_norm, Real.norm_eq_abs, bar, σ2] using h
  let s : ℝ := 4 * |m - bar| + |σ2| + 10
  have hs_pos : 0 < s := by
    dsimp only [s]; linarith [abs_nonneg (m - bar), abs_nonneg σ2]
  have h2 := hall (m + s)
  rw [hexpr (m + s)] at h2
  have hdist2 : dist (m + s) m = s := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hs_pos]
  rw [hdist2] at h2
  have hdiff2 : |m + s - bar| ≤ s + |m - bar| := by
    have heq : m + s - bar = s + (m - bar) := by ring
    rw [heq]
    calc |s + (m - bar)| ≤ |s| + |m - bar| := abs_add_le _ _
      _ = s + |m - bar| := by rw [abs_of_pos hs_pos]
  have hsq2 : (m + s - bar) ^ 2 ≤ (s + |m - bar|) ^ 2 := by
    rw [← sq_abs (m + s - bar)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff2 2
  have hm_le : 4 * |m - bar| ≤ s := by dsimp only [s]; linarith [abs_nonneg σ2]
  have hσ_le : σ2 ≤ s := by dsimp only [s]; linarith [abs_nonneg (m - bar), le_abs_self σ2]
  nlinarith [abs_nonneg (m - bar), abs_nonneg σ2]

/-- Concrete Bernoulli(1/2) counterexample on `ℝ` (`main.tex:986, 992`): for `X ~ Unif({0, 1})`
with unique metric mean `1/2`, evaluating at `v = 2` gives `dist(2, 1/2)^2 = 9/4 > 5/4 =
(1/2) E_X[dist(2, X)^2]`. -/
theorem pointwise_mean_symmetry_false_bernoulli :
    let μ : Measure ℝ := ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) +
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ))
    IsProbabilityMeasure μ ∧ IsMetricMean μ (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) * ∫ x, dist (2 : ℝ) x ^ 2 ∂μ < dist (2 : ℝ) (1 / 2 : ℝ) ^ 2 := by
  intro μ
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    rw [← two_mul, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have hdirac0 : ∫ x, x ∂(Measure.dirac (0 : ℝ)) = 0 := integral_dirac' _ 0 stronglyMeasurable_id
  have hdirac1 : ∫ x, x ∂(Measure.dirac (1 : ℝ)) = 1 := integral_dirac' _ 1 stronglyMeasurable_id
  have hmem : MemLp (id : ℝ → ℝ) 2 μ := by
    refine memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id |>.mpr ?_
    have h0 : Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
      (integrable_dirac (by norm_num)).smul_measure (by norm_num)
    have h1 : Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac (by norm_num)).smul_measure (by norm_num)
    exact h0.add_measure h1
  have hmean_val : ∫ x, x ∂μ = 1 / 2 := by
    have hi0 : Integrable (id : ℝ → ℝ) ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
      (integrable_dirac (by norm_num)).smul_measure (by norm_num)
    have hi1 : Integrable (id : ℝ → ℝ) ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac (by norm_num)).smul_measure (by norm_num)
    change ∫ x, id x ∂μ = 1 / 2
    rw [show μ = ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) +
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) from rfl,
      integral_add_measure hi0 hi1, integral_smul_measure, integral_smul_measure]
    simp only [id, hdirac0, hdirac1, smul_eq_mul, mul_zero, zero_add, mul_one]
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have hm : IsMetricMean μ (1 / 2 : ℝ) := by
    rw [← hmean_val]
    exact isMetricMean_hilbert_integral (𝕜 := ℝ) hmem
  refine ⟨hprob, hm, ?_⟩
  have hfi0 : Integrable (fun x : ℝ ↦ dist (2 : ℝ) x ^ 2)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by norm_num)).smul_measure (by norm_num)
  have hfi1 : Integrable (fun x : ℝ ↦ dist (2 : ℝ) x ^ 2)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by norm_num)).smul_measure (by norm_num)
  have hsm_d : StronglyMeasurable (fun x : ℝ ↦ dist (2 : ℝ) x ^ 2) :=
    (continuous_const.dist continuous_id |>.pow 2).stronglyMeasurable
  have hint_val : ∫ x, dist (2 : ℝ) x ^ 2 ∂μ = 5 / 2 := by
    rw [show μ = ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) +
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) from rfl,
      integral_add_measure hfi0 hfi1, integral_smul_measure, integral_smul_measure,
      integral_dirac' (fun x : ℝ ↦ dist (2 : ℝ) x ^ 2) 0 hsm_d,
      integral_dirac' (fun x : ℝ ↦ dist (2 : ℝ) x ^ 2) 1 hsm_d]
    simp only [Real.dist_eq, smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat]
    norm_num
  rw [hint_val, Real.dist_eq]
  norm_num

/-- Corollary C.2 Part 2 (`cor:variance-bound-qnt-metric`, `main.tex:986–1005`, repaired to the
integrated hypothesis actually used in line 1002 of the proof): if `m : X → M` satisfies
`E_{s ~ μ}[d(s(x), m(x))^2] ≤ Var_{s ~ μ}[s(x)]` for every `x ∈ X`, then
`τ^2 * (sup_x Var_{s ~ μ}[s(x)])⁻¹ ≤ qnt μ eval τ`. -/
theorem qnt_ge_tau_sq_mul_inv_metricEVariance_of_integrated {Ω X M : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure Ω} {eval : Ω → X → M}
    (heval : ∀ x : X, Measurable (fun s : Ω ↦ eval s x))
    {m : X → M}
    (hint : ∀ x : X, TauCeti.frechetPower 2 (μ.map (fun s ↦ eval s x)) (m x) ≤
      metricEVariance (μ.map (fun s ↦ eval s x)))
    {τ : ℝ≥0∞} (hτ0 : 0 < τ) (hτtop : τ ≠ ⊤) :
    τ ^ 2 * (⨆ x : X, metricEVariance (μ.map (fun s ↦ eval s x)))⁻¹ ≤
      qnt μ eval τ := by
  let V : ℝ≥0∞ := ⨆ x : X, metricEVariance (μ.map (fun s ↦ eval s x))
  have hfrac_le : evalFrac μ eval m τ ≤ V / τ ^ 2 := by
    refine iSup_le fun x ↦ ?_
    have hmeas_d : Measurable (fun y : M ↦ edist (m x) y) :=
      (continuous_edist.comp (continuous_const.prodMk continuous_id)).measurable
    have hslice : MeasurableSet {y : M | τ < edist y (m x)} :=
      measurableSet_lt measurable_const
        (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable
    have hmap : μ {s : Ω | τ < edist (eval s x) (m x)} =
        (μ.map (fun s ↦ eval s x)) {y : M | τ < edist y (m x)} := by
      rw [Measure.map_apply (heval x) hslice]; rfl
    rw [hmap]
    have hsub : {y : M | τ < edist y (m x)} ⊆ {y : M | τ ^ 2 ≤ edist (m x) y ^ 2} := by
      intro y hy
      change τ < edist y (m x) at hy
      change τ ^ 2 ≤ edist (m x) y ^ 2
      rw [edist_comm]
      exact pow_le_pow_left' (le_of_lt hy) 2
    have hmarkov := MeasureTheory.mul_meas_ge_le_lintegral (μ := μ.map (fun s ↦ eval s x))
      (hmeas_d.pow_const 2) (τ ^ 2)
    have hfp : ∫⁻ y, edist (m x) y ^ 2 ∂(μ.map (fun s ↦ eval s x)) =
        TauCeti.frechetPower 2 (μ.map (fun s ↦ eval s x)) (m x) := by
      rw [TauCeti.frechetPower_def]
      refine lintegral_congr fun y ↦ ?_
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [h2]; norm_cast
    rw [hfp] at hmarkov
    have hτ2_0 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ0.ne'
    have hτ2_top : τ ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hτtop
    have hstep : (μ.map (fun s ↦ eval s x)) {y : M | τ < edist y (m x)} ≤
        TauCeti.frechetPower 2 (μ.map (fun s ↦ eval s x)) (m x) / τ ^ 2 := by
      refine le_trans (measure_mono hsub) ?_
      rw [ENNReal.le_div_iff_mul_le (Or.inl hτ2_0) (Or.inl hτ2_top), mul_comm]
      exact hmarkov
    exact le_trans hstep (ENNReal.div_le_div_right
      (le_trans (hint x) (le_iSup (fun z ↦ metricEVariance (μ.map (fun s ↦ eval s z))) x))
      (τ ^ 2))
  have hinv_le : (V / τ ^ 2)⁻¹ ≤ (evalFrac μ eval m τ)⁻¹ := ENNReal.inv_le_inv.mpr hfrac_le
  refine le_trans ?_ (le_trans hinv_le (le_iSup (fun g : X → M ↦ (evalFrac μ eval g τ)⁻¹) m))
  have hτ2_0 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ0.ne'
  have hτ2_top : τ ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hτtop
  rw [ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hτ2_top))
      (Or.inl (ENNReal.inv_ne_top.mpr hτ2_0)),
    inv_inv]

/-- Corollary C.2 Part 2 (`cor:variance-bound-qnt-metric`, `main.tex:988`) in any Hilbert space
`E` over `ℝ` or `ℂ` (including `ℝ`, `ℝ^n`, `ℂ^n`): holds unconditionally for any square-integrable
evaluation family `eval : Ω → X → E`. -/
theorem qnt_ge_tau_sq_mul_inv_metricEVariance_hilbert {𝕜 E Ω X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    [CompleteSpace E] [MeasurableSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {eval : Ω → X → E} (heval : ∀ x : X, Measurable (fun s : Ω ↦ eval s x))
    (hLp : ∀ x : X, MemLp (fun s : Ω ↦ eval s x) 2 μ)
    {τ : ℝ≥0∞} (hτ0 : 0 < τ) (hτtop : τ ≠ ⊤) :
    τ ^ 2 * (⨆ x : X, metricEVariance (μ.map (fun s ↦ eval s x)))⁻¹ ≤
      qnt μ eval τ := by
  let m : X → E := fun x ↦ ∫ y, y ∂(μ.map (fun s ↦ eval s x))
  refine qnt_ge_tau_sq_mul_inv_metricEVariance_of_integrated heval (m := m) (fun x ↦ ?_) hτ0 hτtop
  have : IsProbabilityMeasure (μ.map (fun s ↦ eval s x)) :=
    (Measure.isProbabilityMeasure_map_iff (heval x).aemeasurable).mpr inferInstance
  have hid : MemLp (id : E → E) 2 (μ.map (fun s ↦ eval s x)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (heval x).aemeasurable).mpr (hLp x)
  exact le_of_eq (frechetPower_two_hilbert_integral_eq_metricEVariance (𝕜 := 𝕜) hid)

/-- Corollary C.2 Part 2 under the literal pointwise condition of `main.tex:986`: integrating
`edist v (m x) ^ 2 ≤ (1/2) * E_X[edist v X ^ 2]` over `v ~ μ_x` yields the integrated hypothesis
and hence the improved bound `τ^2 * (sup_x Var[s(x)])⁻¹ ≤ qnt μ eval τ`. -/
theorem qnt_ge_tau_sq_mul_inv_metricEVariance_of_pointwise {Ω X M : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace M] [MeasurableSpace M] [SecondCountableTopology M] [OpensMeasurableSpace M]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {eval : Ω → X → M}
    (heval : ∀ x : X, Measurable (fun s : Ω ↦ eval s x))
    {m : X → M}
    (hpt : ∀ x : X, ∀ v : M,
      edist v (m x) ^ 2 ≤ (2 : ℝ≥0∞)⁻¹ * TauCeti.frechetPower 2 (μ.map (fun s ↦ eval s x)) v)
    {τ : ℝ≥0∞} (hτ0 : 0 < τ) (hτtop : τ ≠ ⊤) :
    τ ^ 2 * (⨆ x : X, metricEVariance (μ.map (fun s ↦ eval s x)))⁻¹ ≤
      qnt μ eval τ := by
  refine qnt_ge_tau_sq_mul_inv_metricEVariance_of_integrated heval (m := m) (fun x ↦ ?_) hτ0 hτtop
  let ν : Measure M := μ.map (fun s ↦ eval s x)
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (heval x).aemeasurable).mpr inferInstance
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [TauCeti.frechetPower_def, metricEVariance]
  have hpow_eq : ∀ a b : M, edist a b ^ (2 : ℝ≥0∞).toReal = edist a b ^ 2 := fun a b ↦ by
    rw [h2]; norm_cast
  simp_rw [hpow_eq, edist_comm (m x)]
  calc ∫⁻ v, edist v (m x) ^ 2 ∂ν
      ≤ ∫⁻ v, (2 : ℝ≥0∞)⁻¹ * TauCeti.frechetPower 2 ν v ∂ν := lintegral_mono (hpt x)
    _ = (2 : ℝ≥0∞)⁻¹ * ∫⁻ v, TauCeti.frechetPower 2 ν v ∂ν := lintegral_const_mul' _ _ (by norm_num)
    _ = (2 : ℝ≥0∞)⁻¹ * ∫⁻ p : M × M, edist p.1 p.2 ^ 2 ∂(ν.prod ν) := by
        congr 1
        have hmeas : Measurable (fun p : M × M ↦ edist p.1 p.2 ^ 2) :=
          continuous_edist.measurable.pow_const 2
        rw [lintegral_prod _ hmeas.aemeasurable]
        refine lintegral_congr fun v ↦ ?_
        rw [TauCeti.frechetPower_def]
        refine lintegral_congr fun y ↦ ?_
        rw [hpow_eq]

end QntVarianceBounds

section NonVacuityWitnesses

/-- A 4-point star metric on `Fin 4` (`0` is the center at distance `1` from leaves `1, 2, 3`, and
distinct leaves are at distance `2`): a concrete non-degenerate metric space where even the literal
pointwise inequality `d(v, m)^2 ≤ (1/2) E_X[d(v, X)^2]` of `main.tex:986` holds for all `v`. -/
def starDist (a b : Fin 4) : ℝ :=
  if a = b then 0 else if a = 0 ∨ b = 0 then 1 else 2

/-- `starDist` is a genuine metric: reflexivity, symmetry, triangle inequality, and separation. -/
theorem starDist_isMetric :
    (∀ a : Fin 4, starDist a a = 0) ∧
    (∀ a b : Fin 4, starDist a b = starDist b a) ∧
    (∀ a b c : Fin 4, starDist a c ≤ starDist a b + starDist b c) ∧
    (∀ a b : Fin 4, starDist a b = 0 → a = b) := by
  refine ⟨fun a ↦ by simp [starDist],
    fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [starDist],
    fun a b c ↦ by fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [starDist],
    fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [starDist] at h ⊢⟩

/-- Concrete non-vacuity witness for Appendix C:
1. On `ℝ`, the uniform distribution on two distinct functions `Bool → ℝ` satisfies Lemma C.1 and
   Corollary C.2 (Parts 1 and 2) with strictly positive finite variance `1 / 4`.
2. On the 4-point star metric space (`Fin 4` with center `0` and uniform distribution on leaves
   `{1, 2, 3}`), the literal pointwise symmetry condition `d(v, 0)^2 ≤ (1/2) E_X[d(v, X)^2]` holds
   for all `v : Fin 4`. -/
theorem metricVariance_nonvacuity :
    (∃ (μ : Measure Bool), IsProbabilityMeasure μ ∧
      (1 / 2 : ℝ≥0∞) ^ 2 *
        (⨆ x : Bool, metricEVariance (μ.map (fun s : Bool ↦ if s = x then (1 : ℝ) else 0)))⁻¹ ≤
        qnt μ (fun s x ↦ if s = x then (1 : ℝ) else 0) (1 / 2)) ∧
    (∀ v : Fin 4,
      starDist v 0 ^ 2 ≤
        (1 / 2 : ℝ) * (((starDist v 1 ^ 2 + starDist v 2 ^ 2 + starDist v 3 ^ 2) / 3))) := by
  refine ⟨?_, fun v ↦ ?_⟩
  · let μ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
    have hprob : IsProbabilityMeasure μ := by
      constructor
      simp only [μ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
        smul_eq_mul, mul_one]
      rw [← two_mul, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    let eval : Bool → Bool → ℝ := fun s x ↦ if s = x then (1 : ℝ) else 0
    have heval : ∀ x : Bool, Measurable (fun s : Bool ↦ eval s x) :=
      fun _ ↦ measurable_of_finite _
    have hLp : ∀ x : Bool, MemLp (fun s : Bool ↦ eval s x) 2 μ := by
      intro x
      refine memLp_two_iff_integrable_sq_norm (heval x).aestronglyMeasurable |>.mpr ?_
      exact Integrable.of_finite
    have hq := qnt_ge_tau_sq_mul_inv_metricEVariance_hilbert (𝕜 := ℝ) (E := ℝ)
      (μ := μ) heval hLp (τ := 1 / 2)
      (ENNReal.div_pos one_ne_zero (by norm_num))
      (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num))
    exact ⟨μ, hprob, hq⟩
  · fin_cases v <;> norm_num [starDist]

end NonVacuityWitnesses

end Papers.arxiv_2310_17716
