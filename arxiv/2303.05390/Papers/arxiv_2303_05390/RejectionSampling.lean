module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Celia García-Pareja, Fabio Nobile,
   "Unbiased likelihood estimation of Wright-Fisher diffusion processes", arXiv:2303.05390,
   https://arxiv.org/abs/2303.05390. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05390.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Sum

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exact Rejection Sampling and Simultaneous Acceptance Method for Wright–Fisher Bridges

This module formalizes Section 3.1 of García-Pareja and Nobile, constructing
the marked Poisson point process on $[0, t] \times [0, 1]$, the exact rejection acceptance
indicator (Algorithm `\label{alg:CWFdiff}`), its Rao–Blackwellized conditional estimator, and
the Simultaneous Acceptance Method (SAM) thinned indicator and
multi-sample estimator.

## Main declarations

* `Papers.arxiv_2303_05390.uniformHorizonMeasure`,
  `Papers.arxiv_2303_05390.uniformUnitMeasure`: normalized uniform probability measures on
  $[0, t]$ ($t > 0$) and $[0, 1]$.
* `Papers.arxiv_2303_05390.MarkedPoissonSpace`,
  `Papers.arxiv_2303_05390.markedPoissonMeasure`: marked Poisson point process on
  $[0, t] \times [0, 1]$ with rate $\lambda \ge 0$ and probability-measure verification.
* `Papers.arxiv_2303_05390.rejectionIndicator`,
  `Papers.arxiv_2303_05390.rejectionPointEstimator`: exact rejection indicator and
  Rao–Blackwellized conditional estimator, with unbiasedness for `bridgeAcceptance` at rate
  $\phi^+(\vartheta) - \phi^-(\vartheta)$.
* `Papers.arxiv_2303_05390.SAMPoissonSpace`,
  `Papers.arxiv_2303_05390.samPoissonMeasure`,
  `Papers.arxiv_2303_05390.samThinningIndicator`,
  `Papers.arxiv_2303_05390.samSingleEstimator`,
  `Papers.arxiv_2303_05390.samEstimator`: Simultaneous Acceptance Method (SAM) thinned
  Poisson process, single-sample and $N$-sample estimators, unbiasedness for `bridgeAcceptance`
  whenever $\phi^+ \ge \phi^+(\vartheta) - \phi^-(\vartheta)$ ($\phi^+ > 0$), $[0, 1]$ bounds,
  and continuity in $\vartheta$.

## Source correspondence

From `UnbiasedEstimation_CWFd.tex` (`arXiv:2303.05390`, Section 3.1):
* `\label{eq:Po_Prob}`, `\label{eq:Indicator_exp}`:
  `markedPoissonMeasure`, `rejectionIndicator`, `integral_rejectionIndicator_eq_bridgeAcceptance`.
* `\label{eq:Est_a_point}`:
  `rejectionPointEstimator`, `integral_rejectionPointEstimator_eq_bridgeAcceptance`.
* `\label{eq:Est_a_simult}`:
  `samPoissonMeasure`, `samThinningIndicator`, `samSingleEstimator`, `samEstimator`,
  `integral_samThinningIndicator_eq_bridgeAcceptance`,
  `integral_samSingleEstimator_eq_bridgeAcceptance`,
  `integral_samEstimator_eq_bridgeAcceptance`.

## Formalization Notes

Two typographical discrepancies in Section 3.1 are corrected in the formal definitions (see
`README.md#formalization-notes`):
1. The Poisson intensity of $\Phi$ in `\label{eq:Po_Prob}` and Algorithm `\label{alg:CWFdiff}` is
   written as $\phi^+(\vartheta)$ rather than the potential oscillation
   $\phi^+(\vartheta) - \phi^-(\vartheta)$.
2. The SAM thinning indicator displays an extra `1 -` in front of
   $\mathbb{I}[U_i < (\phi^+(\vartheta) - \phi^-(\vartheta)) / \phi^+] g(\omega_{t_i}; \vartheta)
   \le \psi_i$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Interval

namespace Papers.arxiv_2303_05390

/-! ### 1. Normalized Uniform Probability Measures on $[0, t]$ and $[0, 1]$ -/

/-- Normalized uniform measure on $[0, t]$ (a probability measure whenever $0 < t$). -/
noncomputable def uniformHorizonMeasure (t : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (1 / t)) • volume.restrict (Set.Icc (0 : ℝ) t)

/-- Definitional unfolding for `uniformHorizonMeasure`. -/
theorem uniformHorizonMeasure_def (t : ℝ) :
    uniformHorizonMeasure t = (ENNReal.ofReal (1 / t)) • volume.restrict (Set.Icc (0 : ℝ) t) :=
  rfl

/-- `uniformHorizonMeasure t` is a probability measure whenever $0 < t$. -/
theorem isProbabilityMeasure_uniformHorizonMeasure {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (uniformHorizonMeasure t) where
  measure_univ := by
    rw [uniformHorizonMeasure_def, smul_apply, Measure.restrict_apply_univ,
      Real.volume_Icc, sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
      one_div_mul_cancel ht.ne', ENNReal.ofReal_one]

/-- Integration against `uniformHorizonMeasure t` equals $\frac{1}{t}\int_0^t f(s)\,\mathrm{d}s$
when $0 < t$. -/
theorem integral_uniformHorizonMeasure {t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) :
    ∫ s, f s ∂uniformHorizonMeasure t = (1 / t) * ∫ s in (0 : ℝ)..t, f s := by
  rw [uniformHorizonMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.le]

/-- Uniform probability measure on $[0, 1]$. -/
noncomputable def uniformUnitMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding for `uniformUnitMeasure`. -/
theorem uniformUnitMeasure_def :
    uniformUnitMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := rfl

instance instIsProbabilityMeasureUniformUnit : IsProbabilityMeasure uniformUnitMeasure where
  measure_univ := by
    rw [uniformUnitMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one]

/-- Expectation of $\mathbb{I}[c \le \psi]$ under $\psi \sim \mathrm{Unif}[0, 1]$ equals
$1 - c$ for $c \in [0, 1]$. -/
theorem integral_uniformUnit_indicator_ge {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ψ, (if c ≤ ψ then (1 : ℝ) else 0) ∂uniformUnitMeasure = 1 - c := by
  have hind : (fun ψ : ℝ ↦ if c ≤ ψ then (1 : ℝ) else 0) =
      (Set.Ici c).indicator (fun _ ↦ (1 : ℝ)) := by ext ψ; simp [Set.indicator_apply]
  have hinter : Set.Ici c ∩ Set.Icc (0 : ℝ) 1 = Set.Icc c 1 := by
    ext ψ; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hc.1.trans h1, h2⟩⟩
  rw [hind, integral_indicator measurableSet_Ici, uniformUnitMeasure_def,
    Measure.restrict_restrict measurableSet_Ici, hinter, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hc.2)]

/-- Expectation of $\mathbb{I}[\psi < r]$ under $\psi \sim \mathrm{Unif}[0, 1]$ equals $r$ for
$r \in [0, 1]$. -/
theorem integral_uniformUnit_indicator_lt {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ψ, (if ψ < r then (1 : ℝ) else 0) ∂uniformUnitMeasure = r := by
  have hind : (fun ψ : ℝ ↦ if ψ < r then (1 : ℝ) else 0) =
      (Set.Iio r).indicator (fun _ ↦ (1 : ℝ)) := by ext ψ; simp [Set.indicator_apply]
  have hinter : Set.Iio r ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 r := by
    ext ψ; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hr.2⟩⟩
  rw [hind, integral_indicator measurableSet_Iio, uniformUnitMeasure_def,
    Measure.restrict_restrict measurableSet_Iio, hinter, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hr.1]

/-! ### 2. Marked Poisson Point Processes on $[0, t] \times [0, 1]$ -/

private lemma measurableEmbedding_sigmaMk {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)] (k : ℕ) :
    MeasurableEmbedding (Sigma.mk k : α k → (j : ℕ) × α j) where
  injective := sigma_mk_injective
  measurable := Measurable.of_le_map (iInf_le _ k)
  measurableSet_image' {u} hu := by
    rw [MeasurableSpace.measurableSet_iInf]
    intro j
    change MeasurableSet (Sigma.mk j ⁻¹' (Sigma.mk k '' u))
    by_cases hj : j = k
    · subst hj; rw [sigma_mk_injective.preimage_image]; exact hu
    · have hpre : Sigma.mk j ⁻¹' (Sigma.mk k '' u) = ∅ :=
        Set.eq_empty_of_forall_notMem fun a ⟨x, _, h⟩ ↦ hj (congr_arg Sigma.fst h).symm
      rw [hpre]; exact MeasurableSet.empty

/-- Sample space $(K, (t_1, \dots, t_K), (\psi_1, \dots, \psi_K))$ of a marked Poisson point
process on $[0, t] \times [0, 1]$. -/
abbrev MarkedPoissonSpace : Type := (k : ℕ) × (Fin k → ℝ) × (Fin k → ℝ)

/-- Poisson probability weight $e^{-\lambda t} (\lambda t)^k / k!$. -/
noncomputable def poissonWeight (rate t : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-rate * t) * ((rate * t) ^ k / (k.factorial : ℝ))

/-- Definitional unfolding for `poissonWeight`. -/
theorem poissonWeight_def (rate t : ℝ) (k : ℕ) :
    poissonWeight rate t k = Real.exp (-rate * t) * ((rate * t) ^ k / (k.factorial : ℝ)) := rfl

/-- Nonnegativity of `poissonWeight` for $\lambda \ge 0$ and $t \ge 0$. -/
theorem poissonWeight_nonneg {rate t : ℝ} (hrate : 0 ≤ rate) (ht : 0 ≤ t) (k : ℕ) :
    0 ≤ poissonWeight rate t k := by
  rw [poissonWeight_def]
  exact mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg (mul_nonneg hrate ht) k)
    (Nat.cast_nonneg _))

/-- Summability of `poissonWeight rate t` with sum $1$. -/
theorem hasSum_poissonWeight (rate t : ℝ) : HasSum (poissonWeight rate t) 1 := by
  have hexp : HasSum (fun k : ℕ ↦ (rate * t) ^ k / (k.factorial : ℝ)) (Real.exp (rate * t)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact Summable.hasSum (NormedSpace.expSeries_div_summable (rate * t))
  have hmul := hexp.mul_left (Real.exp (-rate * t))
  have h1 : Real.exp (-rate * t) * Real.exp (rate * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rwa [h1] at hmul

/-- Total sum $\sum_{k=0}^\infty e^{-\lambda t} (\lambda t)^k / k! = 1$. -/
theorem tsum_poissonWeight (rate t : ℝ) : ∑' k : ℕ, poissonWeight rate t k = 1 :=
  (hasSum_poissonWeight rate t).tsum_eq

private lemma tsum_poissonWeight_mul_pow (rate t q : ℝ) :
    ∑' k : ℕ, poissonWeight rate t k * q ^ k = Real.exp (-rate * t * (1 - q)) := by
  have hexp : HasSum (fun k : ℕ ↦ (rate * t * q) ^ k / (k.factorial : ℝ))
      (Real.exp (rate * t * q)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact Summable.hasSum (NormedSpace.expSeries_div_summable (rate * t * q))
  have hterm : (fun k : ℕ ↦ poissonWeight rate t k * q ^ k) =
      fun k : ℕ ↦ Real.exp (-rate * t) * ((rate * t * q) ^ k / (k.factorial : ℝ)) := by
    ext k; rw [poissonWeight_def, mul_pow]; ring
  rw [hterm, (hexp.mul_left (Real.exp (-rate * t))).tsum_eq, ← Real.exp_add]
  congr 1; ring

private lemma isProbabilityMeasure_poissonSum {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)]
    (ν : ∀ k, Measure (α k)) [∀ k, IsProbabilityMeasure (ν k)]
    {rate t : ℝ} (hrate : 0 ≤ rate) (ht : 0 ≤ t) :
    IsProbabilityMeasure (Measure.sum fun k : ℕ ↦
      (ENNReal.ofReal (poissonWeight rate t k)) •
        (ν k).map (Sigma.mk k : α k → (j : ℕ) × α j)) where
  measure_univ := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm : ∀ k : ℕ,
        ((ENNReal.ofReal (poissonWeight rate t k)) •
          (ν k).map (Sigma.mk k : α k → (j : ℕ) × α j)) Set.univ =
        ENNReal.ofReal (poissonWeight rate t k) := by
      intro k
      rw [smul_apply, Measure.map_apply (measurableEmbedding_sigmaMk k).measurable
        MeasurableSet.univ, Set.preimage_univ, measure_univ, smul_eq_mul, mul_one]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (poissonWeight_nonneg hrate ht)
      (hasSum_poissonWeight rate t).summable, tsum_poissonWeight, ENNReal.ofReal_one]

private lemma integral_poissonSum {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)]
    (ν : ∀ k, Measure (α k)) {rate t : ℝ} (hrate : 0 ≤ rate) (ht : 0 ≤ t)
    {f : ((k : ℕ) × α k) → ℝ} (hfm : StronglyMeasurable f)
    (hf : Integrable f (Measure.sum fun k : ℕ ↦
      (ENNReal.ofReal (poissonWeight rate t k)) • (ν k).map (Sigma.mk k : α k → (j : ℕ) × α j))) :
    ∫ x, f x ∂(Measure.sum fun k : ℕ ↦
      (ENNReal.ofReal (poissonWeight rate t k)) • (ν k).map (Sigma.mk k : α k → (j : ℕ) × α j)) =
      ∑' k : ℕ, poissonWeight rate t k * ∫ z, f ⟨k, z⟩ ∂ν k := by
  rw [integral_sum_measure hf]
  refine tsum_congr fun k ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (poissonWeight_nonneg hrate ht k),
    smul_eq_mul, integral_map_of_stronglyMeasurable (measurableEmbedding_sigmaMk k).measurable hfm]

/-- Fiber law on $[0, t]^k \times [0, 1]^k$ for $k$ i.i.d. marked points. -/
noncomputable def markedPoissonFiber (t : ℝ) (k : ℕ) :
    Measure ((Fin k → ℝ) × (Fin k → ℝ)) :=
  (Measure.pi fun _ : Fin k ↦ uniformHorizonMeasure t).prod
    (Measure.pi fun _ : Fin k ↦ uniformUnitMeasure)

/-- `markedPoissonFiber t k` is a probability measure whenever $0 < t$. -/
theorem isProbabilityMeasure_markedPoissonFiber {t : ℝ} (ht : 0 < t) (k : ℕ) :
    IsProbabilityMeasure (markedPoissonFiber t k) := by
  have := isProbabilityMeasure_uniformHorizonMeasure ht
  unfold markedPoissonFiber; infer_instance

/-- Law of a marked Poisson point process on $[0, t] \times [0, 1]$ with intensity `rate` $\ge 0$
and horizon $0 < t$. -/
noncomputable def markedPoissonMeasure (rate t : ℝ) :
    Measure MarkedPoissonSpace :=
  Measure.sum fun k : ℕ ↦
    (ENNReal.ofReal (poissonWeight rate t k)) •
      (markedPoissonFiber t k).map (Sigma.mk k : _ → MarkedPoissonSpace)

/-- Definitional unfolding for `markedPoissonMeasure`. -/
theorem markedPoissonMeasure_def (rate t : ℝ) :
    markedPoissonMeasure rate t =
      Measure.sum fun k : ℕ ↦
        (ENNReal.ofReal (poissonWeight rate t k)) •
          (markedPoissonFiber t k).map (Sigma.mk k : _ → MarkedPoissonSpace) :=
  rfl

/-- `markedPoissonMeasure rate t` is a probability measure whenever `0 ≤ rate` and `0 < t`. -/
theorem isProbabilityMeasure_markedPoissonMeasure {rate t : ℝ} (hrate : 0 ≤ rate) (ht : 0 < t) :
    IsProbabilityMeasure (markedPoissonMeasure rate t) := by
  have := isProbabilityMeasure_markedPoissonFiber ht
  exact isProbabilityMeasure_poissonSum (markedPoissonFiber t) hrate ht.le

/-- Decomposition of expectations under `markedPoissonMeasure rate t` into Poisson-weighted
fiber integrals. -/
theorem integral_markedPoissonMeasure {rate t : ℝ} (hrate : 0 ≤ rate) (ht : 0 < t)
    {f : MarkedPoissonSpace → ℝ} (hfm : StronglyMeasurable f)
    (hf : Integrable f (markedPoissonMeasure rate t)) :
    ∫ x, f x ∂markedPoissonMeasure rate t =
      ∑' k : ℕ, poissonWeight rate t k * ∫ z, f ⟨k, z⟩ ∂markedPoissonFiber t k :=
  integral_poissonSum (markedPoissonFiber t) hrate ht.le hfm hf

/-- Sample space $(K, (t_1, \dots, t_K), (\psi_1, \dots, \psi_K), (U_1, \dots, U_K))$ for the
Simultaneous Acceptance Method (SAM) thinned marked Poisson point process. -/
abbrev SAMPoissonSpace : Type := (k : ℕ) × (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → ℝ)

/-- Fiber law on $[0, t]^k \times [0, 1]^k \times [0, 1]^k$ for $k$ i.i.d. SAM points. -/
noncomputable def samPoissonFiber (t : ℝ) (k : ℕ) :
    Measure ((Fin k → ℝ) × (Fin k → ℝ) × (Fin k → ℝ)) :=
  (Measure.pi fun _ : Fin k ↦ uniformHorizonMeasure t).prod
    ((Measure.pi fun _ : Fin k ↦ uniformUnitMeasure).prod
      (Measure.pi fun _ : Fin k ↦ uniformUnitMeasure))

/-- `samPoissonFiber t k` is a probability measure whenever $0 < t$. -/
theorem isProbabilityMeasure_samPoissonFiber {t : ℝ} (ht : 0 < t) (k : ℕ) :
    IsProbabilityMeasure (samPoissonFiber t k) := by
  have := isProbabilityMeasure_uniformHorizonMeasure ht
  unfold samPoissonFiber; infer_instance

/-- Law of the SAM thinned marked Poisson point process on $[0, t] \times [0, 1] \times [0, 1]$
with dominating intensity `rate` $\ge 0$ and horizon $0 < t$. -/
noncomputable def samPoissonMeasure (rate t : ℝ) :
    Measure SAMPoissonSpace :=
  Measure.sum fun k : ℕ ↦
    (ENNReal.ofReal (poissonWeight rate t k)) •
      (samPoissonFiber t k).map (Sigma.mk k : _ → SAMPoissonSpace)

/-- Definitional unfolding for `samPoissonMeasure`. -/
theorem samPoissonMeasure_def (rate t : ℝ) :
    samPoissonMeasure rate t =
      Measure.sum fun k : ℕ ↦
        (ENNReal.ofReal (poissonWeight rate t k)) •
          (samPoissonFiber t k).map (Sigma.mk k : _ → SAMPoissonSpace) :=
  rfl

/-- `samPoissonMeasure rate t` is a probability measure whenever `0 ≤ rate` and `0 < t`. -/
theorem isProbabilityMeasure_samPoissonMeasure {rate t : ℝ} (hrate : 0 ≤ rate) (ht : 0 < t) :
    IsProbabilityMeasure (samPoissonMeasure rate t) := by
  have := isProbabilityMeasure_samPoissonFiber ht
  exact isProbabilityMeasure_poissonSum (samPoissonFiber t) hrate ht.le

/-- Decomposition of expectations under `samPoissonMeasure rate t` into Poisson-weighted
fiber integrals. -/
theorem integral_samPoissonMeasure {rate t : ℝ} (hrate : 0 ≤ rate) (ht : 0 < t)
    {f : SAMPoissonSpace → ℝ} (hfm : StronglyMeasurable f)
    (hf : Integrable f (samPoissonMeasure rate t)) :
    ∫ x, f x ∂samPoissonMeasure rate t =
      ∑' k : ℕ, poissonWeight rate t k * ∫ z, f ⟨k, z⟩ ∂samPoissonFiber t k :=
  integral_poissonSum (samPoissonFiber t) hrate ht.le hfm hf

private lemma measurable_sigma_prod {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)]
    {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (f : ((k : ℕ) × α k) × β → γ)
    (hf : ∀ k : ℕ, Measurable (fun p : α k × β ↦ f (⟨k, p.1⟩, p.2))) :
    Measurable f := by
  intro s hs
  have heq : f ⁻¹' s =
      ⋃ k : ℕ, (fun p : α k × β ↦ ((⟨k, p.1⟩ : (k : ℕ) × α k), p.2)) ''
        ((fun p : α k × β ↦ f (⟨k, p.1⟩, p.2)) ⁻¹' s) := by
    ext ⟨⟨k, a⟩, b⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Prod.mk.injEq, Sigma.mk.injEq]
    exact ⟨fun h ↦ ⟨k, (a, b), h, ⟨rfl, HEq.rfl⟩, rfl⟩,
      by rintro ⟨k', ⟨a', b'⟩, h, ⟨rfl, ha⟩, rfl⟩; cases ha; exact h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦
    ((measurableEmbedding_sigmaMk k).prodMap MeasurableEmbedding.id).measurableSet_image.mpr
      (hf k hs)

private lemma integrable_of_measurable_unit_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x)

private lemma measurable_finset_prod {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact measurable_const
  | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_prod_pi_one_sub_eq_exp_neg_pathExcessIntegral {Θ : Type*}
    [TopologicalSpace Θ] (h : WFAssumptions Θ) {t : ℝ} (ht : 0 < t) (ϑ : Θ)
    (ω : WFPathSpace t) {rate : ℝ} {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf0 : ∀ s, 0 ≤ f s) (hf1 : ∀ s, f s ≤ 1)
    (hcal : rate * ∫ s in (0 : ℝ)..t, f s = pathExcessIntegral h ht.le ϑ ω)
    {β : ℕ → Type*} [∀ k, MeasurableSpace (β k)]
    (ν : ∀ k, Measure (β k)) [∀ k, IsProbabilityMeasure (ν k)] :
    ∑' k : ℕ, poissonWeight rate t k *
      ∫ z : (Fin k → ℝ) × β k, (∏ i : Fin k, (1 - f (z.1 i)))
      ∂((Measure.pi fun _ : Fin k ↦ uniformHorizonMeasure t).prod (ν k)) =
    Real.exp (-pathExcessIntegral h ht.le ϑ ω) := by
  have := isProbabilityMeasure_uniformHorizonMeasure ht
  have hfib : ∀ k : ℕ,
      (∫ z : (Fin k → ℝ) × β k, (∏ i : Fin k, (1 - f (z.1 i)))
        ∂((Measure.pi fun _ : Fin k ↦ uniformHorizonMeasure t).prod (ν k))) =
      (1 - (1 / t) * ∫ s in (0 : ℝ)..t, f s) ^ k := by
    intro k
    have hint : Integrable (fun z : (Fin k → ℝ) × β k ↦ ∏ i : Fin k, (1 - f (z.1 i)))
        ((Measure.pi fun _ : Fin k ↦ uniformHorizonMeasure t).prod (ν k)) := by
      refine integrable_of_measurable_unit_bounds _ ?_
        (fun z ↦ Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hf1 _))
        (fun z ↦ Finset.prod_le_one₀
          (fun i _ ↦ sub_nonneg.mpr (hf1 _)) (fun i _ ↦ sub_le_self _ (hf0 _)))
      exact measurable_finset_prod Finset.univ fun i _ ↦
        measurable_const.sub (hf_cont.measurable.comp ((measurable_pi_apply i).comp measurable_fst))
    rw [integral_prod _ hint]
    simp only [integral_const, probReal_univ, one_smul]
    rw [integral_fintype_prod_eq_pow (fun s : ℝ ↦ 1 - f s), Fintype.card_fin]
    congr 1
    have hf_int : Integrable f (uniformHorizonMeasure t) :=
      integrable_of_measurable_unit_bounds _ hf_cont.measurable hf0 hf1
    rw [integral_sub (integrable_const 1) hf_int, integral_const, probReal_univ, one_smul,
      integral_uniformHorizonMeasure ht]
  simp_rw [hfib]
  rw [tsum_poissonWeight_mul_pow]
  congr 1
  have hcancel : -rate * t * (1 - (1 - (1 / t) * ∫ s in (0 : ℝ)..t, f s)) =
      -(rate * ∫ s in (0 : ℝ)..t, f s) := by
    have htne : t ≠ 0 := ht.ne'
    field_simp [htne]; ring
  rw [hcancel, hcal]

private lemma integral_prod_eq_bridgeAcceptance {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) {t : ℝ} (ht : 0 ≤ t) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (μNeutralBridge : Measure (WFPathSpace t)) [IsProbabilityMeasure μNeutralBridge]
    (ϑ : Θ) {est : Ω → WFPathSpace t → ℝ}
    (hm : Measurable (fun p : Ω × WFPathSpace t ↦ est p.1 p.2))
    (h0 : ∀ Φ ω, 0 ≤ est Φ ω) (h1 : ∀ Φ ω, est Φ ω ≤ 1)
    (hinner : ∀ ω, ∫ Φ, est Φ ω ∂μ = Real.exp (-pathExcessIntegral h ht ϑ ω)) :
    ∫ p : Ω × WFPathSpace t, est p.1 p.2 ∂μ.prod μNeutralBridge =
      bridgeAcceptance h ht μNeutralBridge ϑ := by
  have hint : Integrable (fun p : Ω × WFPathSpace t ↦ est p.1 p.2) (μ.prod μNeutralBridge) :=
    integrable_of_measurable_unit_bounds _ hm (fun p ↦ h0 p.1 p.2) (fun p ↦ h1 p.1 p.2)
  rw [integral_prod_symm _ hint]
  simp_rw [hinner]
  rfl

/-! ### 3. Exact Rejection Sampling Indicator and Conditional Estimator -/

/-- Exact rejection sampling acceptance indicator (Algorithm `\label{alg:CWFdiff}`)
$$I(\vartheta, \Phi, \omega) = \prod_{i=1}^K \mathbb{I}\!\left[
  \frac{\phi(\omega_{t_i}; \vartheta) - \phi^-(\vartheta)}{\phi^+(\vartheta) - \phi^-(\vartheta)}
  \le \psi_i\right].$$ -/
noncomputable def rejectionIndicator {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) (Φ : MarkedPoissonSpace) (ω : WFPathSpace t) : ℝ :=
  ∏ i : Fin Φ.1,
    if h.normalizedExcess (clampUnit (ω (clampHorizon ht (Φ.2.1 i)))) ϑ ≤ Φ.2.2 i then 1 else 0

/-- Definitional unfolding for `rejectionIndicator`. -/
theorem rejectionIndicator_def {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) (Φ : MarkedPoissonSpace) (ω : WFPathSpace t) :
    rejectionIndicator h ht ϑ Φ ω =
      ∏ i : Fin Φ.1,
        if h.normalizedExcess (clampUnit (ω (clampHorizon ht (Φ.2.1 i)))) ϑ ≤ Φ.2.2 i
        then 1 else 0 := rfl

/-- Definitional unfolding for `rejectionIndicator` on a $k$-point fiber. -/
theorem rejectionIndicator_mk {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) (k : ℕ) (z : (Fin k → ℝ) × (Fin k → ℝ))
    (ω : WFPathSpace t) :
    rejectionIndicator h ht ϑ ⟨k, z⟩ ω =
      ∏ i : Fin k,
        if h.normalizedExcess (clampUnit (ω (clampHorizon ht (z.1 i)))) ϑ ≤ z.2 i
        then 1 else 0 := rfl

/-- Nonnegativity $0 \le I(\vartheta, \Phi, \omega)$. -/
theorem rejectionIndicator_nonneg {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) (Φ : MarkedPoissonSpace) (ω : WFPathSpace t) :
    0 ≤ rejectionIndicator h ht ϑ Φ ω := by
  simp only [rejectionIndicator_def]
  exact Finset.prod_nonneg fun i _ ↦ by split_ifs <;> norm_num

/-- Upper bound $I(\vartheta, \Phi, \omega) \le 1$. -/
theorem rejectionIndicator_le_one {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) (Φ : MarkedPoissonSpace) (ω : WFPathSpace t) :
    rejectionIndicator h ht ϑ Φ ω ≤ 1 := by
  simp only [rejectionIndicator_def]
  exact Finset.prod_le_one₀
    (fun i _ ↦ by split_ifs <;> norm_num) (fun i _ ↦ by split_ifs <;> norm_num)

/-- Rao–Blackwellized conditional point estimator obtained by
integrating `rejectionIndicator` over the uniform marks $\Psi$:
$$a(\Upsilon, \omega; \vartheta) = \prod_{i=1}^K \left(
  1 - \frac{\phi(\omega_{t_i}; \vartheta) - \phi^-(\vartheta)}
  {\phi^+(\vartheta) - \phi^-(\vartheta)}\right).$$ -/
noncomputable def rejectionPointEstimator {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) (Φ : MarkedPoissonSpace) (ω : WFPathSpace t) : ℝ :=
  ∏ i : Fin Φ.1, (1 - h.normalizedExcess (clampUnit (ω (clampHorizon ht (Φ.2.1 i)))) ϑ)

/-- Definitional unfolding for `rejectionPointEstimator`. -/
theorem rejectionPointEstimator_def {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) (Φ : MarkedPoissonSpace) (ω : WFPathSpace t) :
    rejectionPointEstimator h ht ϑ Φ ω =
      ∏ i : Fin Φ.1,
        (1 - h.normalizedExcess (clampUnit (ω (clampHorizon ht (Φ.2.1 i)))) ϑ) := rfl

/-- Definitional unfolding for `rejectionPointEstimator` on a $k$-point fiber. -/
theorem rejectionPointEstimator_mk {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) (k : ℕ) (z : (Fin k → ℝ) × (Fin k → ℝ))
    (ω : WFPathSpace t) :
    rejectionPointEstimator h ht ϑ ⟨k, z⟩ ω =
      ∏ i : Fin k, (1 - h.normalizedExcess (clampUnit (ω (clampHorizon ht (z.1 i)))) ϑ) := rfl

/-- Nonnegativity $0 \le a(\Upsilon, \omega; \vartheta)$. -/
theorem rejectionPointEstimator_nonneg {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) (Φ : MarkedPoissonSpace) (ω : WFPathSpace t) :
    0 ≤ rejectionPointEstimator h ht ϑ Φ ω := by
  simp only [rejectionPointEstimator_def]
  exact Finset.prod_nonneg fun i _ ↦
    sub_nonneg.mpr (h.normalizedExcess_le_one ϑ (clampUnit_mem_Icc _))

/-- Upper bound $a(\Upsilon, \omega; \vartheta) \le 1$. -/
theorem rejectionPointEstimator_le_one {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) (Φ : MarkedPoissonSpace) (ω : WFPathSpace t) :
    rejectionPointEstimator h ht ϑ Φ ω ≤ 1 := by
  simp only [rejectionPointEstimator_def]
  refine Finset.prod_le_one₀
    (fun i _ ↦ sub_nonneg.mpr (h.normalizedExcess_le_one ϑ (clampUnit_mem_Icc _)))
    (fun i _ ↦ sub_le_self _ (h.normalizedExcess_nonneg ϑ (clampUnit_mem_Icc _)))

private lemma continuous_normalizedExcess_path {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) :
    Continuous (fun p : ℝ × WFPathSpace t ↦
      h.normalizedExcess (clampUnit (p.2 (clampHorizon ht p.1))) ϑ) := by
  have hev : Continuous (fun p : ℝ × WFPathSpace t ↦
      clampUnit (p.2 (clampHorizon ht p.1))) :=
    continuous_clampUnit.comp (continuous_eval.comp (continuous_snd.prodMk
      ((continuous_clampHorizon ht).comp continuous_fst)))
  have hpot : Continuous (fun p : ℝ × WFPathSpace t ↦
      h.potential (clampUnit (p.2 (clampHorizon ht p.1))) ϑ) :=
    (h.continuousOn_potential_fst ϑ).comp_continuous hev fun _ ↦ clampUnit_mem_Icc _
  simp only [WFAssumptions.normalizedExcess_def]
  exact (hpot.sub continuous_const).div_const _

private lemma measurable_normalizedExcess_path {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) :
    Measurable (fun p : ℝ × WFPathSpace t ↦
      h.normalizedExcess (clampUnit (p.2 (clampHorizon ht p.1))) ϑ) := by
  have : SecondCountableTopologyEither ℝ (WFPathSpace t) := ⟨Or.inl inferInstance⟩
  exact (continuous_normalizedExcess_path h ht ϑ).measurable

private lemma measurable_coord_normalizedExcess {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) {γ : Type*} [MeasurableSpace γ]
    {k : ℕ} (i : Fin k) :
    Measurable (fun q : ((Fin k → ℝ) × γ) × WFPathSpace t ↦
      h.normalizedExcess (clampUnit (q.2 (clampHorizon ht (q.1.1 i)))) ϑ) :=
  Measurable.comp
    (g := fun p : ℝ × WFPathSpace t ↦
      h.normalizedExcess (clampUnit (p.2 (clampHorizon ht p.1))) ϑ)
    (f := fun q : ((Fin k → ℝ) × γ) × WFPathSpace t ↦ (q.1.1 i, q.2))
    (measurable_normalizedExcess_path h ht ϑ)
    (((measurable_pi_apply i).comp measurable_fst.fst).prodMk measurable_snd)

private lemma measurable_rejectionIndicator_prod {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) :
    Measurable (fun p : MarkedPoissonSpace × WFPathSpace t ↦
      rejectionIndicator h ht ϑ p.1 p.2) := by
  refine measurable_sigma_prod (α := fun k ↦ (Fin k → ℝ) × (Fin k → ℝ)) (β := WFPathSpace t)
    (fun p ↦ rejectionIndicator h ht ϑ p.1 p.2) fun k ↦ ?_
  simp only [rejectionIndicator_mk]
  refine measurable_finset_prod Finset.univ fun i _ ↦ ?_
  have hψ : Measurable (fun q : ((Fin k → ℝ) × (Fin k → ℝ)) × WFPathSpace t ↦ q.1.2 i) :=
    (measurable_pi_apply i).comp measurable_fst.snd
  exact measurable_const.ite (measurableSet_le (measurable_coord_normalizedExcess h ht ϑ i) hψ)
    measurable_const

private lemma measurable_rejectionPointEstimator_prod {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) :
    Measurable (fun p : MarkedPoissonSpace × WFPathSpace t ↦
      rejectionPointEstimator h ht ϑ p.1 p.2) := by
  refine measurable_sigma_prod (α := fun k ↦ (Fin k → ℝ) × (Fin k → ℝ)) (β := WFPathSpace t)
    (fun p ↦ rejectionPointEstimator h ht ϑ p.1 p.2) fun k ↦ ?_
  simp only [rejectionPointEstimator_mk]
  exact measurable_finset_prod Finset.univ fun i _ ↦
    measurable_const.sub (measurable_coord_normalizedExcess h ht ϑ i)

private lemma integral_fiber_rejectionIndicator {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) {t : ℝ} (ht : 0 < t) (ϑ : Θ) (ω : WFPathSpace t) (k : ℕ) :
    ∫ z : (Fin k → ℝ) × (Fin k → ℝ),
      rejectionIndicator h ht.le ϑ ⟨k, z⟩ ω ∂markedPoissonFiber t k =
    ∫ z : (Fin k → ℝ) × (Fin k → ℝ),
      rejectionPointEstimator h ht.le ϑ ⟨k, z⟩ ω ∂markedPoissonFiber t k := by
  have := isProbabilityMeasure_uniformHorizonMeasure ht
  have := isProbabilityMeasure_markedPoissonFiber ht k
  have hint1 : Integrable (fun z : (Fin k → ℝ) × (Fin k → ℝ) ↦
      rejectionIndicator h ht.le ϑ ⟨k, z⟩ ω) (markedPoissonFiber t k) :=
    integrable_of_measurable_unit_bounds _
      ((measurable_rejectionIndicator_prod h ht.le ϑ).comp
        ((measurableEmbedding_sigmaMk k).measurable.prodMk measurable_const))
      (fun z ↦ rejectionIndicator_nonneg h ht.le ϑ ⟨k, z⟩ ω)
      (fun z ↦ rejectionIndicator_le_one h ht.le ϑ ⟨k, z⟩ ω)
  have hint2 : Integrable (fun z : (Fin k → ℝ) × (Fin k → ℝ) ↦
      rejectionPointEstimator h ht.le ϑ ⟨k, z⟩ ω) (markedPoissonFiber t k) :=
    integrable_of_measurable_unit_bounds _
      ((measurable_rejectionPointEstimator_prod h ht.le ϑ).comp
        ((measurableEmbedding_sigmaMk k).measurable.prodMk measurable_const))
      (fun z ↦ rejectionPointEstimator_nonneg h ht.le ϑ ⟨k, z⟩ ω)
      (fun z ↦ rejectionPointEstimator_le_one h ht.le ϑ ⟨k, z⟩ ω)
  rw [markedPoissonFiber, integral_prod _ hint1, integral_prod _ hint2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ts ↦ ?_)
  dsimp only
  simp only [rejectionIndicator_mk, rejectionPointEstimator_mk]
  conv_rhs => simp only [integral_const, probReal_univ, one_smul]
  rw [integral_fintype_prod_eq_prod
    (fun (i : Fin k) (ψ : ℝ) ↦
      if h.normalizedExcess (clampUnit (ω (clampHorizon ht.le (ts i)))) ϑ ≤ ψ then (1 : ℝ) else 0)]
  refine Finset.prod_congr (rfl : (Finset.univ : Finset (Fin k)) = Finset.univ) fun i _ ↦ ?_
  exact integral_uniformUnit_indicator_ge
    ⟨h.normalizedExcess_nonneg ϑ (clampUnit_mem_Icc _),
      h.normalizedExcess_le_one ϑ (clampUnit_mem_Icc _)⟩

private lemma osc_mul_integral_normalizedExcess {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) (ω : WFPathSpace t) :
    (h.phiUpper ϑ - h.phiLower ϑ) *
      (∫ s in (0 : ℝ)..t, h.normalizedExcess (clampUnit (ω (clampHorizon ht s))) ϑ) =
    pathExcessIntegral h ht ϑ ω := by
  rw [← intervalIntegral.integral_const_mul, pathExcessIntegral_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [WFAssumptions.normalizedExcess_def, pathExcessIntegrand_def]
  rcases eq_or_lt_of_le (h.phiOsc_nonneg ϑ) with h0 | hpos
  · have hpot : h.potential (clampUnit (ω (clampHorizon ht s))) ϑ = h.phiLower ϑ :=
      le_antisymm
        ((h.potential_le_phiUpper ϑ _ (clampUnit_mem_Icc _)).trans (sub_eq_zero.mp h0.symm).le)
        (h.phiLower_le_potential ϑ _ (clampUnit_mem_Icc _))
    simp [← h0, hpot]
  · exact mul_div_cancel₀ _ hpos.ne'

/-- Pathwise conditional expectation of `rejectionPointEstimator` under the marked Poisson
process of rate $\phi^+(\vartheta) - \phi^-(\vartheta)$ equals
$\exp(-\int_0^t (\phi(\omega_s; \vartheta) - \phi^-(\vartheta))\,\mathrm{d}s)$. -/
theorem integral_rejectionPointEstimator_eq_exp_neg_pathExcessIntegral {Θ : Type*}
    [TopologicalSpace Θ] (h : WFAssumptions Θ) {t : ℝ} (ht : 0 < t) (ϑ : Θ)
    (ω : WFPathSpace t) :
    ∫ Φ : MarkedPoissonSpace, rejectionPointEstimator h ht.le ϑ Φ ω
      ∂markedPoissonMeasure (h.phiUpper ϑ - h.phiLower ϑ) t =
    Real.exp (-pathExcessIntegral h ht.le ϑ ω) := by
  have := isProbabilityMeasure_markedPoissonMeasure (h.phiOsc_nonneg ϑ) ht
  have hm : Measurable (fun Φ : MarkedPoissonSpace ↦ rejectionPointEstimator h ht.le ϑ Φ ω) :=
    (measurable_rejectionPointEstimator_prod h ht.le ϑ).comp (measurable_id.prodMk measurable_const)
  have hint : Integrable (fun Φ : MarkedPoissonSpace ↦ rejectionPointEstimator h ht.le ϑ Φ ω)
      (markedPoissonMeasure (h.phiUpper ϑ - h.phiLower ϑ) t) :=
    integrable_of_measurable_unit_bounds _ hm
      (fun Φ ↦ rejectionPointEstimator_nonneg h ht.le ϑ Φ ω)
      (fun Φ ↦ rejectionPointEstimator_le_one h ht.le ϑ Φ ω)
  rw [integral_markedPoissonMeasure (h.phiOsc_nonneg ϑ) ht hm.stronglyMeasurable hint]
  simp only [rejectionPointEstimator_def, markedPoissonFiber]
  exact integral_prod_pi_one_sub_eq_exp_neg_pathExcessIntegral h ht ϑ ω
    ((continuous_normalizedExcess_path h ht.le ϑ).comp (continuous_id.prodMk continuous_const))
    (fun s ↦ h.normalizedExcess_nonneg ϑ (clampUnit_mem_Icc _))
    (fun s ↦ h.normalizedExcess_le_one ϑ (clampUnit_mem_Icc _))
    (osc_mul_integral_normalizedExcess h ht.le ϑ ω)
    (fun k ↦ Measure.pi fun _ : Fin k ↦ uniformUnitMeasure)

/-- Pathwise conditional expectation of `rejectionIndicator` under the
marked Poisson process of rate $\phi^+(\vartheta) - \phi^-(\vartheta)$ equals
$\exp(-\int_0^t (\phi(\omega_s; \vartheta) - \phi^-(\vartheta))\,\mathrm{d}s)$. -/
theorem integral_rejectionIndicator_eq_exp_neg_pathExcessIntegral {Θ : Type*}
    [TopologicalSpace Θ] (h : WFAssumptions Θ) {t : ℝ} (ht : 0 < t) (ϑ : Θ)
    (ω : WFPathSpace t) :
    ∫ Φ : MarkedPoissonSpace, rejectionIndicator h ht.le ϑ Φ ω
      ∂markedPoissonMeasure (h.phiUpper ϑ - h.phiLower ϑ) t =
    Real.exp (-pathExcessIntegral h ht.le ϑ ω) := by
  have := isProbabilityMeasure_markedPoissonMeasure (h.phiOsc_nonneg ϑ) ht
  have hm : Measurable (fun Φ : MarkedPoissonSpace ↦ rejectionIndicator h ht.le ϑ Φ ω) :=
    (measurable_rejectionIndicator_prod h ht.le ϑ).comp (measurable_id.prodMk measurable_const)
  have hint : Integrable (fun Φ : MarkedPoissonSpace ↦ rejectionIndicator h ht.le ϑ Φ ω)
      (markedPoissonMeasure (h.phiUpper ϑ - h.phiLower ϑ) t) :=
    integrable_of_measurable_unit_bounds _ hm
      (fun Φ ↦ rejectionIndicator_nonneg h ht.le ϑ Φ ω)
      (fun Φ ↦ rejectionIndicator_le_one h ht.le ϑ Φ ω)
  rw [integral_markedPoissonMeasure (h.phiOsc_nonneg ϑ) ht hm.stronglyMeasurable hint]
  simp_rw [integral_fiber_rejectionIndicator h ht ϑ ω]
  simp only [rejectionPointEstimator_def, markedPoissonFiber]
  exact integral_prod_pi_one_sub_eq_exp_neg_pathExcessIntegral h ht ϑ ω
    ((continuous_normalizedExcess_path h ht.le ϑ).comp (continuous_id.prodMk continuous_const))
    (fun s ↦ h.normalizedExcess_nonneg ϑ (clampUnit_mem_Icc _))
    (fun s ↦ h.normalizedExcess_le_one ϑ (clampUnit_mem_Icc _))
    (osc_mul_integral_normalizedExcess h ht.le ϑ ω)
    (fun k ↦ Measure.pi fun _ : Fin k ↦ uniformUnitMeasure)

/-- Unbiasedness of the exact rejection indicator for the bridge
acceptance probability $a(x, y; \vartheta)$. -/
theorem integral_rejectionIndicator_eq_bridgeAcceptance {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) {t : ℝ} (ht : 0 < t)
    (μNeutralBridge : Measure (WFPathSpace t)) [IsProbabilityMeasure μNeutralBridge]
    (ϑ : Θ) :
    ∫ p : MarkedPoissonSpace × WFPathSpace t,
      rejectionIndicator h ht.le ϑ p.1 p.2
      ∂(markedPoissonMeasure (h.phiUpper ϑ - h.phiLower ϑ) t).prod μNeutralBridge =
    bridgeAcceptance h ht.le μNeutralBridge ϑ := by
  have := isProbabilityMeasure_markedPoissonMeasure (h.phiOsc_nonneg ϑ) ht
  exact integral_prod_eq_bridgeAcceptance h ht.le _ μNeutralBridge ϑ
    (measurable_rejectionIndicator_prod h ht.le ϑ)
    (rejectionIndicator_nonneg h ht.le ϑ) (rejectionIndicator_le_one h ht.le ϑ)
    (integral_rejectionIndicator_eq_exp_neg_pathExcessIntegral h ht ϑ)

/-- Unbiasedness of the Rao–Blackwellized conditional point estimator
for $a(x, y; \vartheta)$. -/
theorem integral_rejectionPointEstimator_eq_bridgeAcceptance {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) {t : ℝ} (ht : 0 < t)
    (μNeutralBridge : Measure (WFPathSpace t)) [IsProbabilityMeasure μNeutralBridge]
    (ϑ : Θ) :
    ∫ p : MarkedPoissonSpace × WFPathSpace t,
      rejectionPointEstimator h ht.le ϑ p.1 p.2
      ∂(markedPoissonMeasure (h.phiUpper ϑ - h.phiLower ϑ) t).prod μNeutralBridge =
    bridgeAcceptance h ht.le μNeutralBridge ϑ := by
  have := isProbabilityMeasure_markedPoissonMeasure (h.phiOsc_nonneg ϑ) ht
  exact integral_prod_eq_bridgeAcceptance h ht.le _ μNeutralBridge ϑ
    (measurable_rejectionPointEstimator_prod h ht.le ϑ)
    (rejectionPointEstimator_nonneg h ht.le ϑ) (rejectionPointEstimator_le_one h ht.le ϑ)
    (integral_rejectionPointEstimator_eq_exp_neg_pathExcessIntegral h ht ϑ)

/-! ### 4. Simultaneous Acceptance Method (SAM) -/

/-- Simultaneous Acceptance Method (SAM) thinned acceptance indicator using independent thinning
marks $U_i \sim \mathrm{Unif}[0, 1]$ with retention probability
$(\phi^+(\vartheta) - \phi^-(\vartheta)) / \phi^+$:
$$I_{\mathrm{SAM}}(\vartheta, \Phi_+, U, \omega) = \prod_{i=1}^K \mathbb{I}\!\left[
  \mathbb{I}\!\left[U_i < \frac{\phi^+(\vartheta) - \phi^-(\vartheta)}{\phi^+}\right]
  g(\omega_{t_i}; \vartheta) \le \psi_i\right].$$ -/
noncomputable def samThinningIndicator {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (phiPlus : ℝ) (ϑ : Θ) (Φ : SAMPoissonSpace) (ω : WFPathSpace t) :
    ℝ :=
  ∏ i : Fin Φ.1,
    if (if Φ.2.2.2 i < (h.phiUpper ϑ - h.phiLower ϑ) / phiPlus
      then h.normalizedExcess (clampUnit (ω (clampHorizon ht (Φ.2.1 i)))) ϑ
      else 0) ≤ Φ.2.2.1 i
    then 1 else 0

/-- Definitional unfolding for `samThinningIndicator`. -/
theorem samThinningIndicator_def {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (phiPlus : ℝ) (ϑ : Θ) (Φ : SAMPoissonSpace) (ω : WFPathSpace t) :
    samThinningIndicator h ht phiPlus ϑ Φ ω =
      ∏ i : Fin Φ.1,
        if (if Φ.2.2.2 i < (h.phiUpper ϑ - h.phiLower ϑ) / phiPlus
          then h.normalizedExcess (clampUnit (ω (clampHorizon ht (Φ.2.1 i)))) ϑ
          else 0) ≤ Φ.2.2.1 i
        then 1 else 0 := rfl

/-- Definitional unfolding for `samThinningIndicator` on a $k$-point fiber. -/
theorem samThinningIndicator_mk {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (phiPlus : ℝ) (ϑ : Θ) (k : ℕ)
    (z : (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → ℝ)) (ω : WFPathSpace t) :
    samThinningIndicator h ht phiPlus ϑ ⟨k, z⟩ ω =
      ∏ i : Fin k,
        if (if z.2.2 i < (h.phiUpper ϑ - h.phiLower ϑ) / phiPlus
          then h.normalizedExcess (clampUnit (ω (clampHorizon ht (z.1 i)))) ϑ
          else 0) ≤ z.2.1 i
        then 1 else 0 := rfl

/-- Nonnegativity $0 \le I_{\mathrm{SAM}}(\vartheta, \Phi_+, U, \omega)$. -/
theorem samThinningIndicator_nonneg {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (phiPlus : ℝ) (ϑ : Θ) (Φ : SAMPoissonSpace) (ω : WFPathSpace t) :
    0 ≤ samThinningIndicator h ht phiPlus ϑ Φ ω := by
  simp only [samThinningIndicator_def]
  exact Finset.prod_nonneg fun i _ ↦ by split_ifs <;> norm_num

/-- Upper bound $I_{\mathrm{SAM}}(\vartheta, \Phi_+, U, \omega) \le 1$. -/
theorem samThinningIndicator_le_one {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (phiPlus : ℝ) (ϑ : Θ) (Φ : SAMPoissonSpace) (ω : WFPathSpace t) :
    samThinningIndicator h ht phiPlus ϑ Φ ω ≤ 1 := by
  simp only [samThinningIndicator_def]
  exact Finset.prod_le_one₀
    (fun i _ ↦ by split_ifs <;> norm_num) (fun i _ ↦ by split_ifs <;> norm_num)

/-- Single-sample SAM estimator
$$a(\Upsilon_+^j, \omega^j, x, y; \vartheta) =
  \prod_{i=1}^{K^j} \left(1 - \frac{\phi(\omega^j_{t_i^j}; \vartheta) - \phi^-(\vartheta)}
  {\phi^+}\right).$$ -/
noncomputable def samSingleEstimator {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (phiPlus : ℝ) (ϑ : Θ) (Φ : SAMPoissonSpace) (ω : WFPathSpace t) :
    ℝ :=
  ∏ i : Fin Φ.1,
    (1 - (h.potential (clampUnit (ω (clampHorizon ht (Φ.2.1 i)))) ϑ - h.phiLower ϑ) / phiPlus)

/-- Definitional unfolding for `samSingleEstimator`. -/
theorem samSingleEstimator_def {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (phiPlus : ℝ) (ϑ : Θ) (Φ : SAMPoissonSpace) (ω : WFPathSpace t) :
    samSingleEstimator h ht phiPlus ϑ Φ ω =
      ∏ i : Fin Φ.1,
        (1 - (h.potential (clampUnit (ω (clampHorizon ht (Φ.2.1 i)))) ϑ - h.phiLower ϑ) /
          phiPlus) := rfl

/-- Definitional unfolding for `samSingleEstimator` on a $k$-point fiber. -/
theorem samSingleEstimator_mk {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (phiPlus : ℝ) (ϑ : Θ) (k : ℕ)
    (z : (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → ℝ)) (ω : WFPathSpace t) :
    samSingleEstimator h ht phiPlus ϑ ⟨k, z⟩ ω =
      ∏ i : Fin k,
        (1 - (h.potential (clampUnit (ω (clampHorizon ht (z.1 i)))) ϑ - h.phiLower ϑ) /
          phiPlus) := rfl

/-- Nonnegativity $0 \le a(\Upsilon_+^j, \omega^j, x, y; \vartheta)$ whenever $0 < \phi^+$ and
$\phi^+(\vartheta) - \phi^-(\vartheta) \le \phi^+$. -/
theorem samSingleEstimator_nonneg {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) {phiPlus : ℝ} (hphi : 0 < phiPlus) {ϑ : Θ}
    (hle : h.phiUpper ϑ - h.phiLower ϑ ≤ phiPlus) (Φ : SAMPoissonSpace) (ω : WFPathSpace t) :
    0 ≤ samSingleEstimator h ht phiPlus ϑ Φ ω := by
  simp only [samSingleEstimator_def]
  refine Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr ?_
  rw [div_le_one hphi]
  exact (sub_le_sub_right (h.potential_le_phiUpper ϑ _ (clampUnit_mem_Icc _)) _).trans hle

/-- Upper bound $a(\Upsilon_+^j, \omega^j, x, y; \vartheta) \le 1$ whenever $0 < \phi^+$ and
$\phi^+(\vartheta) - \phi^-(\vartheta) \le \phi^+$. -/
theorem samSingleEstimator_le_one {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) {phiPlus : ℝ} (hphi : 0 < phiPlus) {ϑ : Θ}
    (hle : h.phiUpper ϑ - h.phiLower ϑ ≤ phiPlus) (Φ : SAMPoissonSpace) (ω : WFPathSpace t) :
    samSingleEstimator h ht phiPlus ϑ Φ ω ≤ 1 := by
  simp only [samSingleEstimator_def]
  refine Finset.prod_le_one₀
    (fun i _ ↦ sub_nonneg.mpr ((div_le_one hphi).mpr
      ((sub_le_sub_right (h.potential_le_phiUpper ϑ _ (clampUnit_mem_Icc _)) _).trans hle)))
    (fun i _ ↦ sub_le_self _ (div_nonneg
      (sub_nonneg.mpr (h.phiLower_le_potential ϑ _ (clampUnit_mem_Icc _))) hphi.le))

/-- Continuity of $\vartheta \mapsto a(\Upsilon_+^j, \omega^j, x, y; \vartheta)$ on $\Theta$. -/
theorem continuous_samSingleEstimator {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (phiPlus : ℝ) (Φ : SAMPoissonSpace) (ω : WFPathSpace t) :
    Continuous (fun ϑ : Θ ↦ samSingleEstimator h ht phiPlus ϑ Φ ω) := by
  simp only [samSingleEstimator_def]
  have hprod : ∀ s : Finset (Fin Φ.1),
      Continuous (fun ϑ : Θ ↦ ∏ i ∈ s,
        (1 - (h.potential (clampUnit (ω (clampHorizon ht (Φ.2.1 i)))) ϑ - h.phiLower ϑ) /
          phiPlus)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact continuous_const
    | @insert a s ha ih =>
        simp only [Finset.prod_insert ha]
        have hpot : Continuous (fun ϑ : Θ ↦
            h.potential (clampUnit (ω (clampHorizon ht (Φ.2.1 a)))) ϑ) :=
          h.continuous_potential_snd _ (clampUnit_mem_Icc _)
        exact (continuous_const.sub ((hpot.sub h.continuous_phiLower).div_const phiPlus)).mul ih
  exact hprod Finset.univ

/-- Multi-sample Simultaneous Acceptance Method (SAM) unbiased estimator
$$a(\Upsilon_+, \omega, x, y; \vartheta) =
  \frac{1}{N} \sum_{j=1}^N a(\Upsilon_+^j, \omega^j, x, y; \vartheta).$$ -/
noncomputable def samEstimator {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (phiPlus : ℝ) (ϑ : Θ) (N : ℕ)
    (samples : Fin N → SAMPoissonSpace × WFPathSpace t) : ℝ :=
  (1 / (N : ℝ)) * ∑ j : Fin N, samSingleEstimator h ht phiPlus ϑ (samples j).1 (samples j).2

/-- Definitional unfolding for `samEstimator`. -/
theorem samEstimator_def {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (phiPlus : ℝ) (ϑ : Θ) (N : ℕ)
    (samples : Fin N → SAMPoissonSpace × WFPathSpace t) :
    samEstimator h ht phiPlus ϑ N samples =
      (1 / (N : ℝ)) * ∑ j : Fin N, samSingleEstimator h ht phiPlus ϑ (samples j).1 (samples j).2 :=
  rfl

/-- Nonnegativity $0 \le a(\Upsilon_+, \omega, x, y; \vartheta)$. -/
theorem samEstimator_nonneg {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) {phiPlus : ℝ} (hphi : 0 < phiPlus) {ϑ : Θ}
    (hle : h.phiUpper ϑ - h.phiLower ϑ ≤ phiPlus) (N : ℕ)
    (samples : Fin N → SAMPoissonSpace × WFPathSpace t) :
    0 ≤ samEstimator h ht phiPlus ϑ N samples := by
  rw [samEstimator_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ ↦ samSingleEstimator_nonneg h ht hphi hle _ _)

/-- Upper bound $a(\Upsilon_+, \omega, x, y; \vartheta) \le 1$. -/
theorem samEstimator_le_one {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) {phiPlus : ℝ} (hphi : 0 < phiPlus) {ϑ : Θ}
    (hle : h.phiUpper ϑ - h.phiLower ϑ ≤ phiPlus) (N : ℕ)
    (samples : Fin N → SAMPoissonSpace × WFPathSpace t) :
    samEstimator h ht phiPlus ϑ N samples ≤ 1 := by
  rw [samEstimator_def]
  rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN
  · simp
  · have hsum : ∑ j : Fin N, samSingleEstimator h ht phiPlus ϑ (samples j).1 (samples j).2 ≤
        (N : ℝ) := by
      calc
        ∑ j : Fin N, samSingleEstimator h ht phiPlus ϑ (samples j).1 (samples j).2
          ≤ ∑ _ : Fin N, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ samSingleEstimator_le_one h ht hphi hle _ _
        _ = (N : ℝ) := by simp
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    calc
      (1 / (N : ℝ)) * ∑ j : Fin N, samSingleEstimator h ht phiPlus ϑ (samples j).1 (samples j).2
        ≤ (1 / (N : ℝ)) * (N : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := one_div_mul_cancel hNpos.ne'

/-- Continuity of $\vartheta \mapsto a(\Upsilon_+, \omega, x, y; \vartheta)$ on $\Theta$. -/
theorem continuous_samEstimator {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (phiPlus : ℝ) (N : ℕ)
    (samples : Fin N → SAMPoissonSpace × WFPathSpace t) :
    Continuous (fun ϑ : Θ ↦ samEstimator h ht phiPlus ϑ N samples) := by
  simp only [samEstimator_def]
  have hsum : ∀ s : Finset (Fin N),
      Continuous (fun ϑ : Θ ↦
        ∑ j ∈ s, samSingleEstimator h ht phiPlus ϑ (samples j).1 (samples j).2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (continuous_samSingleEstimator h ht phiPlus _ _).add ih
  exact continuous_const.mul (hsum Finset.univ)

private lemma continuous_samExcessRatio_path {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) {t : ℝ} (ht : 0 ≤ t) (phiPlus : ℝ) (ϑ : Θ) :
    Continuous (fun p : ℝ × WFPathSpace t ↦
      (h.potential (clampUnit (p.2 (clampHorizon ht p.1))) ϑ - h.phiLower ϑ) / phiPlus) := by
  have hev : Continuous (fun p : ℝ × WFPathSpace t ↦
      clampUnit (p.2 (clampHorizon ht p.1))) :=
    continuous_clampUnit.comp (continuous_eval.comp (continuous_snd.prodMk
      ((continuous_clampHorizon ht).comp continuous_fst)))
  have hpot : Continuous (fun p : ℝ × WFPathSpace t ↦
      h.potential (clampUnit (p.2 (clampHorizon ht p.1))) ϑ) :=
    (h.continuousOn_potential_fst ϑ).comp_continuous hev fun _ ↦ clampUnit_mem_Icc _
  exact (hpot.sub continuous_const).div_const phiPlus

private lemma measurable_samExcessRatio_path {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) {t : ℝ} (ht : 0 ≤ t) (phiPlus : ℝ) (ϑ : Θ) :
    Measurable (fun p : ℝ × WFPathSpace t ↦
      (h.potential (clampUnit (p.2 (clampHorizon ht p.1))) ϑ - h.phiLower ϑ) / phiPlus) := by
  have : SecondCountableTopologyEither ℝ (WFPathSpace t) := ⟨Or.inl inferInstance⟩
  exact (continuous_samExcessRatio_path h ht phiPlus ϑ).measurable

private lemma measurable_coord_samExcessRatio {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) {t : ℝ} (ht : 0 ≤ t) (phiPlus : ℝ) (ϑ : Θ)
    {γ : Type*} [MeasurableSpace γ] {k : ℕ} (i : Fin k) :
    Measurable (fun q : ((Fin k → ℝ) × γ) × WFPathSpace t ↦
      (h.potential (clampUnit (q.2 (clampHorizon ht (q.1.1 i)))) ϑ - h.phiLower ϑ) / phiPlus) :=
  Measurable.comp
    (g := fun p : ℝ × WFPathSpace t ↦
      (h.potential (clampUnit (p.2 (clampHorizon ht p.1))) ϑ - h.phiLower ϑ) / phiPlus)
    (f := fun q : ((Fin k → ℝ) × γ) × WFPathSpace t ↦ (q.1.1 i, q.2))
    (measurable_samExcessRatio_path h ht phiPlus ϑ)
    (((measurable_pi_apply i).comp measurable_fst.fst).prodMk measurable_snd)

private lemma measurable_samThinningIndicator_prod {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) {t : ℝ} (ht : 0 ≤ t) (phiPlus : ℝ) (ϑ : Θ) :
    Measurable (fun p : SAMPoissonSpace × WFPathSpace t ↦
      samThinningIndicator h ht phiPlus ϑ p.1 p.2) := by
  refine measurable_sigma_prod
    (α := fun k ↦ (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → ℝ)) (β := WFPathSpace t)
    (fun p ↦ samThinningIndicator h ht phiPlus ϑ p.1 p.2) fun k ↦ ?_
  simp only [samThinningIndicator_mk]
  refine measurable_finset_prod Finset.univ fun i _ ↦ ?_
  have hu : Measurable (fun q : ((Fin k → ℝ) × (Fin k → ℝ) × (Fin k → ℝ)) × WFPathSpace t ↦
      q.1.2.2 i) :=
    (measurable_pi_apply i).comp measurable_fst.snd.snd
  have hψ : Measurable (fun q : ((Fin k → ℝ) × (Fin k → ℝ) × (Fin k → ℝ)) × WFPathSpace t ↦
      q.1.2.1 i) :=
    (measurable_pi_apply i).comp measurable_fst.snd.fst
  have hlhs : Measurable (fun q : ((Fin k → ℝ) × (Fin k → ℝ) × (Fin k → ℝ)) × WFPathSpace t ↦
      if q.1.2.2 i < (h.phiUpper ϑ - h.phiLower ϑ) / phiPlus
      then h.normalizedExcess (clampUnit (q.2 (clampHorizon ht (q.1.1 i)))) ϑ else 0) :=
    (measurable_coord_normalizedExcess h ht ϑ i).ite
      (measurableSet_lt hu measurable_const) measurable_const
  exact measurable_const.ite (measurableSet_le hlhs hψ) measurable_const

private lemma measurable_samSingleEstimator_prod {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) {t : ℝ} (ht : 0 ≤ t) (phiPlus : ℝ) (ϑ : Θ) :
    Measurable (fun p : SAMPoissonSpace × WFPathSpace t ↦
      samSingleEstimator h ht phiPlus ϑ p.1 p.2) := by
  refine measurable_sigma_prod
    (α := fun k ↦ (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → ℝ)) (β := WFPathSpace t)
    (fun p ↦ samSingleEstimator h ht phiPlus ϑ p.1 p.2) fun k ↦ ?_
  simp only [samSingleEstimator_mk]
  exact measurable_finset_prod Finset.univ fun i _ ↦
    measurable_const.sub (measurable_coord_samExcessRatio h ht phiPlus ϑ i)

private lemma integral_fiber_samThinningIndicator {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) {t : ℝ} (ht : 0 < t) {phiPlus : ℝ} (hphi : 0 < phiPlus)
    {ϑ : Θ} (hle : h.phiUpper ϑ - h.phiLower ϑ ≤ phiPlus) (ω : WFPathSpace t) (k : ℕ) :
    ∫ z : (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → ℝ),
      samThinningIndicator h ht.le phiPlus ϑ ⟨k, z⟩ ω ∂samPoissonFiber t k =
    ∫ z : (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → ℝ),
      samSingleEstimator h ht.le phiPlus ϑ ⟨k, z⟩ ω ∂samPoissonFiber t k := by
  have := isProbabilityMeasure_uniformHorizonMeasure ht
  have := isProbabilityMeasure_samPoissonFiber ht k
  have hint1 : Integrable (fun z : (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → ℝ) ↦
      samThinningIndicator h ht.le phiPlus ϑ ⟨k, z⟩ ω) (samPoissonFiber t k) :=
    integrable_of_measurable_unit_bounds _
      ((measurable_samThinningIndicator_prod h ht.le phiPlus ϑ).comp
        ((measurableEmbedding_sigmaMk k).measurable.prodMk measurable_const))
      (fun z ↦ samThinningIndicator_nonneg h ht.le phiPlus ϑ ⟨k, z⟩ ω)
      (fun z ↦ samThinningIndicator_le_one h ht.le phiPlus ϑ ⟨k, z⟩ ω)
  have hint2 : Integrable (fun z : (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → ℝ) ↦
      samSingleEstimator h ht.le phiPlus ϑ ⟨k, z⟩ ω) (samPoissonFiber t k) :=
    integrable_of_measurable_unit_bounds _
      ((measurable_samSingleEstimator_prod h ht.le phiPlus ϑ).comp
        ((measurableEmbedding_sigmaMk k).measurable.prodMk measurable_const))
      (fun z ↦ samSingleEstimator_nonneg h ht.le hphi hle ⟨k, z⟩ ω)
      (fun z ↦ samSingleEstimator_le_one h ht.le hphi hle ⟨k, z⟩ ω)
  rw [samPoissonFiber, integral_prod _ hint1, integral_prod _ hint2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ts ↦ ?_)
  dsimp only
  have hr_mem : (h.phiUpper ϑ - h.phiLower ϑ) / phiPlus ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (h.phiOsc_nonneg ϑ) hphi.le, (div_le_one hphi).mpr hle⟩
  have hint_inner : Integrable (fun w : (Fin k → ℝ) × (Fin k → ℝ) ↦
      samThinningIndicator h ht.le phiPlus ϑ ⟨k, (ts, w)⟩ ω)
      ((Measure.pi fun _ : Fin k ↦ uniformUnitMeasure).prod
        (Measure.pi fun _ : Fin k ↦ uniformUnitMeasure)) := by
    refine integrable_of_measurable_unit_bounds _ ?_
      (fun w ↦ samThinningIndicator_nonneg h ht.le phiPlus ϑ ⟨k, (ts, w)⟩ ω)
      (fun w ↦ samThinningIndicator_le_one h ht.le phiPlus ϑ ⟨k, (ts, w)⟩ ω)
    have hmap : Measurable (fun w : (Fin k → ℝ) × (Fin k → ℝ) ↦
        ((⟨k, (ts, w)⟩ : SAMPoissonSpace), ω)) :=
      ((measurableEmbedding_sigmaMk k).measurable.comp
        (measurable_const.prodMk measurable_id)).prodMk measurable_const
    exact (measurable_samThinningIndicator_prod h ht.le phiPlus ϑ).comp hmap
  rw [integral_prod_symm _ hint_inner]
  simp only [samThinningIndicator_mk, samSingleEstimator_mk]
  conv_rhs => simp only [integral_const, probReal_univ, one_smul]
  have hstep1 : ∀ Us : Fin k → ℝ,
      (∫ ψs : Fin k → ℝ,
        ∏ i : Fin k,
          if (if Us i < (h.phiUpper ϑ - h.phiLower ϑ) / phiPlus
            then h.normalizedExcess (clampUnit (ω (clampHorizon ht.le (ts i)))) ϑ
            else 0) ≤ ψs i
          then (1 : ℝ) else 0
        ∂(Measure.pi fun _ : Fin k ↦ uniformUnitMeasure)) =
      ∏ i : Fin k,
        (1 - (if Us i < (h.phiUpper ϑ - h.phiLower ϑ) / phiPlus
          then h.normalizedExcess (clampUnit (ω (clampHorizon ht.le (ts i)))) ϑ
          else 0)) := by
    intro Us
    rw [integral_fintype_prod_eq_prod (fun (i : Fin k) (ψ : ℝ) ↦
      if (if Us i < (h.phiUpper ϑ - h.phiLower ϑ) / phiPlus
        then h.normalizedExcess (clampUnit (ω (clampHorizon ht.le (ts i)))) ϑ
        else 0) ≤ ψ then (1 : ℝ) else 0)]
    refine Finset.prod_congr rfl fun i _ ↦ integral_uniformUnit_indicator_ge ?_
    split_ifs
    · exact ⟨h.normalizedExcess_nonneg ϑ (clampUnit_mem_Icc _),
        h.normalizedExcess_le_one ϑ (clampUnit_mem_Icc _)⟩
    · exact left_mem_Icc.mpr zero_le_one
  simp_rw [hstep1]
  rw [integral_fintype_prod_eq_prod (fun (i : Fin k) (u : ℝ) ↦
    1 - (if u < (h.phiUpper ϑ - h.phiLower ϑ) / phiPlus
      then h.normalizedExcess (clampUnit (ω (clampHorizon ht.le (ts i)))) ϑ
      else 0))]
  refine Finset.prod_congr (rfl : (Finset.univ : Finset (Fin k)) = Finset.univ) fun i _ ↦ ?_
  set g := h.normalizedExcess (clampUnit (ω (clampHorizon ht.le (ts i)))) ϑ
  set r := (h.phiUpper ϑ - h.phiLower ϑ) / phiPlus
  have hrewrite : (fun u : ℝ ↦ 1 - (if u < r then g else 0)) =
      fun u : ℝ ↦ 1 - g * (if u < r then (1 : ℝ) else 0) := by ext u; split_ifs <;> ring
  have hint_u : Integrable (fun u : ℝ ↦ g * (if u < r then (1 : ℝ) else 0)) uniformUnitMeasure := by
    refine integrable_of_measurable_unit_bounds _ ?_
      (fun u ↦ mul_nonneg (h.normalizedExcess_nonneg ϑ (clampUnit_mem_Icc _))
        (by split_ifs <;> norm_num))
      (fun u ↦ ?_)
    · exact measurable_const.mul
        (measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const)
    · split_ifs
      · simpa using h.normalizedExcess_le_one ϑ (clampUnit_mem_Icc _)
      · simp
  rw [hrewrite, integral_sub (integrable_const 1) hint_u, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_uniformUnit_indicator_lt hr_mem]
  congr 1
  simp only [g, r, WFAssumptions.normalizedExcess_def]
  rcases eq_or_lt_of_le (h.phiOsc_nonneg ϑ) with h0 | hpos
  · have hpot : h.potential (clampUnit (ω (clampHorizon ht.le (ts i)))) ϑ = h.phiLower ϑ :=
      le_antisymm
        ((h.potential_le_phiUpper ϑ _ (clampUnit_mem_Icc _)).trans (sub_eq_zero.mp h0.symm).le)
        (h.phiLower_le_potential ϑ _ (clampUnit_mem_Icc _))
    simp [← h0, hpot]
  · exact div_mul_div_cancel₀ hpos.ne'

private lemma tsum_poissonWeight_samSingleEstimator {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) {t : ℝ} (ht : 0 < t) {phiPlus : ℝ} (hphi : 0 < phiPlus)
    {ϑ : Θ} (hle : h.phiUpper ϑ - h.phiLower ϑ ≤ phiPlus) (ω : WFPathSpace t) :
    ∑' k : ℕ, poissonWeight phiPlus t k *
      ∫ z, samSingleEstimator h ht.le phiPlus ϑ ⟨k, z⟩ ω ∂samPoissonFiber t k =
    Real.exp (-pathExcessIntegral h ht.le ϑ ω) := by
  simp only [samSingleEstimator_def, samPoissonFiber]
  refine integral_prod_pi_one_sub_eq_exp_neg_pathExcessIntegral h ht ϑ ω
    ((continuous_samExcessRatio_path h ht.le phiPlus ϑ).comp
      (continuous_id.prodMk continuous_const))
    (fun s ↦ div_nonneg (sub_nonneg.mpr (h.phiLower_le_potential ϑ _ (clampUnit_mem_Icc _)))
      hphi.le)
    (fun s ↦ (div_le_one hphi).mpr
      ((sub_le_sub_right (h.potential_le_phiUpper ϑ _ (clampUnit_mem_Icc _)) _).trans hle))
    ?_ (fun k ↦ (Measure.pi fun _ : Fin k ↦ uniformUnitMeasure).prod
      (Measure.pi fun _ : Fin k ↦ uniformUnitMeasure))
  rw [← intervalIntegral.integral_const_mul, pathExcessIntegral_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [pathExcessIntegrand_def]
  exact mul_div_cancel₀ _ hphi.ne'

/-- Pathwise conditional expectation of `samSingleEstimator` under `samPoissonMeasure phiPlus t`
equals $\exp(-\int_0^t (\phi(\omega_s; \vartheta) - \phi^-(\vartheta))\,\mathrm{d}s)$. -/
theorem integral_samSingleEstimator_eq_exp_neg_pathExcessIntegral {Θ : Type*}
    [TopologicalSpace Θ] (h : WFAssumptions Θ) {t : ℝ} (ht : 0 < t) {phiPlus : ℝ}
    (hphi : 0 < phiPlus) {ϑ : Θ} (hle : h.phiUpper ϑ - h.phiLower ϑ ≤ phiPlus)
    (ω : WFPathSpace t) :
    ∫ Φ : SAMPoissonSpace, samSingleEstimator h ht.le phiPlus ϑ Φ ω
      ∂samPoissonMeasure phiPlus t =
    Real.exp (-pathExcessIntegral h ht.le ϑ ω) := by
  have := isProbabilityMeasure_samPoissonMeasure hphi.le ht
  have hm : Measurable (fun Φ : SAMPoissonSpace ↦
      samSingleEstimator h ht.le phiPlus ϑ Φ ω) :=
    (measurable_samSingleEstimator_prod h ht.le phiPlus ϑ).comp
      (measurable_id.prodMk measurable_const)
  have hint : Integrable (fun Φ : SAMPoissonSpace ↦
      samSingleEstimator h ht.le phiPlus ϑ Φ ω) (samPoissonMeasure phiPlus t) :=
    integrable_of_measurable_unit_bounds _ hm
      (fun Φ ↦ samSingleEstimator_nonneg h ht.le hphi hle Φ ω)
      (fun Φ ↦ samSingleEstimator_le_one h ht.le hphi hle Φ ω)
  rw [integral_samPoissonMeasure hphi.le ht hm.stronglyMeasurable hint]
  exact tsum_poissonWeight_samSingleEstimator h ht hphi hle ω

/-- Pathwise conditional expectation of `samThinningIndicator` under `samPoissonMeasure phiPlus t`
equals $\exp(-\int_0^t (\phi(\omega_s; \vartheta) - \phi^-(\vartheta))\,\mathrm{d}s)$. -/
theorem integral_samThinningIndicator_eq_exp_neg_pathExcessIntegral {Θ : Type*}
    [TopologicalSpace Θ] (h : WFAssumptions Θ) {t : ℝ} (ht : 0 < t) {phiPlus : ℝ}
    (hphi : 0 < phiPlus) {ϑ : Θ} (hle : h.phiUpper ϑ - h.phiLower ϑ ≤ phiPlus)
    (ω : WFPathSpace t) :
    ∫ Φ : SAMPoissonSpace, samThinningIndicator h ht.le phiPlus ϑ Φ ω
      ∂samPoissonMeasure phiPlus t =
    Real.exp (-pathExcessIntegral h ht.le ϑ ω) := by
  have := isProbabilityMeasure_samPoissonMeasure hphi.le ht
  have hm : Measurable (fun Φ : SAMPoissonSpace ↦
      samThinningIndicator h ht.le phiPlus ϑ Φ ω) :=
    (measurable_samThinningIndicator_prod h ht.le phiPlus ϑ).comp
      (measurable_id.prodMk measurable_const)
  have hint : Integrable (fun Φ : SAMPoissonSpace ↦
      samThinningIndicator h ht.le phiPlus ϑ Φ ω) (samPoissonMeasure phiPlus t) :=
    integrable_of_measurable_unit_bounds _ hm
      (fun Φ ↦ samThinningIndicator_nonneg h ht.le phiPlus ϑ Φ ω)
      (fun Φ ↦ samThinningIndicator_le_one h ht.le phiPlus ϑ Φ ω)
  rw [integral_samPoissonMeasure hphi.le ht hm.stronglyMeasurable hint]
  simp_rw [integral_fiber_samThinningIndicator h ht hphi hle ω]
  exact tsum_poissonWeight_samSingleEstimator h ht hphi hle ω

/-- Unbiasedness of the SAM thinned indicator for $a(x, y; \vartheta)$. -/
theorem integral_samThinningIndicator_eq_bridgeAcceptance {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) {t : ℝ} (ht : 0 < t) {phiPlus : ℝ} (hphi : 0 < phiPlus)
    (μNeutralBridge : Measure (WFPathSpace t)) [IsProbabilityMeasure μNeutralBridge]
    {ϑ : Θ} (hle : h.phiUpper ϑ - h.phiLower ϑ ≤ phiPlus) :
    ∫ p : SAMPoissonSpace × WFPathSpace t,
      samThinningIndicator h ht.le phiPlus ϑ p.1 p.2
      ∂(samPoissonMeasure phiPlus t).prod μNeutralBridge =
    bridgeAcceptance h ht.le μNeutralBridge ϑ := by
  have := isProbabilityMeasure_samPoissonMeasure hphi.le ht
  exact integral_prod_eq_bridgeAcceptance h ht.le _ μNeutralBridge ϑ
    (measurable_samThinningIndicator_prod h ht.le phiPlus ϑ)
    (samThinningIndicator_nonneg h ht.le phiPlus ϑ)
    (samThinningIndicator_le_one h ht.le phiPlus ϑ)
    (integral_samThinningIndicator_eq_exp_neg_pathExcessIntegral h ht hphi hle)

/-- Unbiasedness of the single-sample SAM estimator for $a(x, y; \vartheta)$. -/
theorem integral_samSingleEstimator_eq_bridgeAcceptance {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) {t : ℝ} (ht : 0 < t) {phiPlus : ℝ} (hphi : 0 < phiPlus)
    (μNeutralBridge : Measure (WFPathSpace t)) [IsProbabilityMeasure μNeutralBridge]
    {ϑ : Θ} (hle : h.phiUpper ϑ - h.phiLower ϑ ≤ phiPlus) :
    ∫ p : SAMPoissonSpace × WFPathSpace t,
      samSingleEstimator h ht.le phiPlus ϑ p.1 p.2
      ∂(samPoissonMeasure phiPlus t).prod μNeutralBridge =
    bridgeAcceptance h ht.le μNeutralBridge ϑ := by
  have := isProbabilityMeasure_samPoissonMeasure hphi.le ht
  exact integral_prod_eq_bridgeAcceptance h ht.le _ μNeutralBridge ϑ
    (measurable_samSingleEstimator_prod h ht.le phiPlus ϑ)
    (samSingleEstimator_nonneg h ht.le hphi hle)
    (samSingleEstimator_le_one h ht.le hphi hle)
    (integral_samSingleEstimator_eq_exp_neg_pathExcessIntegral h ht hphi hle)

/-- Unbiasedness of the $N$-sample SAM estimator for
$a(x, y; \vartheta)$ whenever $0 < N$, $0 < \phi^+$, and
$\phi^+(\vartheta) - \phi^-(\vartheta) \le \phi^+$. -/
theorem integral_samEstimator_eq_bridgeAcceptance {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) {t : ℝ} (ht : 0 < t) {phiPlus : ℝ} (hphi : 0 < phiPlus)
    (μNeutralBridge : Measure (WFPathSpace t)) [IsProbabilityMeasure μNeutralBridge]
    {ϑ : Θ} (hle : h.phiUpper ϑ - h.phiLower ϑ ≤ phiPlus) {N : ℕ} (hN : 0 < N) :
    ∫ samples : Fin N → SAMPoissonSpace × WFPathSpace t,
      samEstimator h ht.le phiPlus ϑ N samples
      ∂(Measure.pi fun _ : Fin N ↦ (samPoissonMeasure phiPlus t).prod μNeutralBridge) =
    bridgeAcceptance h ht.le μNeutralBridge ϑ := by
  have := isProbabilityMeasure_samPoissonMeasure hphi.le ht
  let μSample := (samPoissonMeasure phiPlus t).prod μNeutralBridge
  have hint_j : ∀ j : Fin N, Integrable (fun samples : Fin N → SAMPoissonSpace × WFPathSpace t ↦
      samSingleEstimator h ht.le phiPlus ϑ (samples j).1 (samples j).2)
      (Measure.pi fun _ : Fin N ↦ μSample) := by
    intro j
    exact integrable_of_measurable_unit_bounds _
      ((measurable_samSingleEstimator_prod h ht.le phiPlus ϑ).comp (measurable_pi_apply j))
      (fun samples ↦ samSingleEstimator_nonneg h ht.le hphi hle _ _)
      (fun samples ↦ samSingleEstimator_le_one h ht.le hphi hle _ _)
  have hint_sum : ∀ s : Finset (Fin N),
      Integrable (fun samples : Fin N → SAMPoissonSpace × WFPathSpace t ↦
        ∑ j ∈ s, samSingleEstimator h ht.le phiPlus ϑ (samples j).1 (samples j).2)
        (Measure.pi fun _ : Fin N ↦ μSample) ∧
      (∫ samples : Fin N → SAMPoissonSpace × WFPathSpace t,
        ∑ j ∈ s, samSingleEstimator h ht.le phiPlus ϑ (samples j).1 (samples j).2
        ∂(Measure.pi fun _ : Fin N ↦ μSample)) =
      ∑ j ∈ s, ∫ samples : Fin N → SAMPoissonSpace × WFPathSpace t,
        samSingleEstimator h ht.le phiPlus ϑ (samples j).1 (samples j).2
        ∂(Measure.pi fun _ : Fin N ↦ μSample) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ⟨(hint_j a).add ih.1, by rw [integral_add (hint_j a) ih.1, ih.2]⟩
  simp only [samEstimator_def]
  rw [integral_const_mul, (hint_sum Finset.univ).2]
  have heval : ∀ j : Fin N,
      (∫ samples : Fin N → SAMPoissonSpace × WFPathSpace t,
        samSingleEstimator h ht.le phiPlus ϑ (samples j).1 (samples j).2
        ∂(Measure.pi fun _ : Fin N ↦ μSample)) =
      bridgeAcceptance h ht.le μNeutralBridge ϑ := by
    intro j
    have hmp : Measure.map
        (fun samples : Fin N → SAMPoissonSpace × WFPathSpace t ↦ samples j)
        (Measure.pi fun _ : Fin N ↦ μSample) = μSample :=
      (measurePreserving_eval (fun _ : Fin N ↦ μSample) j).map_eq
    have hint_map := integral_map_of_stronglyMeasurable
      (μ := Measure.pi fun _ : Fin N ↦ μSample)
      (f := fun p : SAMPoissonSpace × WFPathSpace t ↦
        samSingleEstimator h ht.le phiPlus ϑ p.1 p.2)
      (measurable_pi_apply j)
      (measurable_samSingleEstimator_prod h ht.le phiPlus ϑ).stronglyMeasurable
    rw [← hint_map, hmp]
    exact integral_samSingleEstimator_eq_bridgeAcceptance h ht hphi μNeutralBridge hle
  simp_rw [heval]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  field_simp [hNpos.ne']

end Papers.arxiv_2303_05390
