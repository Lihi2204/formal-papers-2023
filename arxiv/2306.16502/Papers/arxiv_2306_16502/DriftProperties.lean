module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil-Vasileios Vlatakis-Gkaragkounis,
   Angeliki Giannou, Yudong Chen, Qiaomin Xie, "Stochastic Methods in Variational Inequalities:
   Ergodicity, Bias and Refinements", arXiv:2306.16502 (v1), https://arxiv.org/abs/2306.16502v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16502.Minorization
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Geometric Drift, Ergodic Classification, and Fat-Cantor Clarifying Counterexample

Center-shifted Lyapunov energy quasi-descent over arbitrary `x₁ ∈ viSolutions V`, `(V4)`
geometric drift for `lyapunovEnergy` and `Real.sqrt ∘ lyapunovEnergy` (`cor:geomdrift` /
`cor:geomdrift-app`), `volume`-irreducibility, strong aperiodicity, unique invariant probability
measure, weighted TV geometric ergodicity, and Harris/positive recurrence for SGDA and SEG
(`lem:properties` / `lem:properties-app`), plus a fat-Cantor clarifying counterexample, under
standard Lean axioms.

## Main declarations

- **Quasi-descent & drift**: `sgdaKernel_energy_quasi_descent_of_mem_viSolutions`,
  `segKernel_energy_quasi_descent_of_mem_viSolutions`, `satisfiesGeometricDrift_of_quasi_descent`,
  `sqrt_quasi_descent_of_quasi_descent`, `satisfiesGeometricDrift_sqrt_of_quasi_descent`,
  `sgdaKernel_satisfiesGeometricDrift_energy`, `sgdaKernel_satisfiesGeometricDrift_sqrt_energy`,
  `segKernel_satisfiesGeometricDrift_energy`, `segKernel_satisfiesGeometricDrift_sqrt_energy`,
  `cor_geomdrift_sgda`, `cor_geomdrift_seg`, `cor_geomdrift`.
- **Ergodic classification**: `sgdaKernel_isPhiIrreducible_volume`,
  `segKernel_isPhiIrreducible_volume`, `sgdaKernel_isStronglyAperiodic`,
  `segKernel_isStronglyAperiodic`, `sgdaKernel_geometric_ergodic`, `segKernel_geometric_ergodic`,
  `lem_properties_sgda`, `lem_properties_seg`, `lem_properties`.
- **Clarifying counterexample**: `erratum_positive_volume_empty_interior`.

## Source correspondence & notes

Anchored to `arXiv:2306.16502v1` (`Body/Results.tex`: `\label{cor:geomdrift}`;
`Appendix/App-minor.tex`:
`\label{cor:geomdrift-app}`):
1. `Appendix/App-minor.tex:129` states `φ`-irreducibility for arbitrary nonzero σ-finite `φ`,
   which fails for `φ = Measure.dirac 0` (a statement discrepancy); irreducibility holds for
   `volume` and invariant `π`.
2. `Appendix/App-minor.tex:133` states every Borel `A` with `φ(A) > 0` contains an open ball;
   `erratum_positive_volume_empty_interior` is a clarifying counterexample to this statement
   discrepancy, and the proof here uses `A ∩ closedBall xStar (n + 1)` directly.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16502

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology

/-! ### 1. Center-Shifted Energy Quasi-Descent and `(V4)` Geometric Drift (`cor:geomdrift`) -/

section GeometricDrift

variable {d : ℕ}

private lemma norm_add_sq_le_eps {E : Type*} [NormedAddCommGroup E] (a b : E) {ε : ℝ}
    (hε : 0 < ε) : ‖a + b‖ ^ 2 ≤ (1 + ε) * ‖a‖ ^ 2 + (1 + ε⁻¹) * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have hmul : 0 ≤ ε * ((1 + ε) * ‖a‖ ^ 2 + (1 + ε⁻¹) * ‖b‖ ^ 2 - (‖a‖ + ‖b‖) ^ 2) := by
    rw [show ε * ((1 + ε) * ‖a‖ ^ 2 + (1 + ε⁻¹) * ‖b‖ ^ 2 - (‖a‖ + ‖b‖) ^ 2) =
      (ε * ‖a‖ - ‖b‖) ^ 2 by field_simp [hε.ne']; ring]
    exact sq_nonneg _
  linarith [(mul_nonneg_iff_of_pos_left hε).mp hmul]

private lemma lyapunovEnergy_le_shift_eps (x₀ x₁ y : EuclideanSpace ℝ (Fin d)) {ε : ℝ}
    (hε : 0 < ε) :
    lyapunovEnergy x₁ y ≤ (1 + ε) * lyapunovEnergy x₀ y + (1 + ε⁻¹) * ‖x₁ - x₀‖ ^ 2 := by
  rw [lyapunovEnergy_apply, lyapunovEnergy_apply,
    show y - x₁ = (y - x₀) + (x₀ - x₁) by abel, norm_sub_rev x₁ x₀]
  nlinarith [norm_add_sq_le_eps (y - x₀) (x₀ - x₁) hε]

private lemma energy_quasi_descent_change_center
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel κ]
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xStar x₁ : EuclideanSpace ℝ (Fin d)}
    {mu lam c₁ c₂ : ℝ} (hwqsm : IsWQSM V xStar mu lam) (hx₁ : x₁ ∈ viSolutions V)
    (hc₁ : c₁ ∈ Set.Ioo (0 : ℝ) 1) (hc₂ : 0 < c₂)
    (hdrift : ∀ x, Integrable (lyapunovEnergy xStar) (κ x) ∧
      ∫ y, lyapunovEnergy xStar y ∂(κ x) ≤ c₁ * lyapunovEnergy xStar x + c₂) :
    ∃ c₁' ∈ Set.Ioo (0 : ℝ) 1, ∃ c₂' > 0, ∀ x, Integrable (lyapunovEnergy x₁) (κ x) ∧
      ∫ y, lyapunovEnergy x₁ y ∂(κ x) ≤ c₁' * lyapunovEnergy x₁ x + c₂' := by
  have hc1_pos : 0 < c₁ := hc₁.1
  have hs_gt : 1 < Real.sqrt c₁⁻¹ := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ((one_lt_inv₀ hc1_pos).mpr hc₁.2)
  let ε : ℝ := (Real.sqrt c₁⁻¹ - 1) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hs_gt)
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hsq_lt : (1 + ε) ^ 2 < c₁⁻¹ := (pow_lt_pow_left₀ (by dsimp [ε]; linarith) h1ε_pos.le
    (by norm_num)).trans_eq (Real.sq_sqrt (inv_pos.mpr hc1_pos).le)
  have hc₁' : (1 + ε) ^ 2 * c₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨mul_pos (pow_pos h1ε_pos 2) hc1_pos,
    (mul_lt_mul_of_pos_right hsq_lt hc1_pos).trans_eq (inv_mul_cancel₀ hc1_pos.ne')⟩
  have hdist : ‖x₁ - xStar‖ ^ 2 ≤ lam / mu := hwqsm.norm_sub_sq_le_of_mem_viSolutions hx₁
  have hlam_div : 0 ≤ lam / mu := div_nonneg hwqsm.lam_nonneg hwqsm.mu_pos.le
  let c₂' : ℝ := (1 + ε) * c₂ + ((1 + ε) * c₁ + 1) * (1 + ε⁻¹) * (lam / mu)
  have hc₂' : 0 < c₂' := add_pos_of_pos_of_nonneg (mul_pos h1ε_pos hc₂) (by positivity)
  refine ⟨(1 + ε) ^ 2 * c₁, hc₁', c₂', hc₂', fun x ↦ ?_⟩
  have hdom : Integrable (fun y ↦ (1 + ε) * lyapunovEnergy xStar y +
      (1 + ε⁻¹) * ‖x₁ - xStar‖ ^ 2) (κ x) :=
    ((hdrift x).1.const_mul (1 + ε)).add (integrable_const _)
  have hint : Integrable (lyapunovEnergy x₁) (κ x) :=
    hdom.mono' (measurable_lyapunovEnergy x₁).aestronglyMeasurable (Filter.Eventually.of_forall
      fun y ↦ by rw [Real.norm_of_nonneg (lyapunovEnergy_pos x₁ y).le]
                 exact lyapunovEnergy_le_shift_eps xStar x₁ y hε)
  refine ⟨hint, ?_⟩
  have hint_le := integral_mono hint hdom fun y ↦ lyapunovEnergy_le_shift_eps xStar x₁ y hε
  rw [integral_add ((hdrift x).1.const_mul (1 + ε)) (integrable_const _),
    integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul] at hint_le
  have hx_shift : lyapunovEnergy xStar x ≤
      (1 + ε) * lyapunovEnergy x₁ x + (1 + ε⁻¹) * ‖x₁ - xStar‖ ^ 2 := by
    simpa only [norm_sub_rev xStar x₁] using lyapunovEnergy_le_shift_eps x₁ xStar x hε
  have hle_x := mul_le_mul_of_nonneg_left ((hdrift x).2.trans (add_le_add
    (mul_le_mul_of_nonneg_left hx_shift hc1_pos.le) le_rfl)) h1ε_pos.le
  have hbound_dist := mul_le_mul_of_nonneg_left hdist
    (show 0 ≤ ((1 + ε) * c₁ + 1) * (1 + ε⁻¹) by positivity)
  dsimp only [c₂']; linarith

/-- One-step Lyapunov energy quasi-descent for `sgdaKernel` centered at any solution
`x₁ ∈ viSolutions V` (`cor:energy`). -/
theorem sgdaKernel_energy_quasi_descent_of_mem_viSolutions
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xStar x₁ : EuclideanSpace ℝ (Fin d)}
    {mu lam L sigma gamma : ℝ} {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hgamma_pos : 0 < gamma)
    (hgamma_lt : gamma < mu / L ^ 2) (hx₁ : x₁ ∈ viSolutions V) :
    ∃ c₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ c₂ > 0, ∀ x, Integrable (lyapunovEnergy x₁)
      (sgdaKernel V gamma νU x) ∧ ∫ y, lyapunovEnergy x₁ y ∂(sgdaKernel V gamma νU x) ≤
        c₁ * lyapunovEnergy x₁ x + c₂ :=
  have : IsMarkovKernel νU := (isZeroMeanBoundedVarNoise_iff.mp hνU).1
  let ⟨_, hc₁, _, hc₂, hdrift⟩ :=
    sgdaKernel_energy_quasi_descent hV hwqsm hlg hνU hgamma_pos hgamma_lt
  energy_quasi_descent_change_center hwqsm hx₁ hc₁ hc₂ hdrift

/-- One-step Lyapunov energy quasi-descent for `segKernel` centered at any solution
`x₁ ∈ viSolutions V` (`cor:energy`). -/
theorem segKernel_energy_quasi_descent_of_mem_viSolutions
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xStar x₁ : EuclideanSpace ℝ (Fin d)}
    {mu lam ell alpha sigma gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hgamma_pos : 0 < gamma) (hgamma_lt : gamma < 1 / (2 * mu + Real.sqrt 3 * ell))
    (hx₁ : x₁ ∈ viSolutions V) :
    ∃ c₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ c₂ > 0, ∀ x, Integrable (lyapunovEnergy x₁)
      (segKernel V alpha gamma νU x) ∧ ∫ y, lyapunovEnergy x₁ y ∂(segKernel V alpha gamma νU x) ≤
        c₁ * lyapunovEnergy x₁ x + c₂ :=
  have : IsMarkovKernel νU := (isZeroMeanBoundedVarNoise_iff.mp hνU).1
  let ⟨_, hc₁, _, hc₂, hdrift⟩ :=
    segKernel_energy_quasi_descent hwqsm hlip hνU halpha0 halpha1 hgamma_pos hgamma_lt
  energy_quasi_descent_change_center hwqsm hx₁ hc₁ hc₂ hdrift

/-- Upgrading any one-step quasi-descent `∫ f ∂(κ x) ≤ c₁ * f x + c₂` (`c₁ ∈ (0, 1)`, `c₂ > 0`)
on measurable `f ≥ 1` to `(V4)` geometric drift on `{x | f x ≤ r₀}` (`2 * c₂ / (1 - c₁) ≤ r₀`). -/
theorem satisfiesGeometricDrift_of_quasi_descent {S : Type*} [MeasurableSpace S]
    {κ : Kernel S S} {f : S → ℝ} (hf : Measurable f) (hf1 : ∀ x, 1 ≤ f x) {c₁ c₂ r₀ : ℝ}
    (hc₁ : c₁ ∈ Set.Ioo (0 : ℝ) 1) (hc₂ : 0 < c₂) (hr₀ : 2 * c₂ / (1 - c₁) ≤ r₀)
    (hdrift : ∀ x, Integrable f (κ x) ∧ ∫ y, f y ∂(κ x) ≤ c₁ * f x + c₂) :
    SatisfiesGeometricDrift κ f {x | f x ≤ r₀} ((1 - c₁) / 2) c₂ := by
  have h1c : 0 < 1 - c₁ := sub_pos.mpr hc₁.2
  refine satisfiesGeometricDrift_iff.mpr ⟨hf, hf1, measurableSet_le hf measurable_const,
    half_pos h1c, hc₂.le, fun x ↦ ⟨(hdrift x).1, ?_⟩⟩
  by_cases hx : x ∈ {y | f y ≤ r₀}
  · rw [indicator_of_mem hx]
    linarith [(hdrift x).2, mul_nonneg (half_pos h1c).le (zero_le_one.trans (hf1 x))]
  · rw [indicator_of_notMem hx]
    linarith [(hdrift x).2, (div_le_iff₀ h1c).mp (hr₀.trans (not_le.mp hx).le)]

/-- Square-root Lyapunov quasi-descent (`App-minor.tex:91-96`): if `g ≥ 1` satisfies
`∫ g ∂(κ x) ≤ c₁ * g x + c₂`, then `Real.sqrt ∘ g` satisfies
`∫ √g ∂(κ x) ≤ √c₁ * √(g x) + √c₂`. -/
theorem sqrt_quasi_descent_of_quasi_descent {S : Type*} [MeasurableSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] {g : S → ℝ} (hg : Measurable g) (hg1 : ∀ x, 1 ≤ g x)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Set.Ioo (0 : ℝ) 1) (hc₂ : 0 < c₂)
    (hdrift : ∀ x, Integrable g (κ x) ∧ ∫ y, g y ∂(κ x) ≤ c₁ * g x + c₂) :
    (∀ x, Integrable (fun y ↦ Real.sqrt (g y)) (κ x) ∧
      ∫ y, Real.sqrt (g y) ∂(κ x) ≤ Real.sqrt c₁ * Real.sqrt (g x) + Real.sqrt c₂) ∧
      Real.sqrt c₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < Real.sqrt c₂ := by
  refine ⟨fun x ↦ ?_, ⟨Real.sqrt_pos.mpr hc₁.1, by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hc₁.1.le hc₁.2⟩, Real.sqrt_pos.mpr hc₂⟩
  have hf_int : Integrable (fun y ↦ Real.sqrt (g y)) (κ x) :=
    ((hdrift x).1.add (integrable_const 1)).mono' hg.sqrt.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have h1 : 1 ≤ Real.sqrt (g y) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hg1 y)
        dsimp only [Pi.add_apply]; nlinarith [Real.mul_self_sqrt (zero_le_one.trans (hg1 y))])
  refine ⟨hf_int, ?_⟩
  let m : ℝ := ∫ y, Real.sqrt (g y) ∂(κ x)
  have hm0 : 0 ≤ m := integral_nonneg fun y ↦ Real.sqrt_nonneg _
  have hvar : 0 ≤ ∫ y, (Real.sqrt (g y) - m) ^ 2 ∂(κ x) := integral_nonneg fun y ↦ sq_nonneg _
  have hexp : (fun y ↦ (Real.sqrt (g y) - m) ^ 2) =
      fun y ↦ g y - 2 * m * Real.sqrt (g y) + m ^ 2 := funext fun y ↦ by
    have hsq := Real.sq_sqrt (zero_le_one.trans (hg1 y)); ring_nf; linarith
  have hm_int : Integrable (fun y ↦ 2 * m * Real.sqrt (g y)) (κ x) := hf_int.const_mul (2 * m)
  have h12 : Integrable (fun y ↦ g y - 2 * m * Real.sqrt (g y)) (κ x) := (hdrift x).1.sub hm_int
  rw [hexp, integral_add h12 (integrable_const _), integral_sub (hdrift x).1 hm_int,
    integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul] at hvar
  have hm_sq : m ^ 2 ≤ ∫ y, g y ∂(κ x) := by
    change 0 ≤ ∫ y, g y ∂(κ x) - 2 * m * m + m ^ 2 at hvar; linarith
  have hle_rhs : m ^ 2 ≤ (Real.sqrt c₁ * Real.sqrt (g x) + Real.sqrt c₂) ^ 2 := calc
    m ^ 2 ≤ ∫ y, g y ∂(κ x) := hm_sq
    _ ≤ c₁ * g x + c₂ := (hdrift x).2
    _ ≤ (Real.sqrt c₁ * Real.sqrt (g x) + Real.sqrt c₂) ^ 2 := by
        have hcross : 0 ≤ Real.sqrt c₁ * Real.sqrt (g x) * Real.sqrt c₂ := by positivity
        nlinarith [Real.sq_sqrt hc₁.1.le, Real.sq_sqrt (zero_le_one.trans (hg1 x)),
          Real.sq_sqrt hc₂.le, hcross]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hle_rhs

/-- `(V4)` geometric drift for `Real.sqrt ∘ g` on sublevel sets `{x | Real.sqrt (g x) ≤ r₀}`. -/
theorem satisfiesGeometricDrift_sqrt_of_quasi_descent {S : Type*} [MeasurableSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] {g : S → ℝ} (hg : Measurable g) (hg1 : ∀ x, 1 ≤ g x)
    {c₁ c₂ r₀ : ℝ} (hc₁ : c₁ ∈ Set.Ioo (0 : ℝ) 1) (hc₂ : 0 < c₂)
    (hr₀ : 2 * Real.sqrt c₂ / (1 - Real.sqrt c₁) ≤ r₀)
    (hdrift : ∀ x, Integrable g (κ x) ∧ ∫ y, g y ∂(κ x) ≤ c₁ * g x + c₂) :
    SatisfiesGeometricDrift κ (fun x ↦ Real.sqrt (g x)) {x | Real.sqrt (g x) ≤ r₀}
      ((1 - Real.sqrt c₁) / 2) (Real.sqrt c₂) := by
  obtain ⟨hsqrt_drift, hsc₁, hsc₂⟩ := sqrt_quasi_descent_of_quasi_descent hg hg1 hc₁ hc₂ hdrift
  refine satisfiesGeometricDrift_of_quasi_descent hg.sqrt (fun x ↦ ?_) hsc₁ hsc₂ hr₀ hsqrt_drift
  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hg1 x)

/-- Geometric drift (`cor:geomdrift`) for `sgdaKernel` with `f₁ := lyapunovEnergy x₁`. -/
theorem sgdaKernel_satisfiesGeometricDrift_energy
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xStar x₁ : EuclideanSpace ℝ (Fin d)}
    {mu lam L sigma gamma : ℝ} {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hgamma_pos : 0 < gamma)
    (hgamma_lt : gamma < mu / L ^ 2) (hx₁ : x₁ ∈ viSolutions V) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin d))) (beta b : ℝ),
      SatisfiesGeometricDrift (sgdaKernel V gamma νU) (lyapunovEnergy x₁) C beta b :=
  let ⟨_, hc₁, _, hc₂, hdrift⟩ :=
    sgdaKernel_energy_quasi_descent_of_mem_viSolutions hV hwqsm hlg hνU hgamma_pos hgamma_lt hx₁
  ⟨_, _, _, satisfiesGeometricDrift_of_quasi_descent (measurable_lyapunovEnergy x₁)
    (one_le_lyapunovEnergy x₁) hc₁ hc₂ le_rfl hdrift⟩

/-- Geometric drift (`cor:geomdrift-app`) for `sgdaKernel` with `√(lyapunovEnergy x₁)`. -/
theorem sgdaKernel_satisfiesGeometricDrift_sqrt_energy
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xStar x₁ : EuclideanSpace ℝ (Fin d)}
    {mu lam L sigma gamma : ℝ} {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hgamma_pos : 0 < gamma)
    (hgamma_lt : gamma < mu / L ^ 2) (hx₁ : x₁ ∈ viSolutions V) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin d))) (beta b : ℝ), SatisfiesGeometricDrift
      (sgdaKernel V gamma νU) (fun x ↦ Real.sqrt (lyapunovEnergy x₁ x)) C beta b :=
  have : IsMarkovKernel νU := (isZeroMeanBoundedVarNoise_iff.mp hνU).1
  let ⟨_, hc₁, _, hc₂, hdrift⟩ :=
    sgdaKernel_energy_quasi_descent_of_mem_viSolutions hV hwqsm hlg hνU hgamma_pos hgamma_lt hx₁
  ⟨_, _, _, satisfiesGeometricDrift_sqrt_of_quasi_descent (measurable_lyapunovEnergy x₁)
    (one_le_lyapunovEnergy x₁) hc₁ hc₂ le_rfl hdrift⟩

/-- Geometric drift (`cor:geomdrift`) for `segKernel` with `f₁ := lyapunovEnergy x₁`. -/
theorem segKernel_satisfiesGeometricDrift_energy
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xStar x₁ : EuclideanSpace ℝ (Fin d)}
    {mu lam ell alpha sigma gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hgamma_pos : 0 < gamma) (hgamma_lt : gamma < 1 / (2 * mu + Real.sqrt 3 * ell))
    (hx₁ : x₁ ∈ viSolutions V) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin d))) (beta b : ℝ),
      SatisfiesGeometricDrift (segKernel V alpha gamma νU) (lyapunovEnergy x₁) C beta b :=
  let ⟨_, hc₁, _, hc₂, hdrift⟩ := segKernel_energy_quasi_descent_of_mem_viSolutions
    hwqsm hlip hνU halpha0 halpha1 hgamma_pos hgamma_lt hx₁
  ⟨_, _, _, satisfiesGeometricDrift_of_quasi_descent (measurable_lyapunovEnergy x₁)
    (one_le_lyapunovEnergy x₁) hc₁ hc₂ le_rfl hdrift⟩

/-- Geometric drift (`cor:geomdrift-app`) for `segKernel` with `√(lyapunovEnergy x₁)`. -/
theorem segKernel_satisfiesGeometricDrift_sqrt_energy
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xStar x₁ : EuclideanSpace ℝ (Fin d)}
    {mu lam ell alpha sigma gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hgamma_pos : 0 < gamma) (hgamma_lt : gamma < 1 / (2 * mu + Real.sqrt 3 * ell))
    (hx₁ : x₁ ∈ viSolutions V) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin d))) (beta b : ℝ), SatisfiesGeometricDrift
      (segKernel V alpha gamma νU) (fun x ↦ Real.sqrt (lyapunovEnergy x₁ x)) C beta b :=
  have : IsMarkovKernel νU := (isZeroMeanBoundedVarNoise_iff.mp hνU).1
  let ⟨_, hc₁, _, hc₂, hdrift⟩ := segKernel_energy_quasi_descent_of_mem_viSolutions
    hwqsm hlip hνU halpha0 halpha1 hgamma_pos hgamma_lt hx₁
  ⟨_, _, _, satisfiesGeometricDrift_sqrt_of_quasi_descent (measurable_lyapunovEnergy x₁)
    (one_le_lyapunovEnergy x₁) hc₁ hc₂ le_rfl hdrift⟩

/-- Paper statement `\label{cor:geomdrift}` / `\label{cor:geomdrift-app}` for SGDA. -/
theorem cor_geomdrift_sgda
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xStar x₁ : EuclideanSpace ℝ (Fin d)}
    {mu lam L sigma gamma : ℝ} {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hgamma_pos : 0 < gamma)
    (hgamma_lt : gamma < mu / L ^ 2) (hx₁ : x₁ ∈ viSolutions V) :
    (∃ C₁ beta₁ b₁, SatisfiesGeometricDrift (sgdaKernel V gamma νU)
      (lyapunovEnergy x₁) C₁ beta₁ b₁) ∧
    (∃ C₂ beta₂ b₂, SatisfiesGeometricDrift (sgdaKernel V gamma νU)
      (fun x ↦ Real.sqrt (lyapunovEnergy x₁ x)) C₂ beta₂ b₂) :=
  ⟨sgdaKernel_satisfiesGeometricDrift_energy hV hwqsm hlg hνU hgamma_pos hgamma_lt hx₁,
   sgdaKernel_satisfiesGeometricDrift_sqrt_energy hV hwqsm hlg hνU hgamma_pos hgamma_lt hx₁⟩

/-- Paper statement `\label{cor:geomdrift}` / `\label{cor:geomdrift-app}` for SEG. -/
theorem cor_geomdrift_seg
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xStar x₁ : EuclideanSpace ℝ (Fin d)}
    {mu lam ell alpha sigma gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hgamma_pos : 0 < gamma) (hgamma_lt : gamma < 1 / (2 * mu + Real.sqrt 3 * ell))
    (hx₁ : x₁ ∈ viSolutions V) :
    (∃ C₁ beta₁ b₁, SatisfiesGeometricDrift (segKernel V alpha gamma νU)
      (lyapunovEnergy x₁) C₁ beta₁ b₁) ∧
    (∃ C₂ beta₂ b₂, SatisfiesGeometricDrift (segKernel V alpha gamma νU)
      (fun x ↦ Real.sqrt (lyapunovEnergy x₁ x)) C₂ beta₂ b₂) :=
  ⟨segKernel_satisfiesGeometricDrift_energy hwqsm hlip hνU halpha0 halpha1 hgamma_pos hgamma_lt hx₁,
   segKernel_satisfiesGeometricDrift_sqrt_energy
    hwqsm hlip hνU halpha0 halpha1 hgamma_pos hgamma_lt hx₁⟩

/-- Unified geometric drift corollary `\label{cor:geomdrift}` / `\label{cor:geomdrift-app}` for
both `sgdaKernel` and `segKernel` on `lyapunovEnergy x₁` and `√(lyapunovEnergy x₁)`. -/
theorem cor_geomdrift
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xStar x₁ : EuclideanSpace ℝ (Fin d)}
    {mu lam sigma : ℝ} {νU κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hνU : IsZeroMeanBoundedVarNoise νU sigma)
    (hx₁ : x₁ ∈ viSolutions V)
    (halg :
      (∃ L gamma : ℝ, Measurable V ∧ HasLinearGrowth V L ∧
        0 < gamma ∧ gamma < mu / L ^ 2 ∧ κ = sgdaKernel V gamma νU) ∨
      (∃ ell alpha gamma : ℝ, IsLipschitzOp V ell ∧ 0 < alpha ∧ alpha < 1 ∧
        0 < gamma ∧ gamma < 1 / (2 * mu + Real.sqrt 3 * ell) ∧ κ = segKernel V alpha gamma νU)) :
    (∃ C₁ beta₁ b₁, SatisfiesGeometricDrift κ (lyapunovEnergy x₁) C₁ beta₁ b₁) ∧
    (∃ C₂ beta₂ b₂, SatisfiesGeometricDrift κ
      (fun x ↦ Real.sqrt (lyapunovEnergy x₁ x)) C₂ beta₂ b₂) := by
  rcases halg with ⟨L, gamma, hV, hlg, hgp, hgl, rfl⟩ |
      ⟨ell, alpha, gamma, hlip, ha0, ha1, hgp, hgl, rfl⟩
  · exact cor_geomdrift_sgda hV hwqsm hlg hνU hgp hgl hx₁
  · exact cor_geomdrift_seg hwqsm hlip hνU ha0 ha1 hgp hgl hx₁

end GeometricDrift

/-! ### 2. Ergodic Classification, Invariant Measure, and Recurrence (`lem:properties`) -/

section ErgodicProperties

variable {d : ℕ}

private lemma one_step_pos_of_closedBall_minorization
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (xStar : EuclideanSpace ℝ (Fin d))
    (hmin_ball : ∀ r : ℝ, 0 < r →
      let C : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall xStar r
      let ν : Measure (EuclideanSpace ℝ (Fin d)) := (volume C)⁻¹ • volume.restrict C
      ∃ δ > 0, SatisfiesMinorization κ C δ ν) :
    ∀ (x : EuclideanSpace ℝ (Fin d)) ⦃A : Set (EuclideanSpace ℝ (Fin d))⦄,
      MeasurableSet A → 0 < volume A → 0 < κ x A := by
  intro x A hA hvolA
  have hcov : A = ⋃ n : ℕ, A ∩ Metric.closedBall xStar (n + 1 : ℝ) := by
    ext y; simp only [mem_iUnion, mem_inter_iff, Metric.mem_closedBall, dist_eq_norm]
    exact ⟨fun hy ↦ let ⟨n, hn⟩ := exists_nat_ge ‖y - xStar‖; ⟨n, hy, by linarith⟩,
      fun ⟨_, hy, _⟩ ↦ hy⟩
  have hne_all : ∃ n : ℕ, 0 < volume (A ∩ Metric.closedBall xStar (n + 1 : ℝ)) := by
    by_contra! hzero
    exact hvolA.ne' (by rw [hcov]; exact measure_iUnion_null fun n ↦ le_antisymm (hzero n) bot_le)
  obtain ⟨n, hn_pos⟩ := hne_all
  let r : ℝ := max ‖x - xStar‖ (n + 1 : ℝ) + 1
  obtain ⟨δ, hδ, hmin⟩ := hmin_ball r (by positivity)
  obtain ⟨-, -, -, -, -, hsm⟩ := satisfiesMinorization_iff.mp hmin
  have hxC : x ∈ Metric.closedBall xStar r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    dsimp [r]; linarith [le_max_left ‖x - xStar‖ (n + 1 : ℝ)]
  have hsub : A ∩ Metric.closedBall xStar (n + 1 : ℝ) ⊆ A ∩ Metric.closedBall xStar r :=
    fun y ⟨hyA, hyB⟩ ↦ ⟨hyA, by
      rw [Metric.mem_closedBall, dist_eq_norm] at hyB ⊢
      dsimp [r]; linarith [le_max_right ‖x - xStar‖ (n + 1 : ℝ)]⟩
  have hνA_pos : 0 < ((volume (Metric.closedBall xStar r))⁻¹ •
      volume.restrict (Metric.closedBall xStar r)) A := by
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply hA]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (volume_closedBall_lt_top xStar r).ne)
      (hn_pos.trans_le (measure_mono hsub)).ne'
  exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne' hνA_pos.ne').trans_le (hsm.le_apply hxC hA)

private lemma integrable_energy_pow
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel κ]
    {xStar : EuclideanSpace ℝ (Fin d)} {c₁ c₂ : ℝ}
    (hdrift : ∀ x, Integrable (lyapunovEnergy xStar) (κ x) ∧
      ∫ y, lyapunovEnergy xStar y ∂(κ x) ≤ c₁ * lyapunovEnergy xStar x + c₂)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) : Integrable (lyapunovEnergy xStar) ((κ ^ n) x) := by
  induction n with
  | zero =>
    simpa [Kernel.one_def, Kernel.id_apply] using
      integrable_dirac' (measurable_lyapunovEnergy xStar).stronglyMeasurable (by simp)
  | succ n ih =>
    rw [show (κ ^ (n + 1) : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) x =
      κ ∘ₘ ((κ ^ n) x) by rw [pow_succ']; exact Kernel.comp_apply κ (κ ^ n) x]
    refine (Measure.integrable_comp_iff (measurable_lyapunovEnergy xStar).aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun y ↦ (hdrift y).1, ?_⟩
    have hsm := (measurable_lyapunovEnergy xStar).norm.stronglyMeasurable.integral_kernel (κ := κ)
    refine ((ih.const_mul c₁).add (integrable_const c₂)).mono' hsm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    have hnorm_eq : (∫ z, ‖lyapunovEnergy xStar z‖ ∂κ y) = ∫ z, lyapunovEnergy xStar z ∂κ y :=
      integral_congr_ae (Filter.Eventually.of_forall fun z ↦
        Real.norm_of_nonneg (lyapunovEnergy_pos xStar z).le)
    rw [hnorm_eq, Real.norm_of_nonneg (integral_nonneg fun z ↦ (lyapunovEnergy_pos xStar z).le)]
    exact (hdrift y).2

private lemma ergodic_properties_of_drift_and_minorization
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel κ]
    (xStar : EuclideanSpace ℝ (Fin d))
    (hdrift : ∃ c₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ c₂ > 0, ∀ x, Integrable (lyapunovEnergy xStar) (κ x) ∧
      ∫ y, lyapunovEnergy xStar y ∂(κ x) ≤ c₁ * lyapunovEnergy xStar x + c₂)
    (hmin_ball : ∀ r : ℝ, 0 < r →
      let C : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall xStar r
      let ν : Measure (EuclideanSpace ℝ (Fin d)) := (volume C)⁻¹ • volume.restrict C
      ∃ δ > 0, SatisfiesMinorization κ C δ ν) :
    IsPhiIrreducible κ volume ∧ Kernel.IsIrreducible volume κ ∧
    IsStronglyAperiodic κ ∧ κ.IsAperiodicGeneral ∧
    (∃ π : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π', IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      Integrable (lyapunovEnergy xStar) π ∧
      (∃ M > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin d)) (n : ℕ),
        weightedTVDist (lyapunovEnergy xStar) ((κ ^ n) x) π ≤
          M * lyapunovEnergy xStar x * ρ ^ n) ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) x) π) atTop (𝓝 0)) ∧
      Kernel.IsHarrisRecurrent κ π ∧ IsChainHarrisRecurrent κ π ∧ IsChainPositiveRecurrent κ π ∧
      Kernel.IsHarrisRecurrent κ volume ∧ IsChainHarrisRecurrent κ volume ∧
      IsChainPositiveRecurrent κ volume) := by
  have h1pos := one_step_pos_of_closedBall_minorization xStar hmin_ball
  have hphi_irr : IsPhiIrreducible κ volume := isPhiIrreducible_iff.mpr fun x A hA hvolA ↦
    ⟨1, one_pos, by rw [pow_one]; exact h1pos x hA hvolA⟩
  have hIrr : Kernel.IsIrreducible volume κ := isPhiIrreducible_iff_isIrreducible.mp hphi_irr
  obtain ⟨c₁, hc₁, c₂, hc₂, hd⟩ := hdrift
  let R : ℝ := max 2 (2 * c₂ / (1 - c₁) + 1)
  let r_sub : ℝ := Real.sqrt (R - 1)
  have hr_sub : 0 < r_sub :=
    Real.sqrt_pos.mpr (sub_pos.mpr (lt_of_lt_of_le (by norm_num) (le_max_left _ _)))
  obtain ⟨δ, hδ, hmin_ball_sub⟩ := hmin_ball r_sub hr_sub
  have hsub_eq : {x : EuclideanSpace ℝ (Fin d) | lyapunovEnergy xStar x ≤ R} =
      Metric.closedBall xStar r_sub := lyapunovEnergy_sublevel_eq_closedBall xStar (by norm_num [R])
  have hmin_sub : SatisfiesMinorization κ {x | lyapunovEnergy xStar x ≤ R} δ
      ((volume (Metric.closedBall xStar r_sub))⁻¹ •
        volume.restrict (Metric.closedBall xStar r_sub)) := by rw [hsub_eq]; exact hmin_ball_sub
  obtain ⟨-, hC_meas, _, hνC, _, hsm⟩ := satisfiesMinorization_iff.mp hmin_sub
  have hap_gen : κ.IsAperiodicGeneral := Kernel.isAperiodicGeneral_of_smallSet_pos_of_isIrreducible
    hC_meas hδ hsm (by rw [hsub_eq]; exact volume_closedBall_pos xStar hr_sub)
    (by rw [hνC]; exact zero_lt_one)
  obtain ⟨π, hπ_prob, hπ_inv, hπ_uniq, hEπ_int, _, M, hM, ρ, hρ, hgeom⟩ :=
    existsUnique_invariant_geometric_ergodic_of_drift_minorization
      (measurable_lyapunovEnergy xStar) (fun x ↦ (lyapunovEnergy_pos xStar x).le)
      hc₁.1.le hc₁.2 hc₂.le (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)) hδ hd hsm
  have hweighted : ∀ (x : EuclideanSpace ℝ (Fin d)) (n : ℕ),
      weightedTVDist (lyapunovEnergy xStar) ((κ ^ n) x) π ≤
        (2 * M) * lyapunovEnergy xStar x * ρ ^ n := fun x n ↦ by
    have hEn := integrable_energy_pow hd x n
    have hW := (weightedTVDist_mono_weight hEn hEπ_int ((integrable_const 1).add hEn)
      ((integrable_const 1).add hEπ_int) (fun _ ↦ le_add_of_nonneg_left zero_le_one)).trans
      (hgeom x n)
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show 1 + lyapunovEnergy xStar x ≤ 2 * lyapunovEnergy xStar x by
        linarith [one_le_lyapunovEnergy xStar x]) hM.le) (pow_nonneg hρ.1.le n)
    exact hW.trans (by linarith)
  have htv : ∀ x : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) x) π) atTop (𝓝 0) := fun x ↦
    squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ (tvDist_le_weightedTVDist (fun y ↦ by
        dsimp only [Pi.add_apply]; linarith [one_le_lyapunovEnergy xStar y])
      ((integrable_const 1).add (integrable_energy_pow hd x n))
      ((integrable_const 1).add hEπ_int)).trans (hgeom x n)) (by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_mul _)
  have hHarris_π : Kernel.IsHarrisRecurrent κ π :=
    Kernel.isHarrisRecurrent_of_tendsto_tvDist hπ_inv htv
  have hvol_imp_π : ∀ ⦃A : Set (EuclideanSpace ℝ (Fin d))⦄,
      MeasurableSet A → 0 < volume A → 0 < π A := fun A hA hvolA ↦ by
    have hbind : π A = ∫⁻ y, κ y A ∂π := by
      conv_lhs => rw [← hπ_inv.def]; rw [Measure.bind_apply hA κ.aemeasurable]
    rw [hbind, lintegral_pos_iff_support (κ.measurable_coe hA),
      eq_univ_iff_forall.mpr fun y ↦ Function.mem_support.mpr (h1pos y hA hvolA).ne', measure_univ]
    exact zero_lt_one
  have hHarris_vol : Kernel.IsHarrisRecurrent κ volume := Kernel.isHarrisRecurrent_iff.mpr
    fun x A hA hvolA ↦ (Kernel.isHarrisRecurrent_iff.mp hHarris_π) x hA (hvol_imp_π hA hvolA)
  have hset_pos : ∀ x : EuclideanSpace ℝ (Fin d), ∀ ⦃A : Set (EuclideanSpace ℝ (Fin d))⦄,
      MeasurableSet A → 0 < π A → 0 < Filter.limsup (fun n : ℕ ↦ (κ ^ n) x A) atTop :=
    fun x A hA _ ↦ by
      have hof := ENNReal.tendsto_ofReal (by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ abs_measureReal_sub_le_tvDist hA) (htv x) :
          Tendsto (fun n : ℕ ↦ ((κ ^ n) x).real A) atTop (𝓝 (π.real A)))
      rw [MeasureTheory.ofReal_measureReal (measure_ne_top π A)] at hof
      simpa only [(hof.congr fun n ↦
        MeasureTheory.ofReal_measureReal (measure_ne_top ((κ ^ n) x) A)).limsup_eq]
  refine ⟨hphi_irr, hIrr, hmin_sub.isStronglyAperiodic, hap_gen, π, hπ_prob, hπ_inv, hπ_uniq,
    hEπ_int, ⟨2 * M, mul_pos two_pos hM, ρ, hρ, hweighted⟩, htv, hHarris_π,
    isChainHarrisRecurrent_iff_isHarrisRecurrent.mpr hHarris_π, isChainPositiveRecurrent_iff.mpr
      ⟨isPhiIrreducible_iff_isIrreducible.mpr hHarris_π.isIrreducible, fun A hA hπA ↦
        isSetPositive_iff.mpr ⟨hA, fun x _ ↦ hset_pos x hA hπA⟩⟩, hHarris_vol,
    isChainHarrisRecurrent_iff_isHarrisRecurrent.mpr hHarris_vol, isChainPositiveRecurrent_iff.mpr
      ⟨hphi_irr, fun A hA hvolA ↦ isSetPositive_iff.mpr ⟨hA, fun x _ ↦
        hset_pos x hA (hvol_imp_π hA hvolA)⟩⟩⟩

/-- `volume`-irreducibility (`IsPhiIrreducible ... volume`) for `sgdaKernel`. -/
theorem sgdaKernel_isPhiIrreducible_volume
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hlg : HasLinearGrowth V L) (hgamma : 0 < gamma)
    (hdecomp : HasDecomposedUniformBoundedDensity νU) :
    IsPhiIrreducible (sgdaKernel V gamma νU) volume :=
  have : IsMarkovKernel νU := hdecomp.isMarkovKernel
  isPhiIrreducible_iff.mpr fun x A hA hvolA ↦ ⟨1, one_pos, by
    rw [pow_one]; exact one_step_pos_of_closedBall_minorization 0
      (fun _ hr ↦ sgdaKernel_minorization_closedBall hV hlg hgamma hdecomp 0 hr) x hA hvolA⟩

/-- `volume`-irreducibility (`IsPhiIrreducible ... volume`) for `segKernel`. -/
theorem segKernel_isPhiIrreducible_volume
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ell alpha gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hlip : IsLipschitzOp V ell) (halpha : 0 < alpha) (hgamma : 0 < gamma)
    (hdecomp : HasDecomposedUniformBoundedDensity νU) :
    IsPhiIrreducible (segKernel V alpha gamma νU) volume :=
  have : IsMarkovKernel νU := hdecomp.isMarkovKernel
  isPhiIrreducible_iff.mpr fun x A hA hvolA ↦ ⟨1, one_pos, by
    rw [pow_one]; exact one_step_pos_of_closedBall_minorization 0
      (fun _ hr ↦ segKernel_minorization_closedBall hlip halpha hgamma hdecomp 0 hr) x hA hvolA⟩

/-- Strong aperiodicity (`IsStronglyAperiodic`) for `sgdaKernel`. -/
theorem sgdaKernel_isStronglyAperiodic
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hlg : HasLinearGrowth V L) (hgamma : 0 < gamma)
    (hdecomp : HasDecomposedUniformBoundedDensity νU) :
    IsStronglyAperiodic (sgdaKernel V gamma νU) :=
  let ⟨_, _, hmin⟩ := sgdaKernel_minorization_closedBall hV hlg hgamma hdecomp 0 one_pos
  hmin.isStronglyAperiodic

/-- Strong aperiodicity (`IsStronglyAperiodic`) for `segKernel`. -/
theorem segKernel_isStronglyAperiodic
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ell alpha gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hlip : IsLipschitzOp V ell) (halpha : 0 < alpha) (hgamma : 0 < gamma)
    (hdecomp : HasDecomposedUniformBoundedDensity νU) :
    IsStronglyAperiodic (segKernel V alpha gamma νU) :=
  let ⟨_, _, hmin⟩ := segKernel_minorization_closedBall hlip halpha hgamma hdecomp 0 one_pos
  hmin.isStronglyAperiodic

/-- Full ergodic classification (`lem:properties`) and weighted TV geometric ergodicity for
`sgdaKernel V gamma νU`. -/
theorem lem_properties_sgda
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xStar : EuclideanSpace ℝ (Fin d)}
    {mu lam L sigma gamma : ℝ} {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hwqsm : IsWQSM V xStar mu lam)
    (hlg : HasLinearGrowth V L) (hνU : IsZeroMeanBoundedVarNoise νU sigma)
    (hdecomp : HasDecomposedUniformBoundedDensity νU) (hgamma_pos : 0 < gamma)
    (hgamma_lt : gamma < mu / L ^ 2) :
    ∃ (_ : IsMarkovKernel (sgdaKernel V gamma νU)),
      IsPhiIrreducible (sgdaKernel V gamma νU) volume ∧
      Kernel.IsIrreducible volume (sgdaKernel V gamma νU) ∧
      IsStronglyAperiodic (sgdaKernel V gamma νU) ∧
      (sgdaKernel V gamma νU).IsAperiodicGeneral ∧
      (∃ π : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure π ∧
        (sgdaKernel V gamma νU).Invariant π ∧
        (∀ π', IsProbabilityMeasure π' → (sgdaKernel V gamma νU).Invariant π' → π' = π) ∧
        Integrable (lyapunovEnergy xStar) π ∧
        (∃ M > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin d)) (n : ℕ),
          weightedTVDist (lyapunovEnergy xStar) (((sgdaKernel V gamma νU) ^ n) x) π ≤
            M * lyapunovEnergy xStar x * ρ ^ n) ∧
        (∀ x : EuclideanSpace ℝ (Fin d),
          Tendsto (fun n : ℕ ↦ tvDist (((sgdaKernel V gamma νU) ^ n) x) π) atTop (𝓝 0)) ∧
        Kernel.IsHarrisRecurrent (sgdaKernel V gamma νU) π ∧
        IsChainHarrisRecurrent (sgdaKernel V gamma νU) π ∧
        IsChainPositiveRecurrent (sgdaKernel V gamma νU) π ∧
        Kernel.IsHarrisRecurrent (sgdaKernel V gamma νU) volume ∧
        IsChainHarrisRecurrent (sgdaKernel V gamma νU) volume ∧
        IsChainPositiveRecurrent (sgdaKernel V gamma νU) volume) :=
  have : IsMarkovKernel νU := hdecomp.isMarkovKernel
  ⟨inferInstance, ergodic_properties_of_drift_and_minorization xStar
    (sgdaKernel_energy_quasi_descent hV hwqsm hlg hνU hgamma_pos hgamma_lt)
    (fun _ hr ↦ sgdaKernel_minorization_closedBall hV hlg hgamma_pos hdecomp xStar hr)⟩

/-- Full ergodic classification (`lem:properties`) and weighted TV geometric ergodicity for
`segKernel V alpha gamma νU`. -/
theorem lem_properties_seg
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xStar : EuclideanSpace ℝ (Fin d)}
    {mu lam ell alpha sigma gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) (hgamma_pos : 0 < gamma)
    (hgamma_lt : gamma < 1 / (2 * mu + Real.sqrt 3 * ell)) :
    ∃ (_ : IsMarkovKernel (segKernel V alpha gamma νU)),
      IsPhiIrreducible (segKernel V alpha gamma νU) volume ∧
      Kernel.IsIrreducible volume (segKernel V alpha gamma νU) ∧
      IsStronglyAperiodic (segKernel V alpha gamma νU) ∧
      (segKernel V alpha gamma νU).IsAperiodicGeneral ∧
      (∃ π : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure π ∧
        (segKernel V alpha gamma νU).Invariant π ∧
        (∀ π', IsProbabilityMeasure π' → (segKernel V alpha gamma νU).Invariant π' → π' = π) ∧
        Integrable (lyapunovEnergy xStar) π ∧
        (∃ M > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin d)) (n : ℕ),
          weightedTVDist (lyapunovEnergy xStar) (((segKernel V alpha gamma νU) ^ n) x) π ≤
            M * lyapunovEnergy xStar x * ρ ^ n) ∧
        (∀ x : EuclideanSpace ℝ (Fin d),
          Tendsto (fun n : ℕ ↦ tvDist (((segKernel V alpha gamma νU) ^ n) x) π) atTop (𝓝 0)) ∧
        Kernel.IsHarrisRecurrent (segKernel V alpha gamma νU) π ∧
        IsChainHarrisRecurrent (segKernel V alpha gamma νU) π ∧
        IsChainPositiveRecurrent (segKernel V alpha gamma νU) π ∧
        Kernel.IsHarrisRecurrent (segKernel V alpha gamma νU) volume ∧
        IsChainHarrisRecurrent (segKernel V alpha gamma νU) volume ∧
        IsChainPositiveRecurrent (segKernel V alpha gamma νU) volume) :=
  have : IsMarkovKernel νU := hdecomp.isMarkovKernel
  ⟨inferInstance, ergodic_properties_of_drift_and_minorization xStar
    (segKernel_energy_quasi_descent hwqsm hlip hνU halpha0 halpha1 hgamma_pos hgamma_lt)
    (fun _ hr ↦ segKernel_minorization_closedBall hlip halpha0 hgamma_pos hdecomp xStar hr)⟩

/-- Geometric ergodicity specialization for `sgdaKernel`. -/
theorem sgdaKernel_geometric_ergodic
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xStar : EuclideanSpace ℝ (Fin d)}
    {mu lam L sigma gamma : ℝ} {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (hgamma_pos : 0 < gamma) (hgamma_lt : gamma < mu / L ^ 2) :
    ∃ π : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure π ∧
      (sgdaKernel V gamma νU).Invariant π ∧
      (∀ π', IsProbabilityMeasure π' → (sgdaKernel V gamma νU).Invariant π' → π' = π) ∧
      Integrable (lyapunovEnergy xStar) π ∧ ∃ M > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (x : EuclideanSpace ℝ (Fin d)) (n : ℕ), weightedTVDist (lyapunovEnergy xStar)
        (((sgdaKernel V gamma νU) ^ n) x) π ≤ M * lyapunovEnergy xStar x * ρ ^ n :=
  have : IsMarkovKernel νU := hdecomp.isMarkovKernel
  let ⟨_, _, _, _, _, π, hp, hi, hu, he, hgeom, _⟩ :=
    lem_properties_sgda hV hwqsm hlg hνU hdecomp hgamma_pos hgamma_lt
  ⟨π, hp, hi, hu, he, hgeom⟩

/-- Geometric ergodicity specialization for `segKernel`. -/
theorem segKernel_geometric_ergodic
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xStar : EuclideanSpace ℝ (Fin d)}
    {mu lam ell alpha sigma gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) (hgamma_pos : 0 < gamma)
    (hgamma_lt : gamma < 1 / (2 * mu + Real.sqrt 3 * ell)) :
    ∃ π : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure π ∧
      (segKernel V alpha gamma νU).Invariant π ∧
      (∀ π', IsProbabilityMeasure π' → (segKernel V alpha gamma νU).Invariant π' → π' = π) ∧
      Integrable (lyapunovEnergy xStar) π ∧ ∃ M > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (x : EuclideanSpace ℝ (Fin d)) (n : ℕ), weightedTVDist (lyapunovEnergy xStar)
        (((segKernel V alpha gamma νU) ^ n) x) π ≤ M * lyapunovEnergy xStar x * ρ ^ n :=
  have : IsMarkovKernel νU := hdecomp.isMarkovKernel
  let ⟨_, _, _, _, _, π, hp, hi, hu, he, hgeom, _⟩ :=
    lem_properties_seg hwqsm hlip hνU hdecomp halpha0 halpha1 hgamma_pos hgamma_lt
  ⟨π, hp, hi, hu, he, hgeom⟩

/-- Unified paper lemma `\label{lem:properties}` (`Body/Results.tex:51-58`) for both `sgdaKernel`
and `segKernel`: `volume`-irreducibility, strong aperiodicity, unique invariant probability measure
`π`, Harris recurrence, and positive recurrence. -/
theorem lem_properties
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xStar : EuclideanSpace ℝ (Fin d)}
    {mu lam sigma : ℝ} {νU κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hνU : IsZeroMeanBoundedVarNoise νU sigma)
    (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (halg :
      (∃ L gamma : ℝ, Measurable V ∧ HasLinearGrowth V L ∧
        0 < gamma ∧ gamma < mu / L ^ 2 ∧ κ = sgdaKernel V gamma νU) ∨
      (∃ ell alpha gamma : ℝ, IsLipschitzOp V ell ∧ 0 < alpha ∧ alpha < 1 ∧
        0 < gamma ∧ gamma < 1 / (2 * mu + Real.sqrt 3 * ell) ∧ κ = segKernel V alpha gamma νU)) :
    ∃ (_ : IsMarkovKernel κ),
      IsPhiIrreducible κ volume ∧ IsStronglyAperiodic κ ∧
      ∃ π : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure π ∧ κ.Invariant π ∧
        (∀ π', IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
        IsChainHarrisRecurrent κ π ∧ IsChainPositiveRecurrent κ π ∧
        IsChainHarrisRecurrent κ volume ∧ IsChainPositiveRecurrent κ volume := by
  have : IsMarkovKernel νU := hdecomp.isMarkovKernel
  rcases halg with ⟨L, gamma, hV, hlg, hgp, hgl, rfl⟩ |
      ⟨ell, alpha, gamma, hlip, ha0, ha1, hgp, hgl, rfl⟩
  · let ⟨hmk, hirr, _, hsa, _, π, hp, hi, hu, _, _, _, _, hch, hcp, _, hchv, hcpv⟩ :=
      lem_properties_sgda hV hwqsm hlg hνU hdecomp hgp hgl
    exact ⟨hmk, hirr, hsa, π, hp, hi, hu, hch, hcp, hchv, hcpv⟩
  · let ⟨hmk, hirr, _, hsa, _, π, hp, hi, hu, _, _, _, _, hch, hcp, _, hchv, hcpv⟩ :=
      lem_properties_seg hwqsm hlip hνU hdecomp ha0 ha1 hgp hgl
    exact ⟨hmk, hirr, hsa, π, hp, hi, hu, hch, hcp, hchv, hcpv⟩

end ErgodicProperties

/-! ### 3. Fat-Cantor Clarifying Counterexample for `lem:properties-app` -/

section FatCantorCounterexample

private def realToEuclidOne : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun r := WithLp.toLp 2 fun _ ↦ r
  invFun x := x 0
  map_add' _ _ := by ext i; fin_cases i; simp
  map_smul' _ _ := by ext i; fin_cases i; simp
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i; rfl
  norm_map' r := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

/-- Clarifying counterexample for a statement discrepancy in `\label{lem:properties-app}`
(`Appendix/App-minor.tex:133`), which assumes every positive-Lebesgue-measure Borel set contains an
open ball: removing a dense union of open balls of total Lebesgue measure at most `1 / 2` from
`[0, 1]` yields a compact set `K ⊂ EuclideanSpace ℝ (Fin 1)` with `0 < volume K` and
`interior K = ∅`. -/
theorem erratum_positive_volume_empty_interior :
    ∃ K : Set (EuclideanSpace ℝ (Fin 1)),
      IsCompact K ∧ MeasurableSet K ∧ 0 < volume K ∧ interior K = ∅ := by
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  let U : Set ℝ := ⋃ n : ℕ, Metric.ball (q n : ℝ) (1 / 2 ^ (n + 3))
  let K₀ : Set ℝ := Set.Icc (0 : ℝ) 1 \ U
  have hK₀_compact : IsCompact K₀ := isCompact_Icc.diff (isOpen_iUnion fun _ ↦ Metric.isOpen_ball)
  have hU_vol : volume U ≤ (2⁻¹ : ℝ≥0∞) := calc
    volume U ≤ ∑' n : ℕ, volume (Metric.ball (q n : ℝ) (1 / 2 ^ (n + 3))) := measure_iUnion_le _
    _ = ∑' n : ℕ, (4⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ n := tsum_congr fun n ↦ by
        rw [Real.volume_ball, show 2 * ((1 : ℝ) / 2 ^ (n + 3)) = (4 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n by
            simp only [one_div, inv_pow]; ring,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
          ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    _ = (4⁻¹ : ℝ≥0∞) * ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := ENNReal.tsum_mul_left
    _ = 2⁻¹ := by
        rw [ENNReal.tsum_geometric_two, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
          ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_assoc,
          ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  have hK₀_pos : 0 < volume K₀ := by
    have h1 : (1 : ℝ≥0∞) ≤ volume K₀ + (2⁻¹ : ℝ≥0∞) := calc
      (1 : ℝ≥0∞) = volume (Set.Icc (0 : ℝ) 1) := by rw [Real.volume_Icc]; norm_num
      _ ≤ volume (K₀ ∪ U) := measure_mono fun x hx ↦
          by_cases (fun hxU : x ∈ U ↦ Or.inr hxU) (fun hxU ↦ Or.inl ⟨hx, hxU⟩)
      _ ≤ volume K₀ + volume U := measure_union_le _ _
      _ ≤ volume K₀ + (2⁻¹ : ℝ≥0∞) := add_le_add le_rfl hU_vol
    by_contra! hzero; rw [le_antisymm hzero bot_le, zero_add] at h1; norm_num at h1
  have hK₀_int : interior K₀ = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    obtain ⟨r, hr⟩ :=
      Rat.denseRange_cast.exists_mem_open Metric.isOpen_ball ⟨x, Metric.mem_ball_self hε⟩
    obtain ⟨n, rfl⟩ := hq r
    exact (hball.trans interior_subset hr).2
      (mem_iUnion.mpr ⟨n, Metric.mem_ball_self (by positivity)⟩)
  have hK_c : IsCompact (realToEuclidOne '' K₀) := hK₀_compact.image realToEuclidOne.continuous
  refine ⟨realToEuclidOne '' K₀, hK_c, hK_c.measurableSet, ?_, ?_⟩
  · rw [← realToEuclidOne.measurePreserving.measure_preimage hK_c.measurableSet.nullMeasurableSet,
      realToEuclidOne.injective.preimage_image K₀]
    exact hK₀_pos
  · simpa using (realToEuclidOne.toHomeomorph.image_interior K₀).symm.trans
      (by rw [hK₀_int, image_empty])

end FatCantorCounterexample

end Papers.arxiv_2306_16502
