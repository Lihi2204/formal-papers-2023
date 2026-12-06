module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Carles Domingo-Enrich and
Aram-Alexandre Pooladian, "An Explicit Expansion of the Kullback-Leibler Divergence along its
Fisher-Rao Gradient Flow", arXiv:2302.12229 (v1), https://arxiv.org/abs/2302.12229v1.
Original paper copyright (c) 2023 Carles Domingo-Enrich and Aram-Alexandre Pooladian, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Divergence
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Gibbs Measures, First Variation of KL Divergence, and Divergence Identities

This module formalizes the foundational Gibbs/Boltzmann probability measure API on
`EuclideanSpace ℝ (Fin d)`, the first variation of the Kullback–Leibler divergence and its Gâteaux
derivative along mean-zero perturbations, the $\chi^2$-divergence variance identity, and the
integral representation of $q$-Rényi divergence for Gibbs densities from Section 2.1 of
Domingo-Enrich and Pooladian (`arXiv:2302.12229v1`).

## Main declarations

* `Papers.arxiv_2302_12229.gibbsPartition`, `Papers.arxiv_2302_12229.gibbsDensity`,
  `Papers.arxiv_2302_12229.gibbsMeasure`, `Papers.arxiv_2302_12229.gibbsLogRatio`: Gibbs
  partition function, normalized Boltzmann density, probability measure `volume.tilted (-V)`, and
  log-density ratio.
* `Papers.arxiv_2302_12229.lt_ciInf_gibbsDensity_div_rpow_iff`,
  `Papers.arxiv_2302_12229.exists_pos_mul_gibbsDensity_rpow_le_iff_exists_le_sub`:
  equivalence between positivity of $\inf_x \rho_0(x)/\pi(x)^\beta$ and uniform lower bounds on
  $\beta V_*(x) - V_0(x)$.
* `Papers.arxiv_2302_12229.firstVarKL`,
  `Papers.arxiv_2302_12229.firstVarKL_eq_log_add_potential`,
  `Papers.arxiv_2302_12229.variance_firstVarKL_gibbsDensity`,
  `Papers.arxiv_2302_12229.hasDerivAt_integral_mul_log_div_gibbsDensity`,
  `Papers.arxiv_2302_12229.toReal_klDiv_withDensity_gibbsMeasure`,
  `Papers.arxiv_2302_12229.hasDerivAt_toReal_klDiv_add_mul`: first variation of the KL
  divergence and its Gâteaux derivative.
* `Papers.arxiv_2302_12229.toReal_chiSqDiv_eq_variance_rnDeriv`,
  `Papers.arxiv_2302_12229.toReal_chiSqDiv_eq_integral_sq_rnDeriv_sub_one`,
  `Papers.arxiv_2302_12229.renyiDiv_two_eq_ofReal_log_variance_add_one`,
  `Papers.arxiv_2302_12229.toReal_renyiDiv_two_eq_log_variance_add_one`,
  `Papers.arxiv_2302_12229.toReal_chiSqDiv_withDensity_gibbsMeasure`,
  `Papers.arxiv_2302_12229.toReal_chiSqDiv_withDensity_gibbsMeasure_eq_integral_sq_sub_one`,
  `Papers.arxiv_2302_12229.toReal_renyiDiv_two_withDensity_gibbsMeasure`,
  `Papers.arxiv_2302_12229.toReal_renyiDiv_withDensity_gibbsMeasure`,
  `Papers.arxiv_2302_12229.tendsto_toReal_renyiDiv_withDensity_gibbsMeasure_nhdsWithin_one`:
  $\chi^2$-divergence and $q$-Rényi divergence density formulas and $q \to 1^+$ limit.

## Source correspondence

* Section 2.1 and Remark 1 (`main.tex:146-165, 305-307`) in `main.tex`.
* Section 3 (`main.tex:280-292`, Assumptions **(A2)** and **(B)**) in `main.tex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_12229

open MeasureTheory ProbabilityTheory Real Set InformationTheory Filter
open scoped ENNReal NNReal Topology

/-! ### Gibbs / Boltzmann probability measures and densities -/

section GibbsMeasures

/-- Partition function $Z = \int_{\mathbb{R}^d} e^{-V(x)} \, dx$ of a potential $V$. -/
@[expose]
noncomputable def gibbsPartition {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x, Real.exp (-V x) ∂volume

/-- Normalized Gibbs probability density $\pi(x) = e^{-V(x)} / Z$ with respect to Lebesgue
measure on $\mathbb{R}^d$. -/
@[expose]
noncomputable def gibbsDensity {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-V x) / gibbsPartition V

/-- Gibbs probability measure $\pi \propto e^{-V}$ on $\mathbb{R}^d$, defined as the exponential
tilting `volume.tilted (-V)` of Lebesgue measure. -/
@[expose]
noncomputable def gibbsMeasure {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.tilted (fun x ↦ -V x)

/-- Log-density ratio $Y(x) = \log(\rho_0(x) / \pi(x))$ between two Gibbs densities. -/
@[expose]
noncomputable def gibbsLogRatio {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log (gibbsDensity V₀ x / gibbsDensity Vstar x)

/-- Definitional unfolding of `gibbsPartition`. -/
theorem gibbsPartition_def {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    gibbsPartition V = ∫ x, Real.exp (-V x) ∂volume := rfl

/-- Definitional unfolding of `gibbsDensity`. -/
theorem gibbsDensity_def {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gibbsDensity V x = Real.exp (-V x) / gibbsPartition V := rfl

/-- Definitional unfolding of `gibbsMeasure`. -/
theorem gibbsMeasure_def {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    gibbsMeasure V = volume.tilted (fun x ↦ -V x) := rfl

/-- Definitional unfolding of `gibbsLogRatio`. -/
theorem gibbsLogRatio_def {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gibbsLogRatio V₀ Vstar x = Real.log (gibbsDensity V₀ x / gibbsDensity Vstar x) := rfl

/-- Integrability of `x ↦ exp (-V x)` with respect to Lebesgue measure implies almost-everywhere
measurability of `V`. -/
theorem aemeasurable_of_integrable_exp_neg {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Integrable (fun x ↦ Real.exp (-V x)) volume) :
    AEMeasurable V volume :=
  (aemeasurable_of_aemeasurable_exp hV.aemeasurable).neg.congr
    (ae_of_all _ fun x ↦ neg_neg (V x))

/-- When `x ↦ exp (-V x)` is Lebesgue-integrable, the Gibbs partition function `gibbsPartition V`
is strictly positive. -/
theorem gibbsPartition_pos {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Integrable (fun x ↦ Real.exp (-V x)) volume) :
    0 < gibbsPartition V :=
  integral_exp_pos hV

/-- When `x ↦ exp (-V x)` is Lebesgue-integrable, `gibbsPartition V ≠ 0`. -/
theorem gibbsPartition_ne_zero {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Integrable (fun x ↦ Real.exp (-V x)) volume) :
    gibbsPartition V ≠ 0 :=
  (gibbsPartition_pos hV).ne'

/-- When `x ↦ exp (-V x)` is Lebesgue-integrable, `gibbsDensity V x` is strictly positive
everywhere. -/
theorem gibbsDensity_pos {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Integrable (fun x ↦ Real.exp (-V x)) volume) (x : EuclideanSpace ℝ (Fin d)) :
    0 < gibbsDensity V x :=
  div_pos (Real.exp_pos _) (gibbsPartition_pos hV)

/-- The Gibbs density `gibbsDensity V x` is everywhere nonnegative. -/
theorem gibbsDensity_nonneg {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gibbsDensity V x :=
  div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

/-- When `x ↦ exp (-V x)` is Lebesgue-integrable, `gibbsDensity V` is Lebesgue-integrable. -/
theorem integrable_gibbsDensity {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Integrable (fun x ↦ Real.exp (-V x)) volume) :
    Integrable (gibbsDensity V) volume :=
  hV.div_const (gibbsPartition V)

/-- When `x ↦ exp (-V x)` is Lebesgue-integrable, the Gibbs density integrates to `1`. -/
theorem integral_gibbsDensity {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Integrable (fun x ↦ Real.exp (-V x)) volume) :
    ∫ x, gibbsDensity V x ∂volume = 1 := by
  simp_rw [gibbsDensity_def, integral_div, ← gibbsPartition_def]
  exact div_self (gibbsPartition_ne_zero hV)

/-- Logarithm of a Gibbs density: `log (gibbsDensity V x) = -V x - log (gibbsPartition V)`. -/
theorem log_gibbsDensity {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Integrable (fun x ↦ Real.exp (-V x)) volume) (x : EuclideanSpace ℝ (Fin d)) :
    Real.log (gibbsDensity V x) = -V x - Real.log (gibbsPartition V) := by
  rw [gibbsDensity_def, Real.log_div (Real.exp_pos _).ne' (gibbsPartition_ne_zero hV),
    Real.log_exp]

/-- Representation of `gibbsMeasure V` as Lebesgue measure weighted by `gibbsDensity V`. -/
theorem gibbsMeasure_eq_withDensity {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    gibbsMeasure V = volume.withDensity (fun x ↦ ENNReal.ofReal (gibbsDensity V x)) :=
  rfl

/-- When `x ↦ exp (-V x)` is Lebesgue-integrable, `gibbsMeasure V` is a probability measure. -/
theorem isProbabilityMeasure_gibbsMeasure {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Integrable (fun x ↦ Real.exp (-V x)) volume) :
    IsProbabilityMeasure (gibbsMeasure V) :=
  isProbabilityMeasure_tilted hV

/-- Every Gibbs measure is absolutely continuous with respect to Lebesgue measure. -/
theorem gibbsMeasure_absolutelyContinuous_volume {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    gibbsMeasure V ≪ volume :=
  tilted_absolutelyContinuous volume (fun x ↦ -V x)

/-- When `x ↦ exp (-V x)` is Lebesgue-integrable, Lebesgue measure is absolutely continuous with
respect to `gibbsMeasure V`. -/
theorem volume_absolutelyContinuous_gibbsMeasure {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Integrable (fun x ↦ Real.exp (-V x)) volume) :
    volume ≪ gibbsMeasure V :=
  absolutelyContinuous_tilted hV

/-- When `x ↦ exp (-Vstar x)` is Lebesgue-integrable, every Gibbs measure `gibbsMeasure V₀` is
absolutely continuous with respect to `gibbsMeasure Vstar`. -/
theorem gibbsMeasure_absolutelyContinuous_gibbsMeasure {d : ℕ}
    (V₀ : EuclideanSpace ℝ (Fin d) → ℝ) {Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume) :
    gibbsMeasure V₀ ≪ gibbsMeasure Vstar :=
  (gibbsMeasure_absolutelyContinuous_volume V₀).trans
    (volume_absolutelyContinuous_gibbsMeasure hVstar)

/-- Expectation against `gibbsMeasure V` expressed as a Lebesgue integral against `gibbsDensity V`.
-/
theorem integral_gibbsMeasure {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, g x ∂gibbsMeasure V = ∫ x, g x * gibbsDensity V x ∂volume := by
  rw [gibbsMeasure_def, integral_tilted]
  congr with x
  rw [smul_eq_mul, mul_comm, gibbsDensity_def, gibbsPartition_def]

private lemma rnDeriv_gibbsMeasure_volume {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Integrable (fun x ↦ Real.exp (-V x)) volume) :
    (gibbsMeasure V).rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (gibbsDensity V x) := by
  refine (rnDeriv_tilted_left_self (aemeasurable_of_integrable_exp_neg hV).neg).trans ?_
  filter_upwards [Measure.rnDeriv_self volume] with x _; rfl

/-- Almost-everywhere Radon–Nikodym derivative of `gibbsMeasure V₀` with respect to
`gibbsMeasure Vstar`. -/
theorem rnDeriv_gibbsMeasure_ae_eq {d : ℕ} {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume) :
    (gibbsMeasure V₀).rnDeriv (gibbsMeasure Vstar) =ᵐ[gibbsMeasure Vstar]
      fun x ↦ ENNReal.ofReal (gibbsDensity V₀ x / gibbsDensity Vstar x) := by
  have hprob₀ : IsProbabilityMeasure (gibbsMeasure V₀) := isProbabilityMeasure_gibbsMeasure hV₀
  have hprobstar : IsProbabilityMeasure (gibbsMeasure Vstar) :=
    isProbabilityMeasure_gibbsMeasure hVstar
  have hdiv : (gibbsMeasure V₀).rnDeriv (gibbsMeasure Vstar) =ᵐ[volume]
      fun x ↦ (gibbsMeasure V₀).rnDeriv volume x / (gibbsMeasure Vstar).rnDeriv volume x :=
    (volume_absolutelyContinuous_gibbsMeasure hVstar).ae_le
      (Measure.rnDeriv_eq_div (gibbsMeasure_absolutelyContinuous_volume V₀)
        (gibbsMeasure_absolutelyContinuous_volume Vstar))
  refine (gibbsMeasure_absolutelyContinuous_volume Vstar).ae_le ?_
  filter_upwards [hdiv, rnDeriv_gibbsMeasure_volume hV₀,
    rnDeriv_gibbsMeasure_volume hVstar] with x hx hx1 hx2
  rw [hx, hx1, hx2, ENNReal.ofReal_div_of_pos (gibbsDensity_pos hVstar x)]

/-- Explicit potential expansion of `gibbsLogRatio V₀ Vstar`. -/
theorem gibbsLogRatio_eq {d : ℕ} {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume) (x : EuclideanSpace ℝ (Fin d)) :
    gibbsLogRatio V₀ Vstar x =
      Vstar x - V₀ x + Real.log (gibbsPartition Vstar) - Real.log (gibbsPartition V₀) := by
  rw [gibbsLogRatio_def, Real.log_div (gibbsDensity_pos hV₀ x).ne' (gibbsDensity_pos hVstar x).ne',
    log_gibbsDensity hV₀, log_gibbsDensity hVstar]; ring

/-- Almost-everywhere identification of `llr (gibbsMeasure V₀) (gibbsMeasure Vstar)` with
`gibbsLogRatio V₀ Vstar` under `gibbsMeasure Vstar`. -/
theorem llr_gibbsMeasure_ae_eq {d : ℕ} {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume) :
    llr (gibbsMeasure V₀) (gibbsMeasure Vstar) =ᵐ[gibbsMeasure Vstar] gibbsLogRatio V₀ Vstar := by
  filter_upwards [rnDeriv_gibbsMeasure_ae_eq hV₀ hVstar] with x hx
  rw [llr, hx, ENNReal.toReal_ofReal
    (div_pos (gibbsDensity_pos hV₀ x) (gibbsDensity_pos hVstar x)).le, gibbsLogRatio_def]

/-- Almost-everywhere identification of `llr (gibbsMeasure V₀) (gibbsMeasure Vstar)` with
`gibbsLogRatio V₀ Vstar` under `gibbsMeasure V₀`. -/
theorem llr_gibbsMeasure_ae_eq_left {d : ℕ} {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume) :
    llr (gibbsMeasure V₀) (gibbsMeasure Vstar) =ᵐ[gibbsMeasure V₀] gibbsLogRatio V₀ Vstar :=
  (gibbsMeasure_absolutelyContinuous_gibbsMeasure V₀ hVstar).ae_le
    (llr_gibbsMeasure_ae_eq hV₀ hVstar)

/-- Lower boundedness of the density-power ratio `x ↦ gibbsDensity V₀ x / gibbsDensity Vstar x ^ β`,
guarding `ciInf` against totalized default values. -/
theorem bddBelow_range_gibbsDensity_div_rpow {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ} (β : ℝ) :
    BddBelow (Set.range fun x ↦ gibbsDensity V₀ x / gibbsDensity Vstar x ^ β) :=
  ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ div_nonneg (gibbsDensity_nonneg V₀ x)
    (Real.rpow_nonneg (gibbsDensity_nonneg Vstar x) β)⟩

/-- Positivity of the pointwise infimum `⨅ x, gibbsDensity V₀ x / gibbsDensity Vstar x ^ β`
characterized by a uniform positive lower bound `c * gibbsDensity Vstar x ^ β ≤ gibbsDensity V₀ x`.
-/
theorem lt_ciInf_gibbsDensity_div_rpow_iff {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume) (β : ℝ) :
    0 < (⨅ x, gibbsDensity V₀ x / gibbsDensity Vstar x ^ β) ↔
      ∃ c > 0, ∀ x, c * gibbsDensity Vstar x ^ β ≤ gibbsDensity V₀ x := by
  refine ⟨fun hpos ↦ ⟨_, hpos, fun x ↦ (le_div_iff₀
    (Real.rpow_pos_of_pos (gibbsDensity_pos hVstar x) β)).1
    (ciInf_le (bddBelow_range_gibbsDensity_div_rpow β) x)⟩, fun ⟨c, hc, hle⟩ ↦
    lt_of_lt_of_le (half_pos hc) (le_ciInf fun x ↦ (le_div_iff₀
      (Real.rpow_pos_of_pos (gibbsDensity_pos hVstar x) β)).2
      ((mul_le_mul_of_nonneg_right (by linarith)
        (Real.rpow_pos_of_pos (gibbsDensity_pos hVstar x) β).le).trans (hle x)))⟩

/-- Equivalence between a uniform lower bound `c * π(x)^β ≤ ρ₀(x)` (Assumption **(A2)** / **(B)**)
and a uniform lower bound on `β * V_*(x) - V₀(x)`. -/
theorem exists_pos_mul_gibbsDensity_rpow_le_iff_exists_le_sub {d : ℕ}
    {V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₀ : Integrable (fun x ↦ Real.exp (-V₀ x)) volume)
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume) (β : ℝ) :
    (∃ c > 0, ∀ x, c * gibbsDensity Vstar x ^ β ≤ gibbsDensity V₀ x) ↔
      ∃ ξ : ℝ, ∀ x, ξ ≤ β * Vstar x - V₀ x := by
  refine ⟨fun ⟨c, hc, hle⟩ ↦ ⟨Real.log c - β * Real.log (gibbsPartition Vstar) +
    Real.log (gibbsPartition V₀), fun x ↦ ?_⟩, fun ⟨ξ, hle⟩ ↦ ⟨Real.exp (ξ +
      β * Real.log (gibbsPartition Vstar) - Real.log (gibbsPartition V₀)),
    Real.exp_pos _, fun x ↦ ?_⟩⟩
  · have hlog := Real.log_le_log (mul_pos hc (Real.rpow_pos_of_pos (gibbsDensity_pos hVstar x) β))
      (hle x)
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos (gibbsDensity_pos hVstar x) β).ne',
      Real.log_rpow (gibbsDensity_pos hVstar x), log_gibbsDensity hV₀,
      log_gibbsDensity hVstar] at hlog
    linarith
  · rw [← Real.log_le_log_iff (mul_pos (Real.exp_pos _)
        (Real.rpow_pos_of_pos (gibbsDensity_pos hVstar x) β)) (gibbsDensity_pos hV₀ x),
      Real.log_mul (Real.exp_pos _).ne'
        (Real.rpow_pos_of_pos (gibbsDensity_pos hVstar x) β).ne', Real.log_exp,
      Real.log_rpow (gibbsDensity_pos hVstar x), log_gibbsDensity hV₀, log_gibbsDensity hVstar]
    linarith [hle x]

end GibbsMeasures

/-! ### First variation of KL divergence and Rényi / $\chi^2$ density formulas -/

section FirstVariationAndDivergences

/-- First variation $\delta \mathrm{KL}(\cdot \Vert \pi)(\rho)(x) = \log(\rho(x) / \pi(x))$ of
the Kullback–Leibler divergence with target Gibbs potential $V_*$. -/
@[expose]
noncomputable def firstVarKL {d : ℕ} (Vstar ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log (ρ x / gibbsDensity Vstar x)

/-- Definitional unfolding of `firstVarKL`. -/
theorem firstVarKL_def {d : ℕ} (Vstar ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    firstVarKL Vstar ρ x = Real.log (ρ x / gibbsDensity Vstar x) := rfl

/-- Explicit potential form of the first variation of KL divergence:
`firstVarKL Vstar ρ x = log (ρ x) + Vstar x + log (gibbsPartition Vstar)`. -/
theorem firstVarKL_eq_log_add_potential {d : ℕ} {Vstar ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {x : EuclideanSpace ℝ (Fin d)} (hρ : 0 < ρ x) :
    firstVarKL Vstar ρ x = Real.log (ρ x) + Vstar x + Real.log (gibbsPartition Vstar) := by
  rw [firstVarKL_def, Real.log_div hρ.ne' (gibbsDensity_pos hVstar x).ne', log_gibbsDensity hVstar]
  ring

/-- On a Gibbs density `gibbsDensity V₀`, `firstVarKL Vstar (gibbsDensity V₀)` equals
`gibbsLogRatio V₀ Vstar`. -/
@[simp, grind =]
theorem firstVarKL_gibbsDensity {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ) :
    firstVarKL Vstar (gibbsDensity V₀) = gibbsLogRatio V₀ Vstar :=
  rfl

/-- **Remark 1**: the variance under `gibbsMeasure Vstar` of the first variation of KL at
`gibbsDensity V₀` coincides with the variance of `gibbsLogRatio V₀ Vstar`. -/
theorem variance_firstVarKL_gibbsDensity {d : ℕ} (V₀ Vstar : EuclideanSpace ℝ (Fin d) → ℝ) :
    variance (firstVarKL Vstar (gibbsDensity V₀)) (gibbsMeasure Vstar) =
      variance (gibbsLogRatio V₀ Vstar) (gibbsMeasure Vstar) := by
  rw [firstVarKL_gibbsDensity]

private lemma abs_log_one_add_le_of_half_le {t : ℝ} (ht_lo : -1 / 2 ≤ t) (ht_hi : t ≤ 1 / 2) :
    |Real.log (1 + t)| ≤ |Real.log (1 / 2)| + Real.log (3 / 2) := by
  have hle_hi := Real.log_le_log (by linarith : 0 < 1 + t) (by linarith : 1 + t ≤ 3 / 2)
  have hle_lo := Real.log_le_log (by norm_num) (by linarith : 1 / 2 ≤ 1 + t)
  rw [abs_le]
  constructor <;> linarith [neg_abs_le (Real.log (1 / 2)), abs_nonneg (Real.log (1 / 2)),
    Real.log_nonneg (show (1 : ℝ) ≤ 3 / 2 by norm_num)]

private lemma add_mul_mem_Icc_of_mem_ball {d : ℕ} {ρ η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_pos : ∀ x, 0 < ρ x) {C : ℝ} (hC : ∀ x, |η x| ≤ C * ρ x)
    {ε : ℝ} (hε : ε ∈ Metric.ball (0 : ℝ) ((2 * (C + 1))⁻¹))
    (x : EuclideanSpace ℝ (Fin d)) :
    1 / 2 * ρ x ≤ ρ x + ε * η x ∧ ρ x + ε * η x ≤ 3 / 2 * ρ x := by
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC 0)) (hρ_pos 0)
  have hε_abs : |ε| < (2 * (C + 1))⁻¹ := by simpa [Metric.mem_ball, Real.dist_eq] using hε
  have hC_div : C / (2 * (C + 1)) ≤ 1 / 2 :=
    (div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith)
  have hmul : |ε * η x| ≤ 1 / 2 * ρ x := by
    rw [abs_mul]
    exact (mul_le_mul hε_abs.le (hC x) (abs_nonneg _) (inv_nonneg.2 (by positivity))).trans
      ((by ring : (2 * (C + 1))⁻¹ * (C * ρ x) = (C / (2 * (C + 1))) * ρ x).le.trans
        (mul_le_mul_of_nonneg_right hC_div (hρ_pos x).le))
  exact ⟨by linarith [neg_abs_le (ε * η x)], by linarith [le_abs_self (ε * η x)]⟩

private lemma abs_log_add_mul_div_le {d : ℕ} {Vstar ρ η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (hρ_pos : ∀ x, 0 < ρ x) {C : ℝ} (hC : ∀ x, |η x| ≤ C * ρ x)
    {ε : ℝ} (hε : ε ∈ Metric.ball (0 : ℝ) ((2 * (C + 1))⁻¹))
    (x : EuclideanSpace ℝ (Fin d)) :
    |Real.log ((ρ x + ε * η x) / gibbsDensity Vstar x)| ≤
      (|Real.log (1 / 2)| + Real.log (3 / 2)) + |Real.log (ρ x / gibbsDensity Vstar x)| := by
  obtain ⟨hlo, hhi⟩ := add_mul_mem_Icc_of_mem_ball hρ_pos hC hε x
  have hpos : 0 < ρ x + ε * η x := lt_of_lt_of_le (mul_pos (by norm_num) (hρ_pos x)) hlo
  rw [show (ρ x + ε * η x) / gibbsDensity Vstar x =
      ((ρ x + ε * η x) / ρ x) * (ρ x / gibbsDensity Vstar x) by
    field_simp [(hρ_pos x).ne', (gibbsDensity_pos hVstar x).ne'],
    Real.log_mul (div_pos hpos (hρ_pos x)).ne'
      (div_pos (hρ_pos x) (gibbsDensity_pos hVstar x)).ne']
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  rw [show (ρ x + ε * η x) / ρ x = 1 + ((ρ x + ε * η x) / ρ x - 1) by ring]
  exact abs_log_one_add_le_of_half_le
    (by linarith [(le_div_iff₀ (hρ_pos x)).2 hlo]) (by linarith [(div_le_iff₀ (hρ_pos x)).2 hhi])

/-- Directional Gâteaux derivative of the KL density functional at a positive integrable density
`ρ` in the direction of a mean-zero, relatively bounded perturbation `η`. -/
theorem hasDerivAt_integral_mul_log_div_gibbsDensity {d : ℕ}
    {Vstar ρ η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (hρ_pos : ∀ x, 0 < ρ x)
    (hρ_int : Integrable ρ volume)
    (hKL_int : Integrable (fun x ↦ ρ x * Real.log (ρ x / gibbsDensity Vstar x)) volume)
    (hη_int : Integrable η volume)
    (hη_mean : ∫ x, η x ∂volume = 0)
    (hη_bound : ∃ C ≥ 0, ∀ x, |η x| ≤ C * ρ x) :
    HasDerivAt
      (fun ε : ℝ ↦ ∫ x, (ρ x + ε * η x) *
        Real.log ((ρ x + ε * η x) / gibbsDensity Vstar x) ∂volume)
      (∫ x, firstVarKL Vstar ρ x * η x ∂volume) 0 := by
  obtain ⟨C, _, hC⟩ := hη_bound
  set δ : ℝ := (2 * (C + 1))⁻¹
  have hδ : 0 < δ := inv_pos.2 (by positivity)
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun ε x ↦
    (ρ x + ε * η x) * Real.log ((ρ x + ε * η x) / gibbsDensity Vstar x)
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun ε x ↦
    (1 + Real.log ((ρ x + ε * η x) / gibbsDensity Vstar x)) * η x
  have hπ_aem : AEMeasurable (gibbsDensity Vstar) volume :=
    ((aemeasurable_of_integrable_exp_neg hVstar).neg.exp).div_const _
  let K : ℝ := 1 + |Real.log (1 / 2)| + Real.log (3 / 2)
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    K * |η x| + C * |ρ x * Real.log (ρ x / gibbsDensity Vstar x)|
  have hF_meas : ∀ᶠ ε in nhds (0 : ℝ), AEStronglyMeasurable (F ε) volume :=
    Filter.Eventually.of_forall fun ε ↦ ((hρ_int.aemeasurable.add
      (hη_int.aemeasurable.const_mul ε)).mul (((hρ_int.aemeasurable.add
      (hη_int.aemeasurable.const_mul ε)).div hπ_aem).log)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' 0) volume :=
    ((((hρ_int.aemeasurable.add (hη_int.aemeasurable.const_mul 0)).div
      hπ_aem).log).const_add 1).mul hη_int.aemeasurable |>.aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume, ∀ ε ∈ Metric.ball (0 : ℝ) δ, ‖F' ε x‖ ≤ bound x := by
    refine Filter.Eventually.of_forall fun x ε hε ↦ ?_
    have h1' := abs_add_le 1 (Real.log ((ρ x + ε * η x) / gibbsDensity Vstar x))
    rw [abs_one] at h1'
    have h1 : |1 + Real.log ((ρ x + ε * η x) / gibbsDensity Vstar x)| ≤
        K + |Real.log (ρ x / gibbsDensity Vstar x)| := by
      dsimp [K]; linarith [abs_log_add_mul_div_le hVstar hρ_pos hC hε x]
    rw [Real.norm_eq_abs]; dsimp [F', bound]; rw [abs_mul]
    calc |1 + Real.log ((ρ x + ε * η x) / gibbsDensity Vstar x)| * |η x|
        ≤ (K + |Real.log (ρ x / gibbsDensity Vstar x)|) * |η x| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = K * |η x| + |η x| * |Real.log (ρ x / gibbsDensity Vstar x)| := by ring
      _ ≤ K * |η x| + (C * ρ x) * |Real.log (ρ x / gibbsDensity Vstar x)| := by gcongr; exact hC x
      _ = K * |η x| + C * |ρ x * Real.log (ρ x / gibbsDensity Vstar x)| := by
          rw [mul_assoc, ← abs_of_pos (hρ_pos x), ← abs_mul, abs_of_pos (hρ_pos x)]
  have h_diff : ∀ᵐ x ∂volume, ∀ ε ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (fun s ↦ F s x) (F' ε x) ε := by
    refine Filter.Eventually.of_forall fun x ε hε ↦ ?_
    have hpos_eps : 0 < ρ x + ε * η x := lt_of_lt_of_le (mul_pos (by norm_num) (hρ_pos x))
      (add_mul_mem_Icc_of_mem_ball hρ_pos hC hε x).1
    have hlin : HasDerivAt (fun s ↦ ρ x + s * η x) (η x) ε := by
      simpa using ((hasDerivAt_id ε).mul_const (η x)).const_add (ρ x)
    have hlog : HasDerivAt (fun s ↦ Real.log ((ρ x + s * η x) / gibbsDensity Vstar x))
        (η x / (ρ x + ε * η x)) ε := by
      convert (hlin.div_const _).log (div_pos hpos_eps (gibbsDensity_pos hVstar x)).ne' using 1
      field_simp [(gibbsDensity_pos hVstar x).ne', hpos_eps.ne']
    convert hlin.mul hlog using 1
    dsimp [F']; field_simp [hpos_eps.ne']; ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 hδ)
    hF_meas (by simpa [F] using hKL_int) hF'_meas h_bound
    ((hη_int.norm.const_mul K).add (hKL_int.norm.const_mul C)) h_diff
  have hF'_0_eq : ∀ x, F' 0 x = η x + firstVarKL Vstar ρ x * η x := fun x ↦ by
    simp [F', firstVarKL_def]; ring
  have hfirst_int : Integrable (fun x ↦ firstVarKL Vstar ρ x * η x) volume := by
    rw [show (fun x ↦ firstVarKL Vstar ρ x * η x) = fun x ↦ F' 0 x - η x from
      funext fun x ↦ by rw [hF'_0_eq x]; ring]
    exact hmain.1.sub hη_int
  have hint_eq : ∫ x, F' 0 x ∂volume = ∫ x, firstVarKL Vstar ρ x * η x ∂volume := by
    simp_rw [hF'_0_eq]; rw [integral_add hη_int hfirst_int, hη_mean, zero_add]
  simpa [F, hint_eq] using hmain.2

private lemma isProbabilityMeasure_withDensity_ofReal {d : ℕ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_pos : ∀ x, 0 < ρ x) (hρ_int : Integrable ρ volume)
    (hρ_one : ∫ x, ρ x ∂volume = 1) :
    IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hρ_int (ae_of_all _ fun y ↦ (hρ_pos y).le),
    hρ_one, ENNReal.ofReal_one]⟩

private lemma rnDeriv_withDensity_gibbsMeasure_ae_eq_volume {d : ℕ}
    {Vstar ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (hρ_pos : ∀ x, 0 < ρ x) (hρ_int : Integrable ρ volume)
    (hρ_one : ∫ x, ρ x ∂volume = 1) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))).rnDeriv (gibbsMeasure Vstar) =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (ρ x / gibbsDensity Vstar x) := by
  set μ := volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))
  have hμ_prob := isProbabilityMeasure_withDensity_ofReal hρ_pos hρ_int hρ_one
  have hπ_prob := isProbabilityMeasure_gibbsMeasure hVstar
  have hμ_ac : μ ≪ volume := withDensity_absolutelyContinuous _ _
  filter_upwards [(volume_absolutelyContinuous_gibbsMeasure hVstar).ae_le
      (Measure.rnDeriv_eq_div hμ_ac (gibbsMeasure_absolutelyContinuous_volume Vstar)),
    Measure.rnDeriv_withDensity₀ volume hρ_int.aemeasurable.ennreal_ofReal,
    rnDeriv_gibbsMeasure_volume hVstar] with x hx hx1 hx2
  rw [hx, hx1, hx2, ENNReal.ofReal_div_of_pos (gibbsDensity_pos hVstar x)]

/-- **KL divergence density formula**: for a positive probability
density $\rho$ with respect to Lebesgue measure whose log-ratio $\rho \log(\rho / \pi)$ is
integrable, `(klDiv (volume.withDensity (ofReal ∘ ρ)) (gibbsMeasure Vstar)).toReal` equals
`∫ x, ρ x * Real.log (ρ x / gibbsDensity Vstar x) ∂volume`. -/
theorem toReal_klDiv_withDensity_gibbsMeasure {d : ℕ}
    {Vstar ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (hρ_pos : ∀ x, 0 < ρ x)
    (hρ_int : Integrable ρ volume)
    (hρ_one : ∫ x, ρ x ∂volume = 1)
    (hKL_int : Integrable (fun x ↦ ρ x * Real.log (ρ x / gibbsDensity Vstar x)) volume) :
    (klDiv (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) (gibbsMeasure Vstar)).toReal =
      ∫ x, ρ x * Real.log (ρ x / gibbsDensity Vstar x) ∂volume := by
  set μ := volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))
  have hμ_prob := isProbabilityMeasure_withDensity_ofReal hρ_pos hρ_int hρ_one
  have hπ_prob := isProbabilityMeasure_gibbsMeasure hVstar
  have hμ_ac_vol : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hofReal_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (ρ x)) volume :=
    hρ_int.aemeasurable.ennreal_ofReal
  have hllr_ae : llr μ (gibbsMeasure Vstar) =ᵐ[μ]
      fun x ↦ Real.log (ρ x / gibbsDensity Vstar x) := by
    filter_upwards [hμ_ac_vol.ae_le
      (rnDeriv_withDensity_gibbsMeasure_ae_eq_volume hVstar hρ_pos hρ_int hρ_one)] with x hx
    rw [llr, hx, ENNReal.toReal_ofReal (div_pos (hρ_pos x) (gibbsDensity_pos hVstar x)).le]
  have hllr_int : Integrable (llr μ (gibbsMeasure Vstar)) μ := by
    rw [integrable_congr hllr_ae, integrable_withDensity_iff_integrable_smul₀' hofReal_aem
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact hKL_int.congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hρ_pos x).le])
  rw [InformationTheory.toReal_klDiv (hμ_ac_vol.trans (volume_absolutelyContinuous_gibbsMeasure
      hVstar)) hllr_int, probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_congr_ae hllr_ae, integral_withDensity_eq_integral_toReal_smul₀ hofReal_aem
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hρ_pos x).le])

private lemma integrable_add_mul_log_div_gibbsDensity {d : ℕ}
    {Vstar ρ η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (hρ_pos : ∀ x, 0 < ρ x) (hρ_int : Integrable ρ volume)
    (hKL_int : Integrable (fun x ↦ ρ x * Real.log (ρ x / gibbsDensity Vstar x)) volume)
    (hη_int : Integrable η volume) {C : ℝ} (hC : ∀ x, |η x| ≤ C * ρ x)
    {ε : ℝ} (hε : ε ∈ Metric.ball (0 : ℝ) ((2 * (C + 1))⁻¹)) :
    Integrable (fun x ↦ (ρ x + ε * η x) *
      Real.log ((ρ x + ε * η x) / gibbsDensity Vstar x)) volume := by
  have hπ_aem : AEMeasurable (gibbsDensity Vstar) volume :=
    ((aemeasurable_of_integrable_exp_neg hVstar).neg.exp).div_const _
  have ha_aem : AEMeasurable (fun x ↦ ρ x + ε * η x) volume :=
    hρ_int.aemeasurable.add (hη_int.aemeasurable.const_mul ε)
  set L : ℝ := |Real.log (1 / 2)| + Real.log (3 / 2)
  refine ((hρ_int.const_mul (3 / 2 * L)).add (hKL_int.norm.const_mul (3 / 2))).mono
    (ha_aem.mul (ha_aem.div hπ_aem).log).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  obtain ⟨hlo, hhi⟩ := add_mul_mem_Icc_of_mem_ball hρ_pos hC hε x
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_pos (lt_of_lt_of_le (mul_pos (by norm_num) (hρ_pos x)) hlo)]
  refine (mul_le_mul hhi (abs_log_add_mul_div_le hVstar hρ_pos hC hε x) (abs_nonneg _)
    (mul_pos (by norm_num) (hρ_pos x)).le).trans ?_
  rw [show (3 / 2 * ρ x) * (L + |Real.log (ρ x / gibbsDensity Vstar x)|) =
      (3 / 2 * L) * ρ x + 3 / 2 * ‖ρ x * Real.log (ρ x / gibbsDensity Vstar x)‖ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hρ_pos x)]; ring]
  exact Real.le_norm_self _

/-- **First variation of KL divergence**: directional Gâteaux
derivative of `ε ↦ (klDiv (volume.withDensity (ofReal ∘ (ρ + ε * η))) (gibbsMeasure Vstar)).toReal`
at `ε = 0` along a mean-zero, relatively bounded perturbation `η`. -/
theorem hasDerivAt_toReal_klDiv_add_mul {d : ℕ}
    {Vstar ρ η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (hρ_pos : ∀ x, 0 < ρ x)
    (hρ_int : Integrable ρ volume)
    (hρ_one : ∫ x, ρ x ∂volume = 1)
    (hKL_int : Integrable (fun x ↦ ρ x * Real.log (ρ x / gibbsDensity Vstar x)) volume)
    (hη_int : Integrable η volume)
    (hη_mean : ∫ x, η x ∂volume = 0)
    (hη_bound : ∃ C ≥ 0, ∀ x, |η x| ≤ C * ρ x) :
    HasDerivAt
      (fun ε : ℝ ↦ (klDiv (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x + ε * η x)))
        (gibbsMeasure Vstar)).toReal)
      (∫ x, firstVarKL Vstar ρ x * η x ∂volume) 0 := by
  obtain ⟨C, hC_nonneg, hC⟩ := hη_bound
  refine (hasDerivAt_integral_mul_log_div_gibbsDensity
    hVstar hρ_pos hρ_int hKL_int hη_int hη_mean ⟨C, hC_nonneg, hC⟩).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < (2 * (C + 1))⁻¹)] with ε hε
  refine toReal_klDiv_withDensity_gibbsMeasure hVstar
    (fun x ↦ lt_of_lt_of_le (mul_pos (by norm_num) (hρ_pos x))
      (add_mul_mem_Icc_of_mem_ball hρ_pos hC hε x).1)
    (hρ_int.add (hη_int.const_mul ε)) ?_
    (integrable_add_mul_log_div_gibbsDensity hVstar hρ_pos hρ_int hKL_int hη_int hC hε)
  simp [integral_add hρ_int (hη_int.const_mul ε), integral_const_mul, hρ_one, hη_mean]

private lemma chiSqDiv_ne_top_of_memLp {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure ν] (hμν : μ ≪ ν) (hmem : MemLp (fun x ↦ (μ.rnDeriv ν x).toReal) 2 ν) :
    chiSqDiv μ ν ≠ ∞ := by
  have hint : Integrable (fun x ↦ ((μ.rnDeriv ν x).toReal - 1) ^ 2) ν :=
    (hmem.sub (memLp_const 1)).integrable_sq
  rw [chiSqDiv_of_ac hμν,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_ne_top

/-- **$\chi^2$-divergence as variance of the Radon–Nikodym derivative**: for probability measures
`μ ≪ ν` with square-integrable density `x ↦ (μ.rnDeriv ν x).toReal` in `L²(ν)`,
`(chiSqDiv μ ν).toReal = variance (fun x ↦ (μ.rnDeriv ν x).toReal) ν`. -/
theorem toReal_chiSqDiv_eq_variance_rnDeriv {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : μ ≪ ν) (hmem : MemLp (fun x ↦ (μ.rnDeriv ν x).toReal) 2 ν) :
    (chiSqDiv μ ν).toReal = variance (fun x ↦ (μ.rnDeriv ν x).toReal) ν :=
  (variance_rnDeriv_eq_toReal_chiSqDiv (chiSqDiv_ne_top_of_memLp hμν hmem)).symm

/-- Second-moment representation of $\chi^2$-divergence for probability measures `μ ≪ ν` with
square-integrable Radon–Nikodym derivative:
`(chiSqDiv μ ν).toReal = ∫ x, (μ.rnDeriv ν x).toReal ^ 2 ∂ν - 1`. -/
theorem toReal_chiSqDiv_eq_integral_sq_rnDeriv_sub_one {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : μ ≪ ν) (hmem : MemLp (fun x ↦ (μ.rnDeriv ν x).toReal) 2 ν) :
    (chiSqDiv μ ν).toReal = ∫ x, (μ.rnDeriv ν x).toReal ^ 2 ∂ν - 1 := by
  rw [toReal_chiSqDiv_eq_variance_rnDeriv hμν hmem, variance_eq_sub hmem,
    Measure.integral_toReal_rnDeriv hμν, probReal_univ, one_pow]; rfl

/-- Connection between order-$2$ Rényi divergence `renyiDiv 2 μ ν` and the variance of the
Radon–Nikodym derivative (Section 2.1):
`renyiDiv 2 μ ν = ENNReal.ofReal (Real.log (variance (fun x ↦ (μ.rnDeriv ν x).toReal) ν + 1))`. -/
theorem renyiDiv_two_eq_ofReal_log_variance_add_one {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : μ ≪ ν) (hmem : MemLp (fun x ↦ (μ.rnDeriv ν x).toReal) 2 ν) :
    renyiDiv 2 μ ν =
      ENNReal.ofReal (Real.log (variance (fun x ↦ (μ.rnDeriv ν x).toReal) ν + 1)) := by
  have hχ_eq : chiSqDiv μ ν = ENNReal.ofReal (variance (fun x ↦ (μ.rnDeriv ν x).toReal) ν) := by
    rw [← toReal_chiSqDiv_eq_variance_rnDeriv hμν hmem,
      ENNReal.ofReal_toReal (chiSqDiv_ne_top_of_memLp hμν hmem)]
  rw [renyiDiv_two, hχ_eq, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (variance_nonneg _ _) zero_le_one, ENNReal.log_ofReal_of_pos
      (add_pos_of_nonneg_of_pos (variance_nonneg _ _) zero_lt_one), EReal.real_coe_toENNReal]

/-- Real-valued order-$2$ Rényi divergence in terms of the Radon–Nikodym variance:
`(renyiDiv 2 μ ν).toReal = Real.log (variance (fun x ↦ (μ.rnDeriv ν x).toReal) ν + 1)`. -/
theorem toReal_renyiDiv_two_eq_log_variance_add_one {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : μ ≪ ν) (hmem : MemLp (fun x ↦ (μ.rnDeriv ν x).toReal) 2 ν) :
    (renyiDiv 2 μ ν).toReal = Real.log (variance (fun x ↦ (μ.rnDeriv ν x).toReal) ν + 1) := by
  rw [renyiDiv_two_eq_ofReal_log_variance_add_one hμν hmem, ENNReal.toReal_ofReal]
  exact Real.log_nonneg (by linarith [variance_nonneg (fun x ↦ (μ.rnDeriv ν x).toReal) ν])

private lemma toReal_rnDeriv_withDensity_gibbsMeasure_ae_eq {d : ℕ}
    {Vstar ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (hρ_pos : ∀ x, 0 < ρ x)
    (hρ_int : Integrable ρ volume)
    (hρ_one : ∫ x, ρ x ∂volume = 1) :
    (fun x ↦ ((volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))).rnDeriv
        (gibbsMeasure Vstar) x).toReal) =ᵐ[gibbsMeasure Vstar]
      fun x ↦ ρ x / gibbsDensity Vstar x := by
  filter_upwards [(gibbsMeasure_absolutelyContinuous_volume Vstar).ae_le
    (rnDeriv_withDensity_gibbsMeasure_ae_eq_volume hVstar hρ_pos hρ_int hρ_one)] with x hx
  rw [hx, ENNReal.toReal_ofReal (div_pos (hρ_pos x) (gibbsDensity_pos hVstar x)).le]

private lemma withDensity_absolutelyContinuous_gibbsMeasure {d : ℕ}
    {Vstar ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) ≪ gibbsMeasure Vstar :=
  (withDensity_absolutelyContinuous _ _).trans (volume_absolutelyContinuous_gibbsMeasure hVstar)

/-- **$\chi^2$-divergence of a density as variance (`main.tex:162-165`)**: for a positive
probability density $\rho$ with respect to Lebesgue measure such that $\rho / \pi \in L^2(\pi)$
($\pi = \mathrm{gibbsMeasure}\;V_*$),
`(chiSqDiv (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) (gibbsMeasure Vstar)).toReal`
equals `variance (fun x ↦ ρ x / gibbsDensity Vstar x) (gibbsMeasure Vstar)`. -/
theorem toReal_chiSqDiv_withDensity_gibbsMeasure {d : ℕ}
    {Vstar ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (hρ_pos : ∀ x, 0 < ρ x)
    (hρ_int : Integrable ρ volume)
    (hρ_one : ∫ x, ρ x ∂volume = 1)
    (hmem : MemLp (fun x ↦ ρ x / gibbsDensity Vstar x) 2 (gibbsMeasure Vstar)) :
    (chiSqDiv (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) (gibbsMeasure Vstar)).toReal =
      variance (fun x ↦ ρ x / gibbsDensity Vstar x) (gibbsMeasure Vstar) := by
  have _ := isProbabilityMeasure_withDensity_ofReal hρ_pos hρ_int hρ_one
  have _ := isProbabilityMeasure_gibbsMeasure hVstar
  have hrn := toReal_rnDeriv_withDensity_gibbsMeasure_ae_eq hVstar hρ_pos hρ_int hρ_one
  exact (toReal_chiSqDiv_eq_variance_rnDeriv
    (withDensity_absolutelyContinuous_gibbsMeasure hVstar)
    (hmem.ae_eq hrn.symm)).trans (variance_congr hrn)

/-- **Second-moment formula for $\chi^2$-divergence of a density (`main.tex:162-165`)**: for a
positive probability density $\rho$ with respect to Lebesgue measure such that
$\rho / \pi \in L^2(\pi)$ ($\pi = \mathrm{gibbsMeasure}\;V_*$),
`(chiSqDiv (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) (gibbsMeasure Vstar)).toReal`
equals `∫ x, (ρ x / gibbsDensity Vstar x) ^ 2 ∂gibbsMeasure Vstar - 1`. -/
theorem toReal_chiSqDiv_withDensity_gibbsMeasure_eq_integral_sq_sub_one {d : ℕ}
    {Vstar ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (hρ_pos : ∀ x, 0 < ρ x)
    (hρ_int : Integrable ρ volume)
    (hρ_one : ∫ x, ρ x ∂volume = 1)
    (hmem : MemLp (fun x ↦ ρ x / gibbsDensity Vstar x) 2 (gibbsMeasure Vstar)) :
    (chiSqDiv (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) (gibbsMeasure Vstar)).toReal =
      ∫ x, (ρ x / gibbsDensity Vstar x) ^ 2 ∂gibbsMeasure Vstar - 1 := by
  have _ := isProbabilityMeasure_gibbsMeasure hVstar
  have hint_one : ∫ x, ρ x / gibbsDensity Vstar x ∂gibbsMeasure Vstar = 1 := by
    rw [integral_gibbsMeasure]
    simpa [div_mul_cancel₀ _ (gibbsDensity_pos hVstar _).ne'] using hρ_one
  rw [toReal_chiSqDiv_withDensity_gibbsMeasure hVstar hρ_pos hρ_int hρ_one hmem,
    variance_eq_sub hmem, hint_one, one_pow]; rfl

/-- **Order-$2$ Rényi divergence of a density in terms of variance (`main.tex:162-165`)**: for a
positive probability density $\rho$ with respect to Lebesgue measure such that
$\rho / \pi \in L^2(\pi)$ ($\pi = \mathrm{gibbsMeasure}\;V_*$),
`(renyiDiv 2 (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) (gibbsMeasure Vstar)).toReal`
equals `Real.log (variance (fun x ↦ ρ x / gibbsDensity Vstar x) (gibbsMeasure Vstar) + 1)`. -/
theorem toReal_renyiDiv_two_withDensity_gibbsMeasure {d : ℕ}
    {Vstar ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (hρ_pos : ∀ x, 0 < ρ x)
    (hρ_int : Integrable ρ volume)
    (hρ_one : ∫ x, ρ x ∂volume = 1)
    (hmem : MemLp (fun x ↦ ρ x / gibbsDensity Vstar x) 2 (gibbsMeasure Vstar)) :
    (renyiDiv 2 (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) (gibbsMeasure Vstar)).toReal =
      Real.log (variance (fun x ↦ ρ x / gibbsDensity Vstar x) (gibbsMeasure Vstar) + 1) := by
  have _ := isProbabilityMeasure_withDensity_ofReal hρ_pos hρ_int hρ_one
  have _ := isProbabilityMeasure_gibbsMeasure hVstar
  have hrn := toReal_rnDeriv_withDensity_gibbsMeasure_ae_eq hVstar hρ_pos hρ_int hρ_one
  rw [toReal_renyiDiv_two_eq_log_variance_add_one
      (withDensity_absolutelyContinuous_gibbsMeasure hVstar) (hmem.ae_eq hrn.symm),
    variance_congr hrn]

/-- **Integral formula for $q$-Rényi divergence**: for $q > 1$ and a
probability density $\rho > 0$ whose ratio $(\rho / \pi)^q$ is integrable under
$\pi = \mathrm{gibbsMeasure}\;V_*$, `(renyiDiv (ENNReal.ofReal q) μ pi).toReal` for
$\mu = \mathrm{volume.withDensity}(\mathrm{ofReal} \circ \rho)$ equals
`(1 / (q - 1)) * Real.log (∫ x, (ρ x / gibbsDensity Vstar x) ^ q ∂gibbsMeasure Vstar)`. -/
theorem toReal_renyiDiv_withDensity_gibbsMeasure {d : ℕ}
    {Vstar ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    {q : ℝ} (hq : 1 < q)
    (hρ_pos : ∀ x, 0 < ρ x)
    (hρ_int : Integrable ρ volume)
    (hρ_one : ∫ x, ρ x ∂volume = 1)
    (hq_int : Integrable (fun x ↦ (ρ x / gibbsDensity Vstar x) ^ q) (gibbsMeasure Vstar)) :
    (renyiDiv (ENNReal.ofReal q)
        (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) (gibbsMeasure Vstar)).toReal =
      1 / (q - 1) * Real.log (∫ x, (ρ x / gibbsDensity Vstar x) ^ q ∂gibbsMeasure Vstar) := by
  set μ := volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))
  set pi := gibbsMeasure Vstar
  have hμ_prob := isProbabilityMeasure_withDensity_ofReal hρ_pos hρ_int hρ_one
  have hπ_prob := isProbabilityMeasure_gibbsMeasure hVstar
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hnonneg : ∀ x, 0 ≤ (ρ x / gibbsDensity Vstar x) ^ q := fun x ↦
    Real.rpow_nonneg (div_pos (hρ_pos x) (gibbsDensity_pos hVstar x)).le q
  have hhell : hellingerIntegral q μ pi =
      ENNReal.ofReal (∫ x, (ρ x / gibbsDensity Vstar x) ^ q ∂pi) := by
    have hrn_ae : μ.rnDeriv pi =ᵐ[pi] fun x ↦ ENNReal.ofReal (ρ x / gibbsDensity Vstar x) :=
      (gibbsMeasure_absolutelyContinuous_volume Vstar).ae_le
        (rnDeriv_withDensity_gibbsMeasure_ae_eq_volume hVstar hρ_pos hρ_int hρ_one)
    rw [hellingerIntegral_of_pos_of_ac hq_pos ((withDensity_absolutelyContinuous _ _).trans
        (volume_absolutelyContinuous_gibbsMeasure hVstar)),
      ofReal_integral_eq_lintegral_ofReal hq_int (ae_of_all _ hnonneg)]
    exact lintegral_congr_ae (hrn_ae.mono fun x hx ↦ by
      dsimp only [μ, pi] at hx
      dsimp only
      rw [hx, ENNReal.ofReal_rpow_of_nonneg
        (div_pos (hρ_pos x) (gibbsDensity_pos hVstar x)).le hq_pos.le])
  have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (∫ x, (ρ x / gibbsDensity Vstar x) ^ q ∂pi) :=
    hhell ▸ one_le_hellingerIntegral hq
  have hI_ge_one : 1 ≤ ∫ x, (ρ x / gibbsDensity Vstar x) ^ q ∂pi := by
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (integral_nonneg hnonneg)] at h1_le
  rw [renyiDiv_ofReal hq_pos hq.ne', hhell,
    ENNReal.log_ofReal_of_pos (zero_lt_one.trans_le hI_ge_one), ← EReal.coe_mul,
    EReal.real_coe_toENNReal, ENNReal.toReal_ofReal
      (mul_nonneg (inv_nonneg.2 (sub_pos.2 hq).le) (Real.log_nonneg hI_ge_one)), one_div]

private lemma rpow_le_one_add_rpow {a r q₀ : ℝ} (ha : 0 ≤ a) (hr0 : 0 ≤ r) (hrq : r ≤ q₀) :
    a ^ r ≤ 1 + a ^ q₀ := by
  rcases le_total a 1 with ha1 | ha1
  · exact (Real.rpow_le_one ha ha1 hr0).trans (le_add_of_nonneg_right (Real.rpow_nonneg ha q₀))
  · exact (Real.rpow_le_rpow_of_exponent_le ha1 hrq).trans (le_add_of_nonneg_left zero_le_one)

private lemma abs_log_mul_rpow_le {a q η q₀ : ℝ} (ha : 0 < a) (hη : 0 < η)
    (hlo : 0 ≤ q - η) (hhi : q + η ≤ q₀) :
    |Real.log a * a ^ q| ≤ (2 / η) * (1 + a ^ q₀) := by
  have hexp : |η * Real.log a| ≤ a ^ η + a ^ (-η) := by
    rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos ha, mul_comm _ η, mul_comm _ (-η), abs_le]
    have h1 := Real.add_one_le_exp (η * Real.log a)
    have h2 := Real.add_one_le_exp (-η * Real.log a)
    constructor <;> linarith [Real.exp_pos (η * Real.log a), Real.exp_pos (-η * Real.log a)]
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ha q),
    ← inv_mul_cancel_left₀ hη.ne' (Real.log a), abs_mul, abs_inv, abs_of_pos hη]
  calc η⁻¹ * |η * Real.log a| * a ^ q
      ≤ η⁻¹ * (a ^ η + a ^ (-η)) * a ^ q := by gcongr
    _ = η⁻¹ * (a ^ (q + η) + a ^ (q - η)) := by
        rw [sub_eq_add_neg, Real.rpow_add ha q η, Real.rpow_add ha q (-η)]; ring
    _ ≤ η⁻¹ * ((1 + a ^ q₀) + (1 + a ^ q₀)) := by
        gcongr <;> exact rpow_le_one_add_rpow ha.le (by linarith) (by linarith)
    _ = (2 / η) * (1 + a ^ q₀) := by ring

/-- **Limit of $q$-Rényi divergence as $q \to 1^+$**: for a positive
probability density $\rho$ with $\rho \log(\rho / \pi) \in L^1(\mathrm{Leb})$ and
$(\rho / \pi)^{q_0} \in L^1(\pi)$ ($\pi = \mathrm{gibbsMeasure}\;V_*$, $q_0 > 1$),
`(renyiDiv (ENNReal.ofReal q) μ pi).toReal` tends to `(klDiv μ pi).toReal` as `q → 1⁺`. -/
theorem tendsto_toReal_renyiDiv_withDensity_gibbsMeasure_nhdsWithin_one {d : ℕ}
    {Vstar ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hVstar : Integrable (fun x ↦ Real.exp (-Vstar x)) volume)
    (hρ_pos : ∀ x, 0 < ρ x)
    (hρ_int : Integrable ρ volume)
    (hρ_one : ∫ x, ρ x ∂volume = 1)
    (hKL_int : Integrable (fun x ↦ ρ x * Real.log (ρ x / gibbsDensity Vstar x)) volume)
    {q₀ : ℝ} (hq₀ : 1 < q₀)
    (hq₀_int : Integrable (fun x ↦ (ρ x / gibbsDensity Vstar x) ^ q₀) (gibbsMeasure Vstar)) :
    Tendsto
      (fun q : ℝ ↦
        (renyiDiv (ENNReal.ofReal q)
          (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) (gibbsMeasure Vstar)).toReal)
      (𝓝[>] (1 : ℝ))
      (𝓝 (klDiv (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
        (gibbsMeasure Vstar)).toReal) := by
  set pi := gibbsMeasure Vstar
  set u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ρ x / gibbsDensity Vstar x
  set f : ℝ → ℝ := fun q ↦ ∫ x, u x ^ q ∂pi
  have hπ_prob := isProbabilityMeasure_gibbsMeasure hVstar
  have hu_pos : ∀ x, 0 < u x := fun x ↦ div_pos (hρ_pos x) (gibbsDensity_pos hVstar x)
  have hπ_aem : AEMeasurable (gibbsDensity Vstar) volume :=
    ((aemeasurable_of_integrable_exp_neg hVstar).neg.exp).div_const _
  have hu_aem : AEMeasurable u pi :=
    (hρ_int.aemeasurable.div hπ_aem).mono_ac (gibbsMeasure_absolutelyContinuous_volume Vstar)
  set η : ℝ := min ((q₀ - 1) / 4) (1 / 4)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hu1_int : Integrable (fun x ↦ u x ^ (1 : ℝ)) pi := by
    rw [show (fun x ↦ u x ^ (1 : ℝ)) = u from funext fun x ↦ Real.rpow_one (u x),
      show pi = gibbsMeasure Vstar from rfl, gibbsMeasure_eq_withDensity Vstar,
      integrable_withDensity_iff_integrable_smul₀' hπ_aem.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact hρ_int.congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (gibbsDensity_nonneg Vstar x),
        mul_div_cancel₀ _ (gibbsDensity_pos hVstar x).ne'])
  have hbound_int : Integrable (fun x ↦ (2 / η) * (1 + u x ^ q₀)) pi :=
    ((integrable_const (1 : ℝ)).add hq₀_int).const_mul (2 / η)
  have h_bound : ∀ᵐ x ∂pi, ∀ q ∈ Metric.ball (1 : ℝ) η,
      ‖Real.log (u x) * u x ^ q‖ ≤ (2 / η) * (1 + u x ^ q₀) :=
    Filter.Eventually.of_forall fun x q hq ↦ (Real.norm_eq_abs _).le.trans
      (abs_log_mul_rpow_le (hu_pos x) hη
        (by linarith [neg_abs_le (q - 1), Real.dist_eq q 1 ▸ Metric.mem_ball.1 hq,
          min_le_right ((q₀ - 1) / 4) (1 / 4)])
        (by linarith [le_abs_self (q - 1), Real.dist_eq q 1 ▸ Metric.mem_ball.1 hq,
          min_le_left ((q₀ - 1) / 4) (1 / 4)]))
  have h_diff : ∀ᵐ x ∂pi, ∀ q ∈ Metric.ball (1 : ℝ) η,
      HasDerivAt (fun s ↦ u x ^ s) (Real.log (u x) * u x ^ q) q :=
    Filter.Eventually.of_forall fun x q _ ↦ by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (Real.log (u x) * s))
          (Real.exp (Real.log (u x) * q) * (Real.log (u x) * 1)) q :=
        ((hasDerivAt_id q).const_mul (Real.log (u x))).exp
      rw [← Real.rpow_def_of_pos (hu_pos x) q, mul_one, mul_comm] at hexp
      exact hexp.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ Real.rpow_def_of_pos (hu_pos x) s)
  have hf_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 1 hη)
    (Filter.Eventually.of_forall fun q ↦ (hu_aem.pow_const q).aestronglyMeasurable) hu1_int
    (hu_aem.log.mul (hu_aem.pow_const 1)).aestronglyMeasurable h_bound hbound_int h_diff).2
  have hf_one : f 1 = 1 := by
    dsimp [f, pi]; simp_rw [Real.rpow_one, integral_gibbsMeasure]
    rw [show (fun x ↦ u x * gibbsDensity Vstar x) = ρ from
      funext fun x ↦ div_mul_cancel₀ (ρ x) (gibbsDensity_pos hVstar x).ne', hρ_one]
  have hf'_one : ∫ x, Real.log (u x) * u x ^ (1 : ℝ) ∂pi =
      (klDiv (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
        (gibbsMeasure Vstar)).toReal := by
    dsimp [pi]; simp_rw [Real.rpow_one, integral_gibbsMeasure]
    rw [show (fun x ↦ Real.log (u x) * u x * gibbsDensity Vstar x) =
        fun x ↦ ρ x * Real.log (ρ x / gibbsDensity Vstar x) from by
      ext x; dsimp [u]; rw [mul_assoc, div_mul_cancel₀ (ρ x) (gibbsDensity_pos hVstar x).ne',
        mul_comm], ← toReal_klDiv_withDensity_gibbsMeasure hVstar hρ_pos hρ_int hρ_one hKL_int]
  have hlogf_deriv : HasDerivAt (fun q : ℝ ↦ Real.log (f q))
      (klDiv (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
        (gibbsMeasure Vstar)).toReal 1 := by
    rw [hf'_one] at hf_deriv
    simpa [Function.comp_def, hf_one] using
      (Real.hasDerivAt_log (x := f 1) (by rw [hf_one]; exact one_ne_zero)).comp 1 hf_deriv
  refine (hasDerivAt_iff_tendsto_slope_left_right.1 hlogf_deriv).2.congr' ?_
  filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hq₀))]
    with q ⟨hq1, hqq₀⟩
  have hq_int : Integrable (fun x ↦ u x ^ q) pi :=
    hbound_int.mono (hu_aem.pow_const q).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hu_pos x) q)]
        exact (rpow_le_one_add_rpow (hu_pos x).le (zero_le_one.trans hq1.le) hqq₀.le).trans
          ((le_mul_of_one_le_left (add_nonneg zero_le_one (Real.rpow_nonneg (hu_pos x).le q₀))
            ((le_div_iff₀ hη).2 (by linarith [min_le_right ((q₀ - 1) / 4) (1 / 4)]))).trans
            (Real.le_norm_self _)))
  rw [toReal_renyiDiv_withDensity_gibbsMeasure hVstar hq1 hρ_pos hρ_int hρ_one hq_int,
    slope_def_field, hf_one, Real.log_one, sub_zero, one_div]; ring

end FirstVariationAndDivergences

end Papers.arxiv_2302_12229
