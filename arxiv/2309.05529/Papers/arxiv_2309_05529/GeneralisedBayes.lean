module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cassandra Bird, Daniel Williamson, Sabina
   Leonelli, "On the meaning of uncertainty for ethical AI: philosophy and practice",
   arXiv:2309.05529 (v1), https://arxiv.org/abs/2309.05529v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.Analysis.Convex.Jensen

/-!
# Generalised Bayesian Inference and Model Synthesis

Formalization of the $\mathcal{M}$-open variational Bayesian inference and model synthesis
foundations from Bird, Williamson, and Leonelli, *"On the meaning of uncertainty for ethical AI:
philosophy and practice"* (`arXiv:2309.05529v1`). All results in this module are proved under
standard Lean axioms.

## Main declarations

* **Generalised Bayesian Inference**:
  * `Papers.arxiv_2309_05529.gbiObjective`: the variational objective
    $\mathbb{E}_q[\sum_{i=1}^n \ell(\theta, x_i)] + \mathrm{KLD}(q \parallel \pi)$.
  * `Papers.arxiv_2309_05529.gibbsPosterior`: the Gibbs posterior measure
    $q^*(d\theta) \propto \exp(-\sum_{i=1}^n \ell(\theta, x_i))\,\pi(d\theta)$.
  * `Papers.arxiv_2309_05529.gbiObjective_eq_add_klDiv`,
    `Papers.arxiv_2309_05529.gbiObjective_gibbsPosterior_le`,
    `Papers.arxiv_2309_05529.gbiObjective_gibbsPosterior_lt`,
    `Papers.arxiv_2309_05529.gbiObjective_eq_gibbsPosterior_iff`: exact Gibbs variational
    decomposition, global optimality, strict optimality, and uniqueness of `gibbsPosterior`.
  * `Papers.arxiv_2309_05529.exp_neg_sum_neg_log`,
    `Papers.arxiv_2309_05529.gibbsPosterior_neg_log_eq_withDensity`,
    `Papers.arxiv_2309_05529.neg_integral_log_mul_eq_scoringDivergence_sub`,
    `Papers.arxiv_2309_05529.neg_integral_log_mul_eq_klDiv_sub`,
    `Papers.arxiv_2309_05529.klDiv_withDensity_le_iff_neg_integral_log_mul_le`: negative
    log-likelihood specialization recovering product-likelihood Bayes' rule and equivalence of
    expected negative log-likelihood minimization with Kullback–Leibler divergence minimization
    from the data-generating distribution.
  * `Papers.arxiv_2309_05529.scoringDivergence`,
    `Papers.arxiv_2309_05529.scoringDivergence_self`,
    `Papers.arxiv_2309_05529.scoringDivergence_eq_integral_sub`,
    `Papers.arxiv_2309_05529.scoringDivergence_log_eq_klDiv`: divergence induced by a scoring
    rule and its specialization to the logarithmic score recovering Kullback–Leibler divergence.
  * `Papers.arxiv_2309_05529.betaDivergence`, `Papers.arxiv_2309_05529.betaLoss`,
    `Papers.arxiv_2309_05529.betaDivergence_self`,
    `Papers.arxiv_2309_05529.betaDivergence_eq_integral`,
    `Papers.arxiv_2309_05529.integral_mul_betaLoss_eq_betaDivergence_sub`,
    `Papers.arxiv_2309_05529.betaDivergence_le_iff_integral_mul_betaLoss_le`,
    `Papers.arxiv_2309_05529.integral_betaLoss_eq_betaDivergence_sub`: the $\beta$-divergence,
    its associated $\beta$-loss, and equivalence of expected $\beta$-loss minimization with
    $\beta$-divergence minimization.
  * `Papers.arxiv_2309_05529.exists_bool_strict_gibbsPosterior_optimality`: concrete
    probability-space witness exhibiting strict Gibbs posterior optimality for a two-model
    Bernoulli family.
* **Model Synthesis**:
  * `Papers.arxiv_2309_05529.linearPoolDensity`,
    `Papers.arxiv_2309_05529.linearPoolDensity_nonneg`,
    `Papers.arxiv_2309_05529.integral_linearPoolDensity`,
    `Papers.arxiv_2309_05529.integral_linearPoolDensity_eq_one`: finite linear pool mixture
    predictive densities and probability normalization.
  * `Papers.arxiv_2309_05529.bmaWeight`,
    `Papers.arxiv_2309_05529.bmaWeight_nonneg`,
    `Papers.arxiv_2309_05529.bmaWeight_le_one`,
    `Papers.arxiv_2309_05529.sum_bmaWeight_eq_one`,
    `Papers.arxiv_2309_05529.linearPoolDensity_bmaWeight_eq_div`,
    `Papers.arxiv_2309_05529.integral_linearPoolDensity_bmaWeight_eq_one`: Bayesian Model
    Averaging posterior model weights, simplex coherence, joint-conditional mixture identity,
    and predictive density normalization.
  * `Papers.arxiv_2309_05529.convexOn_scoringDivergence`,
    `Papers.arxiv_2309_05529.scoringDivergence_linearPoolDensity_convex`: convexity of scoring
    divergences in the candidate density and Jensen inequality for linear pools under concave
    scoring rules.

## Source correspondence

* Section 2.1, `\eqref{GBI}` (`MainText.tex`, lines 125–132, 146–147): `gbiObjective`,
  `gibbsPosterior`, `gbiObjective_gibbsPosterior_eq`, `gbiObjective_eq_add_klDiv`,
  `gbiObjective_gibbsPosterior_le`, `gbiObjective_gibbsPosterior_lt`,
  `gbiObjective_eq_gibbsPosterior_iff`, and `exists_bool_strict_gibbsPosterior_optimality`.
* Section 2.1, negative log-likelihood Bayes' rule and KLD to the DGP (`MainText.tex`,
  lines 133–136): `exp_neg_sum_neg_log`, `gibbsPosterior_neg_log_eq_withDensity`,
  `isProbabilityMeasure_gibbsPosterior_neg_log`, `neg_integral_log_mul_eq_scoringDivergence_sub`,
  `neg_integral_log_mul_eq_klDiv_sub`, and `klDiv_withDensity_le_iff_neg_integral_log_mul_le`.
* Section 2.1, `\eqref{div}` proper scoring-rule divergence and logarithmic score (`MainText.tex`,
  lines 139–143): `scoringDivergence`, `scoringDivergence_self`,
  `scoringDivergence_eq_integral_sub`, `scoringDivergence_nonneg`, and
  `scoringDivergence_log_eq_klDiv`.
* Section 2.1, $\beta$-divergence and associated scoring loss (`MainText.tex`, lines 143–144):
  `betaDivergence`, `betaLoss`, `betaDivergence_self`, `betaDivergence_eq_integral`,
  `integral_mul_betaLoss_eq_betaDivergence_sub`,
  `betaDivergence_le_iff_integral_mul_betaLoss_le`, and `integral_betaLoss_eq_betaDivergence_sub`.
* Section 2.2, `\eqref{weighting}` linear pool mixture predictive density (`MainText.tex`,
  lines 156–161): `linearPoolDensity`, `linearPoolDensity_nonneg`, `integral_linearPoolDensity`,
  and `integral_linearPoolDensity_eq_one`.
* Section 2.2, Bayesian Model Averaging posterior predictive coherence (`MainText.tex`,
  line 162): `bmaWeight`, `bmaWeight_nonneg`, `bmaWeight_le_one`, `sum_bmaWeight_eq_one`,
  `linearPoolDensity_bmaWeight_eq_div`, and `integral_linearPoolDensity_bmaWeight_eq_one`.
* Section 2.2, stacking divergence minimization (`MainText.tex`, lines 164–168):
  `convexOn_scoringDivergence` and `scoringDivergence_linearPoolDensity_convex`.

## Formalization Notes

None.
-/

public section

open InformationTheory MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2309_05529

/-! ### Generalised Bayesian Inference -/

section GibbsVariational

variable {Θ Ω : Type*} [MeasurableSpace Θ]

/-- The Generalised Bayesian Inference (GBI) variational objective
`E_q [∑ i, loss θ (x i)] + KLD(q ‖ π)` for prior `π`, additive loss `loss`, sample `x`,
and candidate posterior `q`. -/
noncomputable def gbiObjective {n : ℕ}
    (π : Measure Θ) (loss : Θ → Ω → ℝ) (x : Fin n → Ω) (q : Measure Θ) : ℝ :=
  (∫ θ, ∑ i : Fin n, loss θ (x i) ∂q) + (klDiv q π).toReal

/-- Unfolding equation for `gbiObjective`. -/
theorem gbiObjective_def {n : ℕ}
    (π : Measure Θ) (loss : Θ → Ω → ℝ) (x : Fin n → Ω) (q : Measure Θ) :
    gbiObjective π loss x q =
      (∫ θ, ∑ i : Fin n, loss θ (x i) ∂q) + (klDiv q π).toReal := by rfl

/-- The Gibbs posterior measure `q*(dθ) ∝ exp(-∑ i, loss θ (x i)) π(dθ)` minimizing
`gbiObjective π loss x`. -/
noncomputable def gibbsPosterior {n : ℕ}
    (π : Measure Θ) (loss : Θ → Ω → ℝ) (x : Fin n → Ω) : Measure Θ :=
  π.tilted (fun θ ↦ -∑ i : Fin n, loss θ (x i))

/-- Unfolding equation for `gibbsPosterior`. -/
theorem gibbsPosterior_def {n : ℕ}
    (π : Measure Θ) (loss : Θ → Ω → ℝ) (x : Fin n → Ω) :
    gibbsPosterior π loss x = π.tilted (fun θ ↦ -∑ i : Fin n, loss θ (x i)) := by rfl

/-- Explicit Radon–Nikodym density representation of `gibbsPosterior` with respect to `π`. -/
theorem gibbsPosterior_eq_withDensity {n : ℕ}
    (π : Measure Θ) (loss : Θ → Ω → ℝ) (x : Fin n → Ω) :
    gibbsPosterior π loss x = π.withDensity (fun θ ↦ ENNReal.ofReal
      ((∫ θ', Real.exp (-∑ i : Fin n, loss θ' (x i)) ∂π)⁻¹ *
        Real.exp (-∑ i : Fin n, loss θ (x i)))) := by
  rw [gibbsPosterior_def, Measure.tilted]
  congr 1 with θ
  rw [div_eq_inv_mul]

/-- When `π ≠ 0` and `θ ↦ exp (-∑ i, loss θ (x i))` is `π`-integrable, `gibbsPosterior` is a
probability measure. -/
theorem isProbabilityMeasure_gibbsPosterior {n : ℕ}
    {π : Measure Θ} [NeZero π] {loss : Θ → Ω → ℝ} {x : Fin n → Ω}
    (hZ : Integrable (fun θ ↦ Real.exp (-∑ i : Fin n, loss θ (x i))) π) :
    IsProbabilityMeasure (gibbsPosterior π loss x) := by
  rw [gibbsPosterior_def]
  exact isProbabilityMeasure_tilted hZ

/-- Evaluation of `gbiObjective` at `gibbsPosterior` in terms of the normalizing constant
`Z = ∫ θ, exp (-∑ i, loss θ (x i)) ∂π`. -/
theorem gbiObjective_gibbsPosterior_eq {n : ℕ}
    {π : Measure Θ} [IsFiniteMeasure π] [NeZero π] {loss : Θ → Ω → ℝ} {x : Fin n → Ω}
    (hZ : Integrable (fun θ ↦ Real.exp (-∑ i : Fin n, loss θ (x i))) π)
    (hqStar : Integrable (fun θ ↦ ∑ i : Fin n, loss θ (x i)) (gibbsPosterior π loss x)) :
    gbiObjective π loss x (gibbsPosterior π loss x) =
      -Real.log (∫ θ, Real.exp (-∑ i : Fin n, loss θ (x i)) ∂π) + π.real Set.univ - 1 := by
  set qStar := gibbsPosterior π loss x
  have : IsProbabilityMeasure qStar := isProbabilityMeasure_gibbsPosterior hZ
  have hac : qStar ≪ π := tilted_absolutelyContinuous π _
  have hlog : llr qStar π =ᵐ[qStar] fun θ ↦
      (-∑ i : Fin n, loss θ (x i)) -
        Real.log (∫ θ', Real.exp (-∑ i : Fin n, loss θ' (x i)) ∂π) :=
    hac.ae_le (log_rnDeriv_tilted_left_self hZ)
  have hqStar_neg : Integrable (fun θ ↦ -∑ i : Fin n, loss θ (x i)) qStar := hqStar.neg
  have hllr : Integrable (llr qStar π) qStar :=
    (integrable_congr hlog).mpr (hqStar_neg.sub (integrable_const _))
  rw [gbiObjective_def, toReal_klDiv hac hllr, integral_congr_ae hlog,
    integral_sub hqStar_neg (integrable_const _)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_neg]
  ring

private lemma neZero_of_isProbabilityMeasure_of_ac {μ ν : Measure Θ}
    [IsProbabilityMeasure μ] (hμν : μ ≪ ν) : NeZero ν := by
  refine ⟨fun hν ↦ ?_⟩
  rw [hν] at hμν
  exact (IsProbabilityMeasure.ne_zero μ) (Measure.absolutelyContinuous_zero_iff.mp hμν)

/-- Finiteness of `klDiv q (gibbsPosterior π loss x)` when `klDiv q π ≠ ⊤` and the cumulative
loss is `q`-integrable. -/
theorem klDiv_gibbsPosterior_ne_top {n : ℕ}
    {π q : Measure Θ} [IsFiniteMeasure π] [IsProbabilityMeasure q]
    {loss : Θ → Ω → ℝ} {x : Fin n → Ω}
    (hZ : Integrable (fun θ ↦ Real.exp (-∑ i : Fin n, loss θ (x i))) π)
    (hq : Integrable (fun θ ↦ ∑ i : Fin n, loss θ (x i)) q)
    (hkl : klDiv q π ≠ ⊤) :
    klDiv q (gibbsPosterior π loss x) ≠ ⊤ := by
  obtain ⟨hqπ, hllr⟩ := klDiv_ne_top_iff.mp hkl
  exact klDiv_ne_top (hqπ.trans (absolutelyContinuous_tilted hZ))
    (integrable_llr_tilted_right hqπ hq.neg hllr hZ)

/-- **Gibbs variational identity**: for any finite prior `π` and probability measure `q` with
`klDiv q π ≠ ⊤` and `q`-integrable cumulative loss, `gbiObjective π loss x q` decomposes as
`gbiObjective π loss x (gibbsPosterior π loss x) + (klDiv q (gibbsPosterior π loss x)).toReal`.
-/
theorem gbiObjective_eq_add_klDiv {n : ℕ}
    {π q : Measure Θ} [IsFiniteMeasure π] [IsProbabilityMeasure q]
    {loss : Θ → Ω → ℝ} {x : Fin n → Ω}
    (hZ : Integrable (fun θ ↦ Real.exp (-∑ i : Fin n, loss θ (x i))) π)
    (hqStar : Integrable (fun θ ↦ ∑ i : Fin n, loss θ (x i)) (gibbsPosterior π loss x))
    (hq : Integrable (fun θ ↦ ∑ i : Fin n, loss θ (x i)) q)
    (hkl : klDiv q π ≠ ⊤) :
    gbiObjective π loss x q =
      gbiObjective π loss x (gibbsPosterior π loss x) +
        (klDiv q (gibbsPosterior π loss x)).toReal := by
  obtain ⟨hqπ, hllr⟩ := klDiv_ne_top_iff.mp hkl
  have : NeZero π := neZero_of_isProbabilityMeasure_of_ac hqπ
  set qStar := gibbsPosterior π loss x
  have : IsProbabilityMeasure qStar := isProbabilityMeasure_gibbsPosterior hZ
  have hqqStar : q ≪ qStar := hqπ.trans (absolutelyContinuous_tilted hZ)
  have hllr_qStar : Integrable (llr q qStar) q :=
    integrable_llr_tilted_right hqπ hq.neg hllr hZ
  have h_eq_llr : ∫ θ, llr q qStar θ ∂q =
      ∫ θ, llr q π θ ∂q - ∫ θ, (-∑ i : Fin n, loss θ (x i)) ∂q +
        Real.log (∫ θ, Real.exp (-∑ i : Fin n, loss θ (x i)) ∂π) :=
    integral_llr_tilted_right hqπ hq.neg hZ hllr
  have h_kl_qπ : (klDiv q π).toReal = ∫ θ, llr q π θ ∂q + π.real Set.univ - 1 := by
    simpa [probReal_univ] using toReal_klDiv hqπ hllr
  have h_kl_qqStar : (klDiv q qStar).toReal = ∫ θ, llr q qStar θ ∂q := by
    simpa [probReal_univ] using toReal_klDiv hqqStar hllr_qStar
  rw [gbiObjective_gibbsPosterior_eq hZ hqStar, gbiObjective_def, h_kl_qπ, h_kl_qqStar,
    h_eq_llr, integral_neg]
  ring

/-- **Gibbs posterior optimality**: `gibbsPosterior π loss x` minimizes `gbiObjective π loss x`
over all probability measures `q` with `klDiv q π ≠ ⊤` and `q`-integrable cumulative loss. -/
theorem gbiObjective_gibbsPosterior_le {n : ℕ}
    {π q : Measure Θ} [IsFiniteMeasure π] [IsProbabilityMeasure q]
    {loss : Θ → Ω → ℝ} {x : Fin n → Ω}
    (hZ : Integrable (fun θ ↦ Real.exp (-∑ i : Fin n, loss θ (x i))) π)
    (hqStar : Integrable (fun θ ↦ ∑ i : Fin n, loss θ (x i)) (gibbsPosterior π loss x))
    (hq : Integrable (fun θ ↦ ∑ i : Fin n, loss θ (x i)) q)
    (hkl : klDiv q π ≠ ⊤) :
    gbiObjective π loss x (gibbsPosterior π loss x) ≤ gbiObjective π loss x q := by
  rw [gbiObjective_eq_add_klDiv hZ hqStar hq hkl]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- **Uniqueness of the Gibbs posterior minimizer**: among probability measures `q` with
`klDiv q π ≠ ⊤` and `q`-integrable cumulative loss, `gbiObjective π loss x q` attains the
minimum `gbiObjective π loss x (gibbsPosterior π loss x)` if and only if
`q = gibbsPosterior π loss x`. -/
theorem gbiObjective_eq_gibbsPosterior_iff {n : ℕ}
    {π q : Measure Θ} [IsFiniteMeasure π] [IsProbabilityMeasure q]
    {loss : Θ → Ω → ℝ} {x : Fin n → Ω}
    (hZ : Integrable (fun θ ↦ Real.exp (-∑ i : Fin n, loss θ (x i))) π)
    (hqStar : Integrable (fun θ ↦ ∑ i : Fin n, loss θ (x i)) (gibbsPosterior π loss x))
    (hq : Integrable (fun θ ↦ ∑ i : Fin n, loss θ (x i)) q)
    (hkl : klDiv q π ≠ ⊤) :
    gbiObjective π loss x q = gbiObjective π loss x (gibbsPosterior π loss x) ↔
      q = gibbsPosterior π loss x := by
  have : NeZero π := neZero_of_isProbabilityMeasure_of_ac (klDiv_ne_top_iff.mp hkl).1
  have : IsProbabilityMeasure (gibbsPosterior π loss x) := isProbabilityMeasure_gibbsPosterior hZ
  have hne : klDiv q (gibbsPosterior π loss x) ≠ ⊤ :=
    klDiv_gibbsPosterior_ne_top hZ hq hkl
  rw [gbiObjective_eq_add_klDiv hZ hqStar hq hkl, add_eq_left, ENNReal.toReal_eq_zero_iff]
  simp [hne, klDiv_eq_zero_iff]

/-- **Strict Gibbs posterior optimality**: any probability measure `q ≠ gibbsPosterior π loss x`
with `klDiv q π ≠ ⊤` and `q`-integrable cumulative loss has strictly larger `gbiObjective` than
`gibbsPosterior π loss x`. -/
theorem gbiObjective_gibbsPosterior_lt {n : ℕ}
    {π q : Measure Θ} [IsFiniteMeasure π] [IsProbabilityMeasure q]
    {loss : Θ → Ω → ℝ} {x : Fin n → Ω}
    (hZ : Integrable (fun θ ↦ Real.exp (-∑ i : Fin n, loss θ (x i))) π)
    (hqStar : Integrable (fun θ ↦ ∑ i : Fin n, loss θ (x i)) (gibbsPosterior π loss x))
    (hq : Integrable (fun θ ↦ ∑ i : Fin n, loss θ (x i)) q)
    (hkl : klDiv q π ≠ ⊤)
    (hne : q ≠ gibbsPosterior π loss x) :
    gbiObjective π loss x (gibbsPosterior π loss x) < gbiObjective π loss x q :=
  lt_of_le_of_ne (gbiObjective_gibbsPosterior_le hZ hqStar hq hkl) fun h ↦
    hne ((gbiObjective_eq_gibbsPosterior_iff hZ hqStar hq hkl).mp h.symm)

omit [MeasurableSpace Θ] in
/-- Under negative log-likelihood loss `θ y ↦ -Real.log (L θ y)` for a positive likelihood `L`,
`exp (-∑ i, -Real.log (L θ (x i)))` equals the product likelihood `∏ i, L θ (x i)`. -/
theorem exp_neg_sum_neg_log {n : ℕ}
    {L : Θ → Ω → ℝ} {x : Fin n → Ω} {θ : Θ}
    (hL : ∀ i, 0 < L θ (x i)) :
    Real.exp (-∑ i : Fin n, -Real.log (L θ (x i))) = ∏ i : Fin n, L θ (x i) := by
  rw [Finset.sum_neg_distrib, neg_neg, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ ↦ Real.exp_log (hL i)

/-- Under negative log-likelihood loss `θ y ↦ -Real.log (L θ y)` for a positive likelihood `L`,
`gibbsPosterior` coincides with the traditional Bayesian posterior having Radon–Nikodym density
proportional to the product likelihood `∏ i, L θ (x i)` with respect to `π`. -/
theorem gibbsPosterior_neg_log_eq_withDensity {n : ℕ}
    (π : Measure Θ) {L : Θ → Ω → ℝ} {x : Fin n → Ω}
    (hL : ∀ θ i, 0 < L θ (x i)) :
    gibbsPosterior π (fun θ y ↦ -Real.log (L θ y)) x =
      π.withDensity (fun θ ↦ ENNReal.ofReal
        ((∫ θ', ∏ i : Fin n, L θ' (x i) ∂π)⁻¹ * ∏ i : Fin n, L θ (x i))) := by
  have hprod (θ : Θ) :
      Real.exp (-∑ i : Fin n, -Real.log (L θ (x i))) = ∏ i : Fin n, L θ (x i) :=
    exp_neg_sum_neg_log (hL θ)
  rw [gibbsPosterior_eq_withDensity]
  simp_rw [hprod]

/-- When `π ≠ 0` and the product likelihood `θ ↦ ∏ i, L θ (x i)` is `π`-integrable for a
positive likelihood `L`, the negative log-likelihood Gibbs posterior is a probability measure. -/
theorem isProbabilityMeasure_gibbsPosterior_neg_log {n : ℕ}
    {π : Measure Θ} [NeZero π] {L : Θ → Ω → ℝ} {x : Fin n → Ω}
    (hL : ∀ θ i, 0 < L θ (x i))
    (hZ : Integrable (fun θ ↦ ∏ i : Fin n, L θ (x i)) π) :
    IsProbabilityMeasure (gibbsPosterior π (fun θ y ↦ -Real.log (L θ y)) x) := by
  apply isProbabilityMeasure_gibbsPosterior
  refine hZ.congr (Filter.Eventually.of_forall fun θ ↦ ?_)
  exact (exp_neg_sum_neg_log (hL θ)).symm

end GibbsVariational

section ScoringAndBetaDivergence

variable {Θ Ω : Type*} [MeasurableSpace Ω]

/-- Divergence induced by a scoring rule `S : Ω → (Ω → ℝ) → ℝ` between densities `g` and `f`
with respect to reference measure `μ`: `∫ x, S x g * g x ∂μ - ∫ x, S x f * g x ∂μ`. -/
noncomputable def scoringDivergence
    (μ : Measure Ω) (S : Ω → (Ω → ℝ) → ℝ) (g f : Ω → ℝ) : ℝ :=
  (∫ x, S x g * g x ∂μ) - ∫ x, S x f * g x ∂μ

/-- Unfolding equation for `scoringDivergence`. -/
theorem scoringDivergence_def
    (μ : Measure Ω) (S : Ω → (Ω → ℝ) → ℝ) (g f : Ω → ℝ) :
    scoringDivergence μ S g f = (∫ x, S x g * g x ∂μ) - ∫ x, S x f * g x ∂μ := by rfl

/-- The scoring-rule divergence from any density `g` to itself vanishes. -/
@[simp, grind =]
theorem scoringDivergence_self
    (μ : Measure Ω) (S : Ω → (Ω → ℝ) → ℝ) (g : Ω → ℝ) :
    scoringDivergence μ S g g = 0 := by
  rw [scoringDivergence_def, sub_self]

/-- Representation of `scoringDivergence μ S g f` as a single Bochner integral when both expected
scores are `μ`-integrable. -/
theorem scoringDivergence_eq_integral_sub
    {μ : Measure Ω} {S : Ω → (Ω → ℝ) → ℝ} {g f : Ω → ℝ}
    (hg_int : Integrable (fun x ↦ S x g * g x) μ)
    (hf_int : Integrable (fun x ↦ S x f * g x) μ) :
    scoringDivergence μ S g f = ∫ x, (S x g * g x - S x f * g x) ∂μ := by
  rw [scoringDivergence_def, ← integral_sub hg_int hf_int]

/-- Nonnegativity of `scoringDivergence μ S g f` when both expected scores are `μ`-integrable and
`g` maximizes expected score against `g`. -/
theorem scoringDivergence_nonneg
    {μ : Measure Ω} {S : Ω → (Ω → ℝ) → ℝ} {g f : Ω → ℝ}
    (hg_int : Integrable (fun x ↦ S x g * g x) μ)
    (hf_int : Integrable (fun x ↦ S x f * g x) μ)
    (hproper : ∫ x, S x f * g x ∂μ ≤ ∫ x, S x g * g x ∂μ) :
    0 ≤ scoringDivergence μ S g f := by
  rw [scoringDivergence_eq_integral_sub hg_int hf_int, integral_sub hg_int hf_int]
  exact sub_nonneg.mpr hproper

private lemma withDensity_ac_and_llr
    (μ : Measure Ω) [SigmaFinite μ] {g f : Ω → ℝ}
    (hg : Measurable g) (hf : Measurable f)
    (hg0 : ∀ x, 0 ≤ g x) (hf0 : ∀ x, 0 < f x) :
    (μ.withDensity fun x ↦ ENNReal.ofReal (g x)) ≪
        (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) ∧
      llr (μ.withDensity fun x ↦ ENNReal.ofReal (g x))
        (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) =ᵐ[
          μ.withDensity fun x ↦ ENNReal.ofReal (g x)]
        fun x ↦ Real.log (g x / f x) := by
  set νg := μ.withDensity (fun x ↦ ENNReal.ofReal (g x))
  set νf := μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have hdiv_meas : Measurable (fun x ↦ ENNReal.ofReal (g x / f x)) :=
    (hg.div hf).ennreal_ofReal
  have hν_eq : νg = νf.withDensity (fun x ↦ ENNReal.ofReal (g x / f x)) := by
    rw [← withDensity_mul μ hf.ennreal_ofReal hdiv_meas]
    refine congrArg (μ.withDensity ·) (funext fun x ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hf0 x).le, mul_div_cancel₀ _ (hf0 x).ne']
  have hac : νg ≪ νf := by
    rw [hν_eq]
    exact withDensity_absolutelyContinuous _ _
  have hrn : νg.rnDeriv νf =ᵐ[νf] fun x ↦ ENNReal.ofReal (g x / f x) := by
    rw [hν_eq]
    exact Measure.rnDeriv_withDensity νf hdiv_meas
  refine ⟨hac, ?_⟩
  filter_upwards [hac.ae_le hrn] with x hx
  rw [llr_def]
  dsimp only
  rw [hx, ENNReal.toReal_ofReal (div_nonneg (hg0 x) (hf0 x).le)]

private lemma klDiv_withDensity_ne_top
    {μ : Measure Ω} [SigmaFinite μ] {g f : Ω → ℝ}
    (hg : Measurable g) (hf : Measurable f)
    (hg0 : ∀ x, 0 ≤ g x) (hf0 : ∀ x, 0 < f x)
    (hg_int : Integrable (fun x ↦ Real.log (g x) * g x) μ)
    (hf_int : Integrable (fun x ↦ Real.log (f x) * g x) μ) :
    klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (g x))
      (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) ≠ ⊤ := by
  obtain ⟨hac, h_llr_ae⟩ := withDensity_ac_and_llr μ hg hf hg0 hf0
  have h_sub_eq : (fun x ↦ Real.log (g x) * g x - Real.log (f x) * g x) =
      fun x ↦ g x * Real.log (g x / f x) := by
    ext x
    rcases eq_or_lt_of_le (hg0 x) with hgx | hgx
    · simp [← hgx]
    · rw [Real.log_div hgx.ne' (hf0 x).ne']
      ring
  have h_log_int : Integrable (fun x ↦ g x * Real.log (g x / f x)) μ := by
    rw [← h_sub_eq]
    exact hg_int.sub hf_int
  have h_llr_int : Integrable
      (llr (μ.withDensity fun x ↦ ENNReal.ofReal (g x))
        (μ.withDensity fun x ↦ ENNReal.ofReal (f x)))
      (μ.withDensity fun x ↦ ENNReal.ofReal (g x)) := by
    rw [integrable_congr h_llr_ae,
      integrable_withDensity_iff_integrable_smul' hg.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine h_log_int.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [ENNReal.toReal_ofReal (hg0 x)]
  exact klDiv_ne_top hac h_llr_int

/-- Specialization of `scoringDivergence` to the logarithmic score `S x f = Real.log (f x)`,
recovering the Kullback–Leibler divergence between the induced probability measures. -/
theorem scoringDivergence_log_eq_klDiv
    {μ : Measure Ω} [SigmaFinite μ] {g f : Ω → ℝ}
    (hg : Measurable g) (hf : Measurable f)
    (hg0 : ∀ x, 0 ≤ g x) (hf0 : ∀ x, 0 < f x)
    [IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (g x))]
    [IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (f x))]
    (hg_int : Integrable (fun x ↦ Real.log (g x) * g x) μ)
    (hf_int : Integrable (fun x ↦ Real.log (f x) * g x) μ) :
    scoringDivergence μ (fun x h ↦ Real.log (h x)) g f =
      (klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (g x))
        (μ.withDensity fun x ↦ ENNReal.ofReal (f x))).toReal := by
  obtain ⟨hac, h_llr_ae⟩ := withDensity_ac_and_llr μ hg hf hg0 hf0
  have h_sub_eq : (fun x ↦ Real.log (g x) * g x - Real.log (f x) * g x) =
      fun x ↦ g x * Real.log (g x / f x) := by
    ext x
    rcases eq_or_lt_of_le (hg0 x) with hgx | hgx
    · simp [← hgx]
    · rw [Real.log_div hgx.ne' (hf0 x).ne']
      ring
  rw [scoringDivergence_def, ← integral_sub hg_int hf_int]
  simp_rw [h_sub_eq]
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae h_llr_ae,
    integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [ENNReal.toReal_ofReal (hg0 x)]

/-- Expected negative log-likelihood `-∫ x, Real.log (p θ x) * pₜ x ∂μ` under a nonnegative
data-generating density `pₜ` and positive model density `p θ` equals the logarithmic
`scoringDivergence` from `pₜ` to `p θ` minus `∫ x, Real.log (pₜ x) * pₜ x ∂μ`. -/
theorem neg_integral_log_mul_eq_scoringDivergence_sub
    {μ : Measure Ω} {pₜ : Ω → ℝ} {p : Θ → Ω → ℝ} {θ : Θ}
    (hpₜ0 : ∀ x, 0 ≤ pₜ x) (hp0 : ∀ x, 0 < p θ x)
    (hpₜ_int : Integrable (fun x ↦ Real.log (pₜ x) * pₜ x) μ)
    (hp_int : Integrable (fun x ↦ Real.log (p θ x) * pₜ x) μ) :
    -∫ x, Real.log (p θ x) * pₜ x ∂μ =
      scoringDivergence μ (fun x h ↦ Real.log (h x)) pₜ (p θ) -
        ∫ x, Real.log (pₜ x) * pₜ x ∂μ := by
  have hlog : (fun x ↦ pₜ x * Real.log (pₜ x / p θ x)) =
      fun x ↦ Real.log (pₜ x) * pₜ x - Real.log (p θ x) * pₜ x := by
    ext x
    rcases eq_or_lt_of_le (hpₜ0 x) with hx | hx
    · simp [← hx]
    · rw [Real.log_div hx.ne' (hp0 x).ne']
      ring
  have hdiv : scoringDivergence μ (fun x h ↦ Real.log (h x)) pₜ (p θ) =
      ∫ x, pₜ x * Real.log (pₜ x / p θ x) ∂μ := by
    rw [scoringDivergence_eq_integral_sub hpₜ_int hp_int, hlog]
  rw [hdiv, hlog, integral_sub hpₜ_int hp_int]
  ring

/-- Expected negative log-likelihood `-∫ x, Real.log (p θ x) * pₜ x ∂μ` equals the
Kullback–Leibler divergence from the data-generating distribution to the model distribution
`p θ` minus `∫ x, Real.log (pₜ x) * pₜ x ∂μ`. -/
theorem neg_integral_log_mul_eq_klDiv_sub
    {μ : Measure Ω} [SigmaFinite μ] {pₜ : Ω → ℝ} {p : Θ → Ω → ℝ} {θ : Θ}
    (hpₜ : Measurable pₜ) (hp : Measurable (p θ))
    (hpₜ0 : ∀ x, 0 ≤ pₜ x) (hp0 : ∀ x, 0 < p θ x)
    [IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (pₜ x))]
    [IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (p θ x))]
    (hpₜ_int : Integrable (fun x ↦ Real.log (pₜ x) * pₜ x) μ)
    (hp_int : Integrable (fun x ↦ Real.log (p θ x) * pₜ x) μ) :
    -∫ x, Real.log (p θ x) * pₜ x ∂μ =
      (klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (pₜ x))
        (μ.withDensity fun x ↦ ENNReal.ofReal (p θ x))).toReal -
        ∫ x, Real.log (pₜ x) * pₜ x ∂μ := by
  rw [neg_integral_log_mul_eq_scoringDivergence_sub hpₜ0 hp0 hpₜ_int hp_int,
    scoringDivergence_log_eq_klDiv hpₜ hp hpₜ0 hp0 hpₜ_int hp_int]

/-- Minimizing Kullback–Leibler divergence from the data-generating density `pₜ` to the model
density `p θ` is equivalent to minimizing expected negative log-likelihood
`-∫ x, Real.log (p θ x) * pₜ x ∂μ`. -/
theorem klDiv_withDensity_le_iff_neg_integral_log_mul_le
    {μ : Measure Ω} [SigmaFinite μ] {pₜ : Ω → ℝ} {p : Θ → Ω → ℝ} {θ₁ θ₂ : Θ}
    (hpₜ : Measurable pₜ) (hp₁ : Measurable (p θ₁)) (hp₂ : Measurable (p θ₂))
    (hpₜ0 : ∀ x, 0 ≤ pₜ x) (hp₁0 : ∀ x, 0 < p θ₁ x) (hp₂0 : ∀ x, 0 < p θ₂ x)
    [IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (pₜ x))]
    [IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (p θ₁ x))]
    [IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (p θ₂ x))]
    (hpₜ_int : Integrable (fun x ↦ Real.log (pₜ x) * pₜ x) μ)
    (hp₁_int : Integrable (fun x ↦ Real.log (p θ₁ x) * pₜ x) μ)
    (hp₂_int : Integrable (fun x ↦ Real.log (p θ₂ x) * pₜ x) μ) :
    klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (pₜ x))
        (μ.withDensity fun x ↦ ENNReal.ofReal (p θ₁ x)) ≤
      klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (pₜ x))
        (μ.withDensity fun x ↦ ENNReal.ofReal (p θ₂ x)) ↔
      -∫ x, Real.log (p θ₁ x) * pₜ x ∂μ ≤ -∫ x, Real.log (p θ₂ x) * pₜ x ∂μ := by
  have hne₁ := klDiv_withDensity_ne_top hpₜ hp₁ hpₜ0 hp₁0 hpₜ_int hp₁_int
  have hne₂ := klDiv_withDensity_ne_top hpₜ hp₂ hpₜ0 hp₂0 hpₜ_int hp₂_int
  rw [neg_integral_log_mul_eq_klDiv_sub hpₜ hp₁ hpₜ0 hp₁0 hpₜ_int hp₁_int,
    neg_integral_log_mul_eq_klDiv_sub hpₜ hp₂ hpₜ0 hp₂0 hpₜ_int hp₂_int,
    sub_le_sub_iff_right, ENNReal.toReal_le_toReal hne₁ hne₂]

/-- The $\beta$-divergence $D_\beta(p_t \parallel p)$ with respect to reference measure `μ`. -/
noncomputable def betaDivergence
    (μ : Measure Ω) (pₜ p : Ω → ℝ) (β : ℝ) : ℝ :=
  (β * (β - 1))⁻¹ * (∫ x, pₜ x ^ β ∂μ) + β⁻¹ * (∫ x, p x ^ β ∂μ) -
    (β - 1)⁻¹ * (∫ x, pₜ x * p x ^ (β - 1) ∂μ)

/-- Unfolding equation for `betaDivergence`. -/
theorem betaDivergence_def
    (μ : Measure Ω) (pₜ p : Ω → ℝ) (β : ℝ) :
    betaDivergence μ pₜ p β =
      (β * (β - 1))⁻¹ * (∫ x, pₜ x ^ β ∂μ) + β⁻¹ * (∫ x, p x ^ β ∂μ) -
        (β - 1)⁻¹ * (∫ x, pₜ x * p x ^ (β - 1) ∂μ) := by rfl

/-- The $\beta$-divergence scoring loss $\ell_\beta(\theta, x)$ for model density family `p`
with respect to reference measure `μ`. -/
noncomputable def betaLoss
    (μ : Measure Ω) (p : Θ → Ω → ℝ) (β : ℝ) (θ : Θ) (x : Ω) : ℝ :=
  -(β - 1)⁻¹ * p θ x ^ (β - 1) + β⁻¹ * ∫ y, p θ y ^ β ∂μ

/-- Unfolding equation for `betaLoss`. -/
theorem betaLoss_def
    (μ : Measure Ω) (p : Θ → Ω → ℝ) (β : ℝ) (θ : Θ) :
    betaLoss μ p β θ = fun x ↦ -(β - 1)⁻¹ * p θ x ^ (β - 1) + β⁻¹ * ∫ y, p θ y ^ β ∂μ := by rfl

/-- Pointwise evaluation of `betaLoss`. -/
@[simp, grind =]
theorem betaLoss_apply
    (μ : Measure Ω) (p : Θ → Ω → ℝ) (β : ℝ) (θ : Θ) (x : Ω) :
    betaLoss μ p β θ x = -(β - 1)⁻¹ * p θ x ^ (β - 1) + β⁻¹ * ∫ y, p θ y ^ β ∂μ := by rfl

/-- For `β ∉ {0, 1}` and any nonnegative density `p`, `betaDivergence μ p p β = 0`. -/
theorem betaDivergence_self
    (μ : Measure Ω) {p : Ω → ℝ} {β : ℝ} (hβ0 : β ≠ 0) (hβ1 : β ≠ 1)
    (hp : ∀ x, 0 ≤ p x) :
    betaDivergence μ p p β = 0 := by
  have hpow : (fun x ↦ p x * p x ^ (β - 1)) = fun x ↦ p x ^ β := by
    ext x
    rcases eq_or_lt_of_le (hp x) with hpx | hpx
    · simp [← hpx, Real.zero_rpow hβ0]
    · calc p x * p x ^ (β - 1)
          = p x ^ (1 : ℝ) * p x ^ (β - 1) := by rw [Real.rpow_one]
        _ = p x ^ (1 + (β - 1)) := (Real.rpow_add hpx 1 (β - 1)).symm
        _ = p x ^ β := by rw [add_sub_cancel]
  rw [betaDivergence_def, hpow]
  have hcoeff : (β * (β - 1))⁻¹ + β⁻¹ - (β - 1)⁻¹ = 0 := by
    have hβ01 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1
    field_simp
    ring
  calc (β * (β - 1))⁻¹ * (∫ x, p x ^ β ∂μ) + β⁻¹ * (∫ x, p x ^ β ∂μ) -
        (β - 1)⁻¹ * (∫ x, p x ^ β ∂μ)
      = ((β * (β - 1))⁻¹ + β⁻¹ - (β - 1)⁻¹) * (∫ x, p x ^ β ∂μ) := by ring
    _ = 0 := by rw [hcoeff, zero_mul]

/-- Single-integral representation of `betaDivergence μ pₜ p β` for `β ∉ {0, 1}` and integrable
density powers. -/
theorem betaDivergence_eq_integral
    {μ : Measure Ω} {pₜ p : Ω → ℝ} {β : ℝ}
    (hβ0 : β ≠ 0) (hβ1 : β ≠ 1)
    (hpₜ_pow : Integrable (fun x ↦ pₜ x ^ β) μ)
    (hp_pow : Integrable (fun x ↦ p x ^ β) μ)
    (hcross : Integrable (fun x ↦ pₜ x * p x ^ (β - 1)) μ) :
    betaDivergence μ pₜ p β =
      ∫ x, (((β - 1)⁻¹ - β⁻¹) * pₜ x ^ β + β⁻¹ * p x ^ β -
        (β - 1)⁻¹ * (pₜ x * p x ^ (β - 1))) ∂μ := by
  have hβ01 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1
  have hcoeff : (β * (β - 1))⁻¹ = (β - 1)⁻¹ - β⁻¹ := by
    field_simp
    ring
  rw [betaDivergence_def, hcoeff, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  have h_add : (∫ x, ((β - 1)⁻¹ - β⁻¹) * pₜ x ^ β ∂μ) + ∫ x, β⁻¹ * p x ^ β ∂μ =
      ∫ x, (((β - 1)⁻¹ - β⁻¹) * pₜ x ^ β + β⁻¹ * p x ^ β) ∂μ :=
    (integral_add (hpₜ_pow.const_mul _) (hp_pow.const_mul _)).symm
  have h_sub : (∫ x, (((β - 1)⁻¹ - β⁻¹) * pₜ x ^ β + β⁻¹ * p x ^ β) ∂μ) -
        ∫ x, (β - 1)⁻¹ * (pₜ x * p x ^ (β - 1)) ∂μ =
      ∫ x, (((β - 1)⁻¹ - β⁻¹) * pₜ x ^ β + β⁻¹ * p x ^ β -
        (β - 1)⁻¹ * (pₜ x * p x ^ (β - 1))) ∂μ :=
    (integral_sub ((hpₜ_pow.const_mul _).add (hp_pow.const_mul _))
      (hcross.const_mul _)).symm
  exact (congrArg (· - ∫ x, (β - 1)⁻¹ * (pₜ x * p x ^ (β - 1)) ∂μ) h_add).trans h_sub

/-- Expected $\beta$-loss (`β ∉ {0, 1}`) under a normalized nonnegative true density `pₜ` and
positive model density `p θ` equals `betaDivergence μ pₜ (p θ) β` up to the `θ`-independent
constant `(β * (β - 1))⁻¹ * ∫ x, pₜ x ^ β ∂μ`. -/
theorem integral_mul_betaLoss_eq_betaDivergence_sub
    {μ : Measure Ω} {pₜ : Ω → ℝ} {p : Θ → Ω → ℝ} {β : ℝ} {θ : Θ}
    (hβ0 : β ≠ 0) (hβ1 : β ≠ 1)
    (hpₜ0 : ∀ x, 0 ≤ pₜ x) (hp0 : ∀ x, 0 < p θ x)
    (hpₜ : ∫ x, pₜ x ∂μ = 1)
    (hpₜ_pow : Integrable (fun x ↦ pₜ x ^ β) μ)
    (hp_pow : Integrable (fun y ↦ p θ y ^ β) μ)
    (h_int : Integrable (fun x ↦ pₜ x * p θ x ^ (β - 1)) μ) :
    ∫ x, pₜ x * betaLoss μ p β θ x ∂μ =
      betaDivergence μ pₜ (p θ) β - (β * (β - 1))⁻¹ * ∫ x, pₜ x ^ β ∂μ := by
  have hpₜ_int : Integrable pₜ μ := integrable_of_integral_eq_one hpₜ
  have hβ01 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1
  have hcoeff : (β * (β - 1))⁻¹ = (β - 1)⁻¹ - β⁻¹ := by
    field_simp
    ring
  have h_eq : (fun x ↦ pₜ x * betaLoss μ p β θ x) =
      fun x ↦ -(β - 1)⁻¹ * (pₜ x * (p θ x ^ β * (p θ x)⁻¹)) +
        (β⁻¹ * ∫ y, p θ y ^ β ∂μ) * |pₜ x| := by
    ext x
    have hdiv : p θ x ^ β * (p θ x)⁻¹ = p θ x ^ (β - 1) := by
      rw [← Real.rpow_neg_one (p θ x), ← Real.rpow_add (hp0 x), sub_eq_add_neg]
    rw [betaLoss_apply, hdiv, abs_of_nonneg (hpₜ0 x)]
    ring
  have h_eq' : (fun x ↦ -(β - 1)⁻¹ * (pₜ x * (p θ x ^ β * (p θ x)⁻¹)) +
      (β⁻¹ * ∫ y, p θ y ^ β ∂μ) * |pₜ x|) =
      fun x ↦ -(β - 1)⁻¹ * (pₜ x * p θ x ^ (β - 1)) +
        (β⁻¹ * ∫ y, p θ y ^ β ∂μ) * pₜ x := by
    ext x
    have hdiv : p θ x ^ β * (p θ x)⁻¹ = p θ x ^ (β - 1) := by
      rw [← Real.rpow_neg_one (p θ x), ← Real.rpow_add (hp0 x), sub_eq_add_neg]
    rw [hdiv, abs_of_nonneg (hpₜ0 x)]
  have h_div_int := betaDivergence_eq_integral hβ0 hβ1 hpₜ_pow hp_pow h_int
  have h_sub_div :
      ∫ x, (((β - 1)⁻¹ - β⁻¹) * pₜ x ^ β + β⁻¹ * p θ x ^ β -
        (β - 1)⁻¹ * (pₜ x * p θ x ^ (β - 1))) ∂μ =
        ∫ x, (((β - 1)⁻¹ - β⁻¹) * pₜ x ^ β + β⁻¹ * p θ x ^ β) ∂μ -
          ∫ x, (β - 1)⁻¹ * (pₜ x * p θ x ^ (β - 1)) ∂μ :=
    integral_sub ((hpₜ_pow.const_mul _).add (hp_pow.const_mul _)) (h_int.const_mul _)
  have h_add_div :
      ∫ x, (((β - 1)⁻¹ - β⁻¹) * pₜ x ^ β + β⁻¹ * p θ x ^ β) ∂μ =
        ∫ x, ((β - 1)⁻¹ - β⁻¹) * pₜ x ^ β ∂μ + ∫ y, β⁻¹ * p θ y ^ β ∂μ :=
    integral_add (hpₜ_pow.const_mul _) (hp_pow.const_mul _)
  rw [h_eq, h_eq', integral_add (h_int.const_mul _) (hpₜ_int.const_mul _), integral_const_mul,
    integral_const_mul, hpₜ, mul_one, h_div_int, h_sub_div, h_add_div,
    integral_const_mul, integral_const_mul, integral_const_mul, hcoeff]
  ring

/-- Minimizing `betaDivergence μ pₜ (p θ) β` (`β ∉ {0, 1}`) with respect to `θ` is equivalent to
minimizing expected $\beta$-loss `∫ x, pₜ x * betaLoss μ p β θ x ∂μ`. -/
theorem betaDivergence_le_iff_integral_mul_betaLoss_le
    {μ : Measure Ω} {pₜ : Ω → ℝ} {p : Θ → Ω → ℝ} {β : ℝ} {θ₁ θ₂ : Θ}
    (hβ0 : β ≠ 0) (hβ1 : β ≠ 1)
    (hpₜ0 : ∀ x, 0 ≤ pₜ x) (hp₁0 : ∀ x, 0 < p θ₁ x) (hp₂0 : ∀ x, 0 < p θ₂ x)
    (hpₜ : ∫ x, pₜ x ∂μ = 1)
    (hpₜ_pow : Integrable (fun x ↦ pₜ x ^ β) μ)
    (hp₁_pow : Integrable (fun y ↦ p θ₁ y ^ β) μ)
    (hp₂_pow : Integrable (fun y ↦ p θ₂ y ^ β) μ)
    (h₁_int : Integrable (fun x ↦ pₜ x * p θ₁ x ^ (β - 1)) μ)
    (h₂_int : Integrable (fun x ↦ pₜ x * p θ₂ x ^ (β - 1)) μ) :
    betaDivergence μ pₜ (p θ₁) β ≤ betaDivergence μ pₜ (p θ₂) β ↔
      ∫ x, pₜ x * betaLoss μ p β θ₁ x ∂μ ≤ ∫ x, pₜ x * betaLoss μ p β θ₂ x ∂μ := by
  rw [integral_mul_betaLoss_eq_betaDivergence_sub hβ0 hβ1 hpₜ0 hp₁0 hpₜ hpₜ_pow hp₁_pow h₁_int,
    integral_mul_betaLoss_eq_betaDivergence_sub hβ0 hβ1 hpₜ0 hp₂0 hpₜ hpₜ_pow hp₂_pow h₂_int,
    sub_le_sub_iff_right]

/-- Expected $\beta$-loss (`β ∉ {0, 1}`) under a probability measure `μ` and positive model density
`p θ` equals `betaDivergence μ (fun _ ↦ 1) (p θ) β` up to `(β * (β - 1))⁻¹`. -/
theorem integral_betaLoss_eq_betaDivergence_sub
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : Θ → Ω → ℝ} {β : ℝ} {θ : Θ}
    (hβ0 : β ≠ 0) (hβ1 : β ≠ 1)
    (hp0 : ∀ x, 0 < p θ x)
    (hp_pow : Integrable (fun y ↦ p θ y ^ β) μ)
    (h_int : Integrable (fun x ↦ p θ x ^ (β - 1)) μ) :
    ∫ x, betaLoss μ p β θ x ∂μ =
      betaDivergence μ (fun _ ↦ 1) (p θ) β - (β * (β - 1))⁻¹ := by
  simpa using integral_mul_betaLoss_eq_betaDivergence_sub (μ := μ) (pₜ := fun _ ↦ 1)
    hβ0 hβ1 (fun _ ↦ zero_le_one) hp0 (by simp) (by simp) hp_pow (by simpa using h_int)

end ScoringAndBetaDivergence

/-! ### Concrete Probability-Space Non-Vacuity Witness -/

section NonVacuity

private noncomputable def twoPointUniformPrior : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

private lemma isProbabilityMeasure_twoPointUniformPrior :
    IsProbabilityMeasure twoPointUniformPrior := by
  refine ⟨?_⟩
  simp only [twoPointUniformPrior, smul_apply, add_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_add, mul_one]
  exact ENNReal.inv_two_add_inv_two

private lemma integral_twoPointUniformPrior (g : Bool → ℝ) :
    ∫ θ, g θ ∂twoPointUniformPrior = 2⁻¹ * g false + 2⁻¹ * g true := by
  rw [twoPointUniformPrior, integral_smul_measure,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv, mul_add]

/-- Concrete probability-space witness on `Bool` exhibiting a prior `π`, an alternative candidate
posterior `q`, a strictly positive normalized Bernoulli likelihood family `L`, and a data sample
`x` satisfying all hypotheses of `gbiObjective_gibbsPosterior_lt` with strict Gibbs posterior
optimality `gbiObjective π loss x (gibbsPosterior π loss x) < gbiObjective π loss x q`. -/
theorem exists_bool_strict_gibbsPosterior_optimality :
    ∃ (π q : Measure Bool) (L : Bool → Bool → ℝ) (x : Fin 1 → Bool),
      IsProbabilityMeasure π ∧
      IsProbabilityMeasure q ∧
      IsProbabilityMeasure (gibbsPosterior π (fun θ y ↦ -Real.log (L θ y)) x) ∧
      (∀ θ y, 0 < L θ y) ∧
      klDiv q π ≠ ⊤ ∧
      q ≠ gibbsPosterior π (fun θ y ↦ -Real.log (L θ y)) x ∧
      gbiObjective π (fun θ y ↦ -Real.log (L θ y)) x
        (gibbsPosterior π (fun θ y ↦ -Real.log (L θ y)) x) <
        gbiObjective π (fun θ y ↦ -Real.log (L θ y)) x q := by
  have : IsProbabilityMeasure twoPointUniformPrior := isProbabilityMeasure_twoPointUniformPrior
  let L : Bool → Bool → ℝ := fun θ y ↦ if θ == y then 3 / 4 else 1 / 4
  let x : Fin 1 → Bool := fun _ ↦ true
  have hL_pos : ∀ θ y, 0 < L θ y := by
    intro θ y
    dsimp only [L]
    split_ifs <;> norm_num
  have hZ : Integrable (fun θ ↦ Real.exp (-∑ i : Fin 1, -Real.log (L θ (x i))))
      twoPointUniformPrior := Integrable.of_finite
  have hqStar_prob : IsProbabilityMeasure
      (gibbsPosterior twoPointUniformPrior (fun θ y ↦ -Real.log (L θ y)) x) :=
    isProbabilityMeasure_gibbsPosterior hZ
  have hne : twoPointUniformPrior ≠
      gibbsPosterior twoPointUniformPrior (fun θ y ↦ -Real.log (L θ y)) x := by
    intro h_eq
    have hπ_true : twoPointUniformPrior {true} = (2 : ℝ≥0∞)⁻¹ := by
      simp [twoPointUniformPrior, smul_apply, add_apply]
    have hfn (θ : Bool) :
        Real.exp (-∑ i : Fin 1, -Real.log (L θ (x i))) = if θ then (3 / 4 : ℝ) else 1 / 4 := by
      rw [exp_neg_sum_neg_log (fun i ↦ hL_pos θ (x i)), Fin.prod_univ_one]
      cases θ <;> simp [L, x]
    have h_int_exp :
        ∫ θ, Real.exp (-∑ i : Fin 1, -Real.log (L θ (x i))) ∂twoPointUniformPrior = 1 / 2 := by
      simp_rw [hfn]
      rw [integral_twoPointUniformPrior]
      norm_num
    have hq_true :
        gibbsPosterior twoPointUniformPrior (fun θ y ↦ -Real.log (L θ y)) x {true} =
          ENNReal.ofReal (3 / 4) := by
      rw [gibbsPosterior_def, tilted_apply_eq_ofReal_integral, h_int_exp]
      simp_rw [hfn]
      rw [← integral_indicator (MeasurableSet.singleton true), integral_twoPointUniformPrior]
      norm_num [Set.indicator]
    have h_contra : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (3 / 4) := by
      rw [← hπ_true, h_eq, hq_true]
    have h_real := congrArg ENNReal.toReal h_contra
    norm_num [ENNReal.toReal_ofReal] at h_real
  refine ⟨twoPointUniformPrior, twoPointUniformPrior, L, x, inferInstance, inferInstance,
    hqStar_prob, hL_pos, ?_, hne, ?_⟩
  · simp [klDiv_self]
  · exact gbiObjective_gibbsPosterior_lt hZ Integrable.of_finite Integrable.of_finite
      (by simp [klDiv_self]) hne

end NonVacuity

/-! ### Model Synthesis -/

section ModelSynthesis

variable {ι Ω : Type*}

/-- Linear pool predictive density `x ↦ ∑ i, w i * p i x` combining component predictive
densities `p i` with weights `w i`. -/
def linearPoolDensity [Fintype ι] (w : ι → ℝ) (p : ι → Ω → ℝ) (x : Ω) : ℝ :=
  ∑ i, w i * p i x

/-- Unfolding equation for `linearPoolDensity`. -/
theorem linearPoolDensity_def [Fintype ι] (w : ι → ℝ) (p : ι → Ω → ℝ) :
    linearPoolDensity w p = fun x ↦ ∑ i, w i * p i x := by rfl

/-- Pointwise evaluation of `linearPoolDensity`. -/
@[simp, grind =]
theorem linearPoolDensity_apply [Fintype ι] (w : ι → ℝ) (p : ι → Ω → ℝ) (x : Ω) :
    linearPoolDensity w p x = ∑ i, w i * p i x := by rfl

/-- Function-space representation `linearPoolDensity w p = ∑ i, w i • p i`. -/
theorem linearPoolDensity_eq_sum_smul [Fintype ι] (w : ι → ℝ) (p : ι → Ω → ℝ) :
    linearPoolDensity w p = ∑ i, w i • p i := by
  ext x
  simp [linearPoolDensity_apply, Finset.sum_apply, smul_eq_mul]

/-- Nonnegativity of `linearPoolDensity w p x` when weights and component densities are
nonnegative. -/
theorem linearPoolDensity_nonneg [Fintype ι] {w : ι → ℝ} {p : ι → Ω → ℝ} {x : Ω}
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i x) :
    0 ≤ linearPoolDensity w p x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hp i)

/-- Linearity of the integral of a linear pool density. -/
theorem integral_linearPoolDensity [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} {w : ι → ℝ} {p : ι → Ω → ℝ}
    (hp_int : ∀ i, Integrable (p i) μ) :
    ∫ x, linearPoolDensity w p x ∂μ = ∑ i, w i * ∫ x, p i x ∂μ := by
  simp_rw [linearPoolDensity_apply]
  rw [integral_finsetSum _ fun i _ ↦ (hp_int i).const_mul (w i)]
  simp_rw [integral_const_mul]

/-- Normalization of `linearPoolDensity w p`: when `∑ i, w i = 1` and each `p i` integrates to `1`
with respect to `μ`, the linear pool density also integrates to `1`. -/
theorem integral_linearPoolDensity_eq_one [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} {w : ι → ℝ} {p : ι → Ω → ℝ}
    (hw : ∑ i, w i = 1) (hp_one : ∀ i, ∫ x, p i x ∂μ = 1) :
    ∫ x, linearPoolDensity w p x ∂μ = 1 := by
  rw [integral_linearPoolDensity fun i ↦ integrable_of_integral_eq_one (hp_one i)]
  simp [hp_one, hw]

/-- Bayesian Model Averaging (BMA) posterior model weight
`p(M_i | D) = w₀ i * mD i / ∑ j, w₀ j * mD j` associated with prior model probability `w₀ i` and
marginal data likelihood `mD i = p(D | M_i)`. -/
noncomputable def bmaWeight [Fintype ι] (w₀ mD : ι → ℝ) (i : ι) : ℝ :=
  w₀ i * mD i / ∑ j, w₀ j * mD j

/-- Unfolding equation for `bmaWeight`. -/
theorem bmaWeight_def [Fintype ι] (w₀ mD : ι → ℝ) :
    bmaWeight w₀ mD = fun i ↦ w₀ i * mD i / ∑ j, w₀ j * mD j := by rfl

/-- Pointwise evaluation of `bmaWeight`. -/
@[simp, grind =]
theorem bmaWeight_apply [Fintype ι] (w₀ mD : ι → ℝ) (i : ι) :
    bmaWeight w₀ mD i = w₀ i * mD i / ∑ j, w₀ j * mD j := by rfl

/-- Nonnegativity of posterior model weights `bmaWeight w₀ mD i` for nonnegative prior weights
`w₀` and marginal likelihoods `mD`. -/
theorem bmaWeight_nonneg [Fintype ι] {w₀ mD : ι → ℝ} {i : ι}
    (hw₀ : ∀ j, 0 ≤ w₀ j) (hmD : ∀ j, 0 ≤ mD j) :
    0 ≤ bmaWeight w₀ mD i := by
  rw [bmaWeight_apply]
  exact div_nonneg (mul_nonneg (hw₀ i) (hmD i))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw₀ j) (hmD j))

/-- Upper bound `bmaWeight w₀ mD i ≤ 1` for nonnegative prior weights `w₀`, nonnegative marginal
likelihoods `mD`, and strictly positive marginal data density `0 < ∑ j, w₀ j * mD j`. -/
theorem bmaWeight_le_one [Fintype ι] {w₀ mD : ι → ℝ} {i : ι}
    (hw₀ : ∀ j, 0 ≤ w₀ j) (hmD : ∀ j, 0 ≤ mD j) (hpos : 0 < ∑ j, w₀ j * mD j) :
    bmaWeight w₀ mD i ≤ 1 := by
  rw [bmaWeight_apply, div_le_one hpos]
  exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw₀ j) (hmD j)) (Finset.mem_univ i)

/-- Posterior model weights `bmaWeight w₀ mD` sum to `1` whenever the marginal data density
`∑ j, w₀ j * mD j` is strictly positive. -/
theorem sum_bmaWeight_eq_one [Fintype ι] {w₀ mD : ι → ℝ}
    (hpos : 0 < ∑ j, w₀ j * mD j) :
    ∑ i, bmaWeight w₀ mD i = 1 := by
  simp_rw [bmaWeight_apply, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- Coherence identity for Bayesian Model Averaging: when `0 < ∑ j, w₀ j * mD j`, weighting
component predictive densities `p i` by `bmaWeight w₀ mD` recovers the conditional predictive
density `(∑ i, w₀ i * (mD i * p i x)) / (∑ j, w₀ j * mD j)` of the joint model-data mixture. -/
theorem linearPoolDensity_bmaWeight_eq_div [Fintype ι]
    {w₀ mD : ι → ℝ} (hpos : 0 < ∑ j, w₀ j * mD j) (p : ι → Ω → ℝ) (x : Ω) :
    linearPoolDensity (bmaWeight w₀ mD) p x =
      (∑ i, w₀ i * (mD i * p i x)) / ∑ j, w₀ j * mD j := by
  have hne : (∑ j, w₀ j * mD j) ≠ 0 := hpos.ne'
  rw [eq_div_iff hne, linearPoolDensity_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bmaWeight_apply]
  calc (w₀ i * mD i / ∑ j, w₀ j * mD j) * p i x * ∑ j, w₀ j * mD j
      = (w₀ i * mD i / ∑ j, w₀ j * mD j) * (∑ j, w₀ j * mD j) * p i x := by ring
    _ = w₀ i * (mD i * p i x) := by
        rw [div_mul_cancel₀ _ hne]
        ring

/-- Normalization of the Bayesian Model Averaging posterior predictive density
`linearPoolDensity (bmaWeight w₀ mD) p`: when `0 < ∑ j, w₀ j * mD j` and every component
predictive density `p i` integrates to `1`, the BMA predictive density integrates to `1`. -/
theorem integral_linearPoolDensity_bmaWeight_eq_one [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} {w₀ mD : ι → ℝ} {p : ι → Ω → ℝ}
    (hpos : 0 < ∑ j, w₀ j * mD j) (hp_one : ∀ i, ∫ x, p i x ∂μ = 1) :
    ∫ x, linearPoolDensity (bmaWeight w₀ mD) p x ∂μ = 1 :=
  integral_linearPoolDensity_eq_one (sum_bmaWeight_eq_one hpos) hp_one

private lemma convex_of_forall_concaveOn {S : Ω → (Ω → ℝ) → ℝ}
    {C : Set (Ω → ℝ)} (hS : ∀ x, ConcaveOn ℝ C (fun f ↦ S x f)) :
    Convex ℝ C := by
  by_cases hΩ : Nonempty Ω
  · obtain ⟨x⟩ := hΩ
    exact (hS x).1
  · rw [not_nonempty_iff] at hΩ
    intro f₁ hf₁ f₂ _ a b _ _ hab
    have h12 : f₁ = f₂ := Subsingleton.elim f₁ f₂
    rw [← h12, ← add_smul, hab, one_smul]
    exact hf₁

/-- Convexity of `f ↦ scoringDivergence μ S g f` on `C` whenever `f ↦ S x f` is concave on `C`
for every `x`, `0 ≤ᵐ[μ] g`, `S x g * g x` is `μ`-integrable, and `S x f * g x` is `μ`-integrable
for all `f ∈ C`. -/
theorem convexOn_scoringDivergence [MeasurableSpace Ω]
    {μ : Measure Ω} {S : Ω → (Ω → ℝ) → ℝ} {g : Ω → ℝ} {C : Set (Ω → ℝ)}
    (hS : ∀ x, ConcaveOn ℝ C (fun f ↦ S x f))
    (hg : 0 ≤ᵐ[μ] g)
    (hg_int : Integrable (fun x ↦ S x g * g x) μ)
    (h_int : ∀ f ∈ C, Integrable (fun x ↦ S x f * g x) μ) :
    ConvexOn ℝ C (fun f ↦ scoringDivergence μ S g f) := by
  refine ⟨convex_of_forall_concaveOn hS, fun f₁ hf₁ f₂ hf₂ a b ha hb hab ↦ ?_⟩
  have h_ae : ∀ᵐ x ∂μ, a * (S x f₁ * g x) + b * (S x f₂ * g x) ≤
      S x (a • f₁ + b • f₂) * g x := by
    filter_upwards [hg] with x hgx
    have hconc := (hS x).2 hf₁ hf₂ ha hb hab
    simp only [smul_eq_mul] at hconc
    calc a * (S x f₁ * g x) + b * (S x f₂ * g x)
        = (a * S x f₁ + b * S x f₂) * g x := by ring
      _ ≤ S x (a • f₁ + b • f₂) * g x := mul_le_mul_of_nonneg_right hconc hgx
  have h_int_comb : Integrable (fun x ↦ S x (a • f₁ + b • f₂) * g x) μ :=
    h_int _ ((convex_of_forall_concaveOn hS) hf₁ hf₂ ha hb hab)
  have h_int_le : a * ∫ x, S x f₁ * g x ∂μ + b * ∫ x, S x f₂ * g x ∂μ ≤
      ∫ x, S x (a • f₁ + b • f₂) * g x ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((h_int f₁ hf₁).const_mul a) ((h_int f₂ hf₂).const_mul b)]
    exact integral_mono_ae ((h_int f₁ hf₁).const_mul a |>.add ((h_int f₂ hf₂).const_mul b))
      h_int_comb h_ae
  dsimp only
  rw [scoringDivergence_eq_integral_sub hg_int h_int_comb,
    scoringDivergence_eq_integral_sub hg_int (h_int f₁ hf₁),
    scoringDivergence_eq_integral_sub hg_int (h_int f₂ hf₂),
    integral_sub hg_int h_int_comb,
    integral_sub hg_int (h_int f₁ hf₁),
    integral_sub hg_int (h_int f₂ hf₂)]
  simp only [smul_eq_mul]
  calc (∫ x, S x g * g x ∂μ) - ∫ x, S x (a • f₁ + b • f₂) * g x ∂μ
      ≤ (∫ x, S x g * g x ∂μ) - (a * ∫ x, S x f₁ * g x ∂μ + b * ∫ x, S x f₂ * g x ∂μ) :=
        sub_le_sub_left h_int_le _
    _ = a * ((∫ x, S x g * g x ∂μ) - ∫ x, S x f₁ * g x ∂μ) +
          b * ((∫ x, S x g * g x ∂μ) - ∫ x, S x f₂ * g x ∂μ) := by
        calc (∫ x, S x g * g x ∂μ) - (a * ∫ x, S x f₁ * g x ∂μ + b * ∫ x, S x f₂ * g x ∂μ)
            = (a + b) * (∫ x, S x g * g x ∂μ) -
                (a * ∫ x, S x f₁ * g x ∂μ + b * ∫ x, S x f₂ * g x ∂μ) := by
              rw [hab, one_mul]
          _ = a * ((∫ x, S x g * g x ∂μ) - ∫ x, S x f₁ * g x ∂μ) +
                b * ((∫ x, S x g * g x ∂μ) - ∫ x, S x f₂ * g x ∂μ) := by ring

private lemma integrable_sum_fn [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Convexity of scoring divergence under linear pooling**: when `f ↦ S x f` is concave on `C`
for every `x`, `0 ≤ᵐ[μ] g`, and all expected scores are `μ`-integrable, the divergence from `g` to
any convex linear pool `linearPoolDensity w p` is bounded above by the `w`-weighted average of
component divergences. -/
theorem scoringDivergence_linearPoolDensity_convex [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} {S : Ω → (Ω → ℝ) → ℝ} {g : Ω → ℝ} {C : Set (Ω → ℝ)}
    {w : ι → ℝ} {p : ι → Ω → ℝ}
    (hS : ∀ x, ConcaveOn ℝ C (fun f ↦ S x f))
    (hg : 0 ≤ᵐ[μ] g)
    (hg_int : Integrable (fun x ↦ S x g * g x) μ)
    (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1)
    (hp : ∀ i, p i ∈ C)
    (hp_int : ∀ i, Integrable (fun x ↦ S x (p i) * g x) μ)
    (hpool_int : Integrable (fun x ↦ S x (linearPoolDensity w p) * g x) μ) :
    scoringDivergence μ S g (linearPoolDensity w p) ≤
      ∑ i, w i * scoringDivergence μ S g (p i) := by
  have h_ae : ∀ᵐ x ∂μ, ∑ i, w i * (S x (p i) * g x) ≤
      S x (linearPoolDensity w p) * g x := by
    filter_upwards [hg] with x hgx
    have hneg := ConvexOn.map_sum_le (hS x).neg (t := Finset.univ)
      (fun i _ ↦ hw0 i) hw1 (fun i _ ↦ hp i)
    rw [← linearPoolDensity_eq_sum_smul] at hneg
    simp only [Pi.neg_apply, smul_eq_mul, mul_neg, Finset.sum_neg_distrib,
      neg_le_neg_iff] at hneg
    calc ∑ i, w i * (S x (p i) * g x)
        = (∑ i, w i * S x (p i)) * g x := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ ≤ S x (linearPoolDensity w p) * g x := mul_le_mul_of_nonneg_right hneg hgx
  have h_int_sum : Integrable (fun x ↦ ∑ i, w i * (S x (p i) * g x)) μ :=
    integrable_sum_fn Finset.univ fun i _ ↦ (hp_int i).const_mul (w i)
  have h_int_le : ∑ i, w i * ∫ x, S x (p i) * g x ∂μ ≤
      ∫ x, S x (linearPoolDensity w p) * g x ∂μ := by
    have hmono := integral_mono_ae h_int_sum hpool_int h_ae
    rw [integral_finsetSum _ fun i _ ↦ (hp_int i).const_mul (w i)] at hmono
    simpa only [integral_const_mul] using hmono
  calc scoringDivergence μ S g (linearPoolDensity w p)
      = (∫ x, S x g * g x ∂μ) - ∫ x, S x (linearPoolDensity w p) * g x ∂μ := by
        rw [scoringDivergence_eq_integral_sub hg_int hpool_int, integral_sub hg_int hpool_int]
    _ ≤ (∫ x, S x g * g x ∂μ) - ∑ i, w i * ∫ x, S x (p i) * g x ∂μ :=
        sub_le_sub_left h_int_le _
    _ = ∑ i, w i * ((∫ x, S x g * g x ∂μ) - ∫ x, S x (p i) * g x ∂μ) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
    _ = ∑ i, w i * scoringDivergence μ S g (p i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [scoringDivergence_eq_integral_sub hg_int (hp_int i), integral_sub hg_int (hp_int i)]

end ModelSynthesis

end Papers.arxiv_2309_05529
