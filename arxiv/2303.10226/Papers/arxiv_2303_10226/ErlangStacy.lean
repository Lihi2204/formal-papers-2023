module

/- Source paper attribution (adapted work):
   Adapted from: Pavlina K. Jordanova, Mladen Savov, Assen Tchorbadjieff, and Milan Stehlík,
   "Mixed Poisson process with Stacy mixing variable - Working version",
   arXiv:2303.10226 (v1), https://arxiv.org/abs/2303.10226.
   Copyright (c) 2023 Pavlina K. Jordanova, Mladen Savov, Assen Tchorbadjieff, Milan Stehlík,
   licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: provided "as-is" without warranties of any kind (CC BY 4.0, Sec. 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2303_10226.ExpStacy
public import TauCeti.Probability.Distributions.BetaPrime.Basic

import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.BetaPrime.Gamma
import TauCeti.Probability.Distributions.BetaPrime.Moments

/-!
# Multivariate Exp-Stacy-II and Erlang-Stacy Distributions, Moments, and Beta-Prime Specialization

Formalization of the second half of Section 2 (*Exp-Stacy and Erlang-Stacy Distributions*,
lines 207–305: Definitions 3 and 4, Theorem 2(a)–(g), and the `c = 1` multivariate and Beta-prime
specializations) of Jordanova, Savov, Tchorbadjieff, and Stehlík, *Mixed Poisson process with
Stacy mixing variable - Working version* (`arXiv:2303.10226v1`).

## Main declarations

* `Papers.arxiv_2303_10226.multivariateExpStacyIIPDFReal`,
  `Papers.arxiv_2303_10226.multivariateExpStacyIIPDF`,
  `Papers.arxiv_2303_10226.multivariateExpStacyIIMeasure`,
  `Papers.arxiv_2303_10226.snd_compProd_iidExpRateKernel_stacyMeasure`,
  `Papers.arxiv_2303_10226.isProbabilityMeasure_multivariateExpStacyIIMeasure`,
  `Papers.arxiv_2303_10226.multivariateExpStacyIIPDFReal_one_right`: multivariate Exp-Stacy-II
  density,
  measure, mixture representation, and `c = 1` rising-factorial closed form.
* `Papers.arxiv_2303_10226.erlangStacyPDFReal`, `Papers.arxiv_2303_10226.erlangStacyPDF`,
  `Papers.arxiv_2303_10226.erlangStacyMeasure`,
  `Papers.arxiv_2303_10226.erlangStacyMeasure_one_left`,
  `Papers.arxiv_2303_10226.bind_gammaMeasure_stacyMeasure`,
  `Papers.arxiv_2303_10226.isProbabilityMeasure_erlangStacyMeasure`: Erlang-Stacy density,
  measure,
  `n = 1` reduction to `expStacyMeasure`, and Gamma-mixture representation.
* `Papers.arxiv_2303_10226.hasLaw_multivariateExpStacyIIMeasure_of_hasCondDistrib`,
  `Papers.arxiv_2303_10226.hasLaw_coord_expStacyMeasure_of_hasCondDistrib`,
  `Papers.arxiv_2303_10226.identDistrib_div_of_hasCondDistrib_iidExpRateKernel`: multivariate law,
  coordinate marginals, and i.i.d. exponential quotient representation.
* `Papers.arxiv_2303_10226.hasLaw_sum_erlangStacyMeasure_of_hasCondDistrib`,
  `Papers.arxiv_2303_10226.integrable_id_erlangStacyMeasure_iff`,
  `Papers.arxiv_2303_10226.integrable_sum_of_hasCondDistrib_iidExpRateKernel_iff`,
  `Papers.arxiv_2303_10226.integral_sum_of_hasCondDistrib_iidExpRateKernel`,
  `Papers.arxiv_2303_10226.lintegral_sum_eq_top_of_hasCondDistrib_iidExpRateKernel`,
  `Papers.arxiv_2303_10226.variance_sum_of_hasCondDistrib_iidExpRateKernel`: Erlang-Stacy sum law,
  sharp mean/variance criteria and formulas, and boundary divergence.
* `Papers.arxiv_2303_10226.identDistrib_sum_div_of_hasCondDistrib_iidExpRateKernel`,
  `Papers.arxiv_2303_10226.identDistrib_sum_gamma_div_of_hasCondDistrib_iidExpRateKernel`,
  `Papers.arxiv_2303_10226.erlangStacyMeasure_map_const_mul`,
  `Papers.arxiv_2303_10226.hasLaw_const_mul_sum_erlangStacyMeasure_of_hasCondDistrib`: sum and
  Gamma
  quotient representations and positive scaling.
* `Papers.arxiv_2303_10226.erlangStacyMeasure_map_div_eq_betaPrimeMeasure`,
  `Papers.arxiv_2303_10226.erlangStacyPDFReal_one_right`,
  `Papers.arxiv_2303_10226.integral_id_erlangStacyMeasure_one_right`,
  `Papers.arxiv_2303_10226.variance_id_erlangStacyMeasure_one_right`: `c = 1` Beta-prime
  specialization.
* `Papers.arxiv_2303_10226.exists_erlangStacy_model_witness`,
  `Papers.arxiv_2303_10226.lintegral_id_erlangStacyMeasure_one_boundary`,
  `Papers.arxiv_2303_10226.lintegral_sq_erlangStacyMeasure_two_boundary`: intended-domain witness
  and
  boundary divergence counterexamples.

## Source correspondence

* `arXiv_2023.tex` (`arXiv:2303.10226v1`, Section 2, lines 207–305):
  - Definition 3 (`\label{Def:3}`, `\label{MultivariateExpStacyDensityII}`,
    `\label{MultivariateExpStacyDensityIIc=1}`, lines 207–222):
    `Papers.arxiv_2303_10226.multivariateExpStacyIIPDFReal`,
    `Papers.arxiv_2303_10226.multivariateExpStacyIIPDF`,
    `Papers.arxiv_2303_10226.multivariateExpStacyIIMeasure`,
    `Papers.arxiv_2303_10226.snd_compProd_iidExpRateKernel_stacyMeasure`,
    `Papers.arxiv_2303_10226.multivariateExpStacyIIPDFReal_one_right`.
  - Definition 4 (`\label{Def:4}`, `\label{ErlStacyDensity}`, lines 224–232):
    `Papers.arxiv_2303_10226.erlangStacyPDFReal`, `Papers.arxiv_2303_10226.erlangStacyPDF`,
    `Papers.arxiv_2303_10226.erlangStacyMeasure`,
    `Papers.arxiv_2303_10226.erlangStacyMeasure_one_left`,
    `Papers.arxiv_2303_10226.bind_gammaMeasure_stacyMeasure`,
    `Papers.arxiv_2303_10226.isProbabilityMeasure_erlangStacyMeasure`.
  - Theorem 2(a)–(g) and `c = 1` Beta-prime notes (lines 249–305):
    `Papers.arxiv_2303_10226.hasLaw_multivariateExpStacyIIMeasure_of_hasCondDistrib`,
    `Papers.arxiv_2303_10226.hasLaw_coord_expStacyMeasure_of_hasCondDistrib`,
    `Papers.arxiv_2303_10226.identDistrib_div_of_hasCondDistrib_iidExpRateKernel`,
    `Papers.arxiv_2303_10226.hasLaw_sum_erlangStacyMeasure_of_hasCondDistrib`,
    `Papers.arxiv_2303_10226.integrable_sum_of_hasCondDistrib_iidExpRateKernel_iff`,
    `Papers.arxiv_2303_10226.integral_sum_of_hasCondDistrib_iidExpRateKernel`,
    `Papers.arxiv_2303_10226.variance_sum_of_hasCondDistrib_iidExpRateKernel`,
    `Papers.arxiv_2303_10226.identDistrib_sum_div_of_hasCondDistrib_iidExpRateKernel`,
    `Papers.arxiv_2303_10226.identDistrib_sum_gamma_div_of_hasCondDistrib_iidExpRateKernel`,
    `Papers.arxiv_2303_10226.hasLaw_const_mul_sum_erlangStacyMeasure_of_hasCondDistrib`,
    `Papers.arxiv_2303_10226.erlangStacyMeasure_map_div_eq_betaPrimeMeasure`,
    `Papers.arxiv_2303_10226.erlangStacyPDFReal_one_right`,
    `Papers.arxiv_2303_10226.integral_id_erlangStacyMeasure_one_right`,
    `Papers.arxiv_2303_10226.variance_id_erlangStacyMeasure_one_right`.

## Formalization notes

One minor boundary discrepancy in `arXiv:2303.10226v1` (lines 256–257) is repaired and accompanied
by concrete counterexamples:
* **Theorem 2(d) (lines 256–257)**: weak inequalities `1 / c ≤ α` for `𝔼[T_n]` and
  `max(1 / c, 2 / c) ≤ α` for `𝔻[T_n]` diverge at the equality boundary (`α = 1 / c` and
  `α = 2 / c`, whereas line 302 correctly uses strict `α > 1` and `α > 2` at `c = 1`); the sharp
  conditions are `1 / c < α` and `max(1 / c, 2 / c) < α`, witnessed by
  `lintegral_id_erlangStacyMeasure_one_boundary` and
  `lintegral_sq_erlangStacyMeasure_two_boundary`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2303_10226

open ProbabilityTheory

/-! ### 1. Multivariate Exp-Stacy distribution of the second kind -/

private lemma Gamma_add_nat_eq_prod {α : ℝ} (hα : 0 < α) :
    ∀ k : ℕ, Real.Gamma (α + (k : ℝ)) = (∏ j ∈ Finset.range k, (α + (j : ℝ))) * Real.Gamma α
  | 0 => by simp
  | k + 1 => by
      have hk : 0 < α + (k : ℝ) := by positivity
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hk.ne',
        Gamma_add_nat_eq_prod hα k, Finset.prod_range_succ]
      ring

/-- Joint probability density function of the `k`-variate Exp-Stacy distribution of the second kind
`Exp-Stacy-II(α, β; c)` on `Fin k → ℝ`:
`|c| / (β ^ k * Γ(α)) * Z_{-c}^{-c * α - k}((∑ i, t i) / β)` when `0 < k`, `0 < α`, `0 < β`,
`c ≠ 0`, and `∀ i, 0 < t i`, and `0` otherwise. -/
@[pp_nodot]
def multivariateExpStacyIIPDFReal (k : ℕ) (α β c : ℝ) (t : Fin k → ℝ) : ℝ :=
  if 0 < k ∧ 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ (∀ i, 0 < t i) then
    |c| / (β ^ k * Real.Gamma α) * Real.kratzel (-c) (-c * α - (k : ℝ)) ((∑ i, t i) / β)
  else 0

/-- Unfolds `Papers.arxiv_2303_10226.multivariateExpStacyIIPDFReal`. -/
theorem multivariateExpStacyIIPDFReal_def (k : ℕ) (α β c : ℝ) (t : Fin k → ℝ) :
    multivariateExpStacyIIPDFReal k α β c t =
      if 0 < k ∧ 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ (∀ i, 0 < t i) then
        |c| / (β ^ k * Real.Gamma α) * Real.kratzel (-c) (-c * α - (k : ℝ)) ((∑ i, t i) / β)
      else 0 := by rfl

@[simp, grind =]
theorem multivariateExpStacyIIPDFReal_of_pos {k : ℕ} {α β c : ℝ} {t : Fin k → ℝ} (hk : 0 < k)
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (ht : ∀ i, 0 < t i) :
    multivariateExpStacyIIPDFReal k α β c t =
      |c| / (β ^ k * Real.Gamma α) * Real.kratzel (-c) (-c * α - (k : ℝ)) ((∑ i, t i) / β) := by
  simp [multivariateExpStacyIIPDFReal_def, hk, hα, hβ, hc, ht]

/-- `multivariateExpStacyIIPDFReal` is nonnegative everywhere. -/
theorem multivariateExpStacyIIPDFReal_nonneg (k : ℕ) (α β c : ℝ) (t : Fin k → ℝ) :
    0 ≤ multivariateExpStacyIIPDFReal k α β c t := by
  rw [multivariateExpStacyIIPDFReal_def]
  split_ifs with h
  · obtain ⟨_, hα, hβ, _, _⟩ := h
    exact mul_nonneg
      (div_nonneg (abs_nonneg c) (mul_pos (pow_pos hβ k) (Real.Gamma_pos_of_pos hα)).le)
      (Real.kratzel_nonneg _ _ _)
  · exact le_rfl

@[fun_prop]
theorem measurable_multivariateExpStacyIIPDFReal (k : ℕ) (α β c : ℝ) :
    Measurable (multivariateExpStacyIIPDFReal k α β c) := by
  unfold multivariateExpStacyIIPDFReal
  have hp : MeasurableSet {t : Fin k → ℝ | ∀ i, 0 < t i} := by
    rw [show {t : Fin k → ℝ | ∀ i, 0 < t i} = ⋂ i : Fin k, {t | 0 < t i} by ext; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)
  have hs : MeasurableSet {t : Fin k → ℝ | 0 < k ∧ 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ ∀ i, 0 < t i} :=
    (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter hp)))
  have hsum : Measurable (fun t : Fin k → ℝ ↦ (∑ i, t i) / β) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).div_const β
  exact Measurable.ite hs
    (measurable_const.mul ((Real.measurable_kratzel (-c) (-c * α - (k : ℝ))).comp hsum))
    measurable_const

/-- Extended nonnegative density of `Exp-Stacy-II(α, β; c)` on `Fin k → ℝ`. -/
@[pp_nodot]
def multivariateExpStacyIIPDF (k : ℕ) (α β c : ℝ) (t : Fin k → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (multivariateExpStacyIIPDFReal k α β c t)

/-- Unfolds `Papers.arxiv_2303_10226.multivariateExpStacyIIPDF`. -/
theorem multivariateExpStacyIIPDF_def (k : ℕ) (α β c : ℝ) (t : Fin k → ℝ) :
    multivariateExpStacyIIPDF k α β c t =
      ENNReal.ofReal (multivariateExpStacyIIPDFReal k α β c t) := by rfl

@[fun_prop]
theorem measurable_multivariateExpStacyIIPDF (k : ℕ) (α β c : ℝ) :
    Measurable (multivariateExpStacyIIPDF k α β c) :=
  (measurable_multivariateExpStacyIIPDFReal k α β c).ennreal_ofReal

/-- Probability measure of the `k`-variate Exp-Stacy-II distribution on `Fin k → ℝ`. -/
@[pp_nodot]
def multivariateExpStacyIIMeasure (k : ℕ) (α β c : ℝ) : Measure (Fin k → ℝ) :=
  volume.withDensity (multivariateExpStacyIIPDF k α β c)

/-- Unfolds `Papers.arxiv_2303_10226.multivariateExpStacyIIMeasure`. -/
theorem multivariateExpStacyIIMeasure_def (k : ℕ) (α β c : ℝ) :
    multivariateExpStacyIIMeasure k α β c =
      volume.withDensity (multivariateExpStacyIIPDF k α β c) := by rfl

/-- Mixture representation: `(stacyMeasure α β c ⊗ₘ iidExpRateKernel k).snd =
multivariateExpStacyIIMeasure k α β c` for `0 < k`, `0 < α`, `0 < β`, and `c ≠ 0`. -/
theorem snd_compProd_iidExpRateKernel_stacyMeasure {k : ℕ} {α β c : ℝ} (hk : 0 < k)
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) :
    (stacyMeasure α β c ⊗ₘ iidExpRateKernel k).snd = multivariateExpStacyIIMeasure k α β c := by
  have hμ : stacyMeasure α β c = volume.withDensity (ENNReal.ofReal ∘ stacyPDFReal α β c) :=
    (stacyMeasure_eq_withDensity α β c).trans (by rw [funext (stacyPDF_def α β c)]; rfl)
  rw [snd_compProd_iidExpRateKernel hk hμ (measurable_stacyPDFReal α β c)
      (stacyPDFReal_nonneg α β c) (fun x hx ↦ stacyPDFReal_of_nonpos hx),
    multivariateExpStacyIIMeasure_def]
  refine withDensity_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [multivariateExpStacyIIPDF_def]
  congr 1
  by_cases ht : ∀ i, 0 < t i
  · have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
    have hsum : 0 < ∑ i : Fin k, t i := Finset.sum_pos (fun i _ ↦ ht i) Finset.univ_nonempty
    rw [ite_eq_left ht, multivariateExpStacyIIPDFReal_of_pos hk hα hβ hc ht]
    have hcongr : ∫ x in Ioi (0 : ℝ), x ^ k * Real.exp (-(x * ∑ i, t i)) * stacyPDFReal α β c x =
        |c| * β ^ (c * α) / Real.Gamma α *
          ∫ x in Ioi (0 : ℝ),
            x ^ (c * α + (k : ℝ) - 1) * Real.exp (-((β * x) ^ c) - (∑ i, t i) * x) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      rw [stacyPDFReal_of_pos hα hβ hc hx]
      have hxpow : x ^ k * x ^ (c * α - 1) = x ^ (c * α + (k : ℝ) - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hx]; congr 1; ring
      have hexp : Real.exp (-(x * ∑ i, t i)) * Real.exp (-((β * x) ^ c)) =
          Real.exp (-((β * x) ^ c) - (∑ i, t i) * x) := by rw [← Real.exp_add]; congr 1; ring
      calc x ^ k * Real.exp (-(x * ∑ i, t i)) *
            (|c| * β ^ (c * α) / Real.Gamma α * x ^ (c * α - 1) * Real.exp (-((β * x) ^ c)))
          = |c| * β ^ (c * α) / Real.Gamma α * (x ^ k * x ^ (c * α - 1)) *
              (Real.exp (-(x * ∑ i, t i)) * Real.exp (-((β * x) ^ c))) := by ring
        _ = |c| * β ^ (c * α) / Real.Gamma α *
              (x ^ (c * α + (k : ℝ) - 1) * Real.exp (-((β * x) ^ c) - (∑ i, t i) * x)) := by
            rw [hxpow, hexp]; ring
    rw [hcongr, Real.integral_Ioi_stacy_laplace_nat hα hβ hc k hsum]
    have hbp : β ^ (c * α) * β ^ (-(c * α + (k : ℝ))) = (β ^ k)⁻¹ := by
      rw [← Real.rpow_add hβ, show c * α + -(c * α + (k : ℝ)) = -(k : ℝ) by ring,
        Real.rpow_neg hβ.le, Real.rpow_natCast]
    calc |c| * β ^ (c * α) / Real.Gamma α *
          (β ^ (-(c * α + (k : ℝ))) * Real.kratzel (-c) (-c * α - (k : ℝ)) ((∑ i, t i) / β))
        = |c| / Real.Gamma α * (β ^ (c * α) * β ^ (-(c * α + (k : ℝ)))) *
            Real.kratzel (-c) (-c * α - (k : ℝ)) ((∑ i, t i) / β) := by ring
      _ = |c| / (β ^ k * Real.Gamma α) *
            Real.kratzel (-c) (-c * α - (k : ℝ)) ((∑ i, t i) / β) := by rw [hbp]; ring
  · rw [ite_eq_right ht, multivariateExpStacyIIPDFReal_def, ite_eq_right fun h ↦ ht h.2.2.2.2]

/-- `multivariateExpStacyIIMeasure k α β c` is a probability measure for `0 < k`, `0 < α`, `0 < β`,
and `c ≠ 0`. -/
theorem isProbabilityMeasure_multivariateExpStacyIIMeasure {k : ℕ} {α β c : ℝ} (hk : 0 < k)
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) :
    IsProbabilityMeasure (multivariateExpStacyIIMeasure k α β c) := by
  have hst : IsProbabilityMeasure (stacyMeasure α β c) := isProbabilityMeasure_stacyMeasure hα hβ hc
  rw [← snd_compProd_iidExpRateKernel_stacyMeasure hk hα hβ hc]
  infer_instance

/-- Closed form of `multivariateExpStacyIIPDFReal` at `c = 1`: for `0 < k`, `0 < α`, `0 < β`, and
`∀ i, 0 < t i`,
`multivariateExpStacyIIPDFReal k α β 1 t =
  (∏ j ∈ Finset.range k, (α + j)) * β ^ α / (β + ∑ i, t i) ^ (α + k)`. -/
theorem multivariateExpStacyIIPDFReal_one_right {k : ℕ} {α β : ℝ} {t : Fin k → ℝ} (hk : 0 < k)
    (hα : 0 < α) (hβ : 0 < β) (ht : ∀ i, 0 < t i) :
    multivariateExpStacyIIPDFReal k α β 1 t =
      (∏ j ∈ Finset.range k, (α + (j : ℝ))) * β ^ α / (β + ∑ i, t i) ^ (α + (k : ℝ)) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hsum : 0 < ∑ i : Fin k, t i := Finset.sum_pos (fun i _ ↦ ht i) Finset.univ_nonempty
  have htβ : -1 < (∑ i, t i) / β := by linarith [div_pos hsum hβ]
  have hν : -(α + (k : ℝ)) < 0 := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  rw [multivariateExpStacyIIPDFReal_of_pos hk hα hβ one_ne_zero ht, abs_one,
    show (-1 : ℝ) * α - (k : ℝ) = -(α + (k : ℝ)) by ring,
    Real.kratzel_neg_one_left htβ hν, neg_neg, Gamma_add_nat_eq_prod hα k]
  have h1t : 1 + (∑ i, t i) / β = (β + ∑ i, t i) / β := by field_simp [hβ.ne']
  have hpow : ((β + ∑ i, t i) / β) ^ (-(α + (k : ℝ))) =
      β ^ (α + (k : ℝ)) / (β + ∑ i, t i) ^ (α + (k : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) hβ.le, inv_div]
  have hb : β ^ (α + (k : ℝ)) = β ^ α * β ^ k := by rw [Real.rpow_add hβ, Real.rpow_natCast]
  rw [h1t, hpow, hb]
  field_simp [(pow_pos hβ k).ne', (Real.Gamma_pos_of_pos hα).ne',
    (Real.rpow_pos_of_pos (by positivity : 0 < β + ∑ i, t i) (α + (k : ℝ))).ne']

/-! ### 2. Erlang-Stacy distribution and Gamma-mixture bridge -/

/-- Probability density function of the Erlang-Stacy distribution `Erlang-St(n; α, β; c)`:
`t ^ (n - 1) * |c| / ((n - 1)! * β ^ n * Γ(α)) * Z_{-c}^{-c * α - n}(t / β)` for `0 < n`, `0 < α`,
`0 < β`, `c ≠ 0`, and `0 < t`, and `0` otherwise. -/
@[pp_nodot]
def erlangStacyPDFReal (n : ℕ) (α β c t : ℝ) : ℝ :=
  if 0 < n ∧ 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < t then
    t ^ (n - 1) * |c| / (((n - 1).factorial : ℝ) * β ^ n * Real.Gamma α) *
      Real.kratzel (-c) (-c * α - (n : ℝ)) (t / β)
  else 0

/-- Unfolds `Papers.arxiv_2303_10226.erlangStacyPDFReal`. -/
theorem erlangStacyPDFReal_def (n : ℕ) (α β c t : ℝ) :
    erlangStacyPDFReal n α β c t =
      if 0 < n ∧ 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < t then
        t ^ (n - 1) * |c| / (((n - 1).factorial : ℝ) * β ^ n * Real.Gamma α) *
          Real.kratzel (-c) (-c * α - (n : ℝ)) (t / β)
      else 0 := by rfl

@[simp, grind =]
theorem erlangStacyPDFReal_of_pos {n : ℕ} {α β c t : ℝ} (hn : 0 < n) (hα : 0 < α) (hβ : 0 < β)
    (hc : c ≠ 0) (ht : 0 < t) :
    erlangStacyPDFReal n α β c t =
      t ^ (n - 1) * |c| / (((n - 1).factorial : ℝ) * β ^ n * Real.Gamma α) *
        Real.kratzel (-c) (-c * α - (n : ℝ)) (t / β) := by
  simp [erlangStacyPDFReal_def, hn, hα, hβ, hc, ht]

@[simp, grind =]
theorem erlangStacyPDFReal_of_nonpos {n : ℕ} {α β c t : ℝ} (ht : t ≤ 0) :
    erlangStacyPDFReal n α β c t = 0 := by
  simp [erlangStacyPDFReal_def, not_lt.mpr ht]

/-- `erlangStacyPDFReal` is nonnegative everywhere. -/
theorem erlangStacyPDFReal_nonneg (n : ℕ) (α β c t : ℝ) : 0 ≤ erlangStacyPDFReal n α β c t := by
  rw [erlangStacyPDFReal_def]
  split_ifs with h
  · obtain ⟨_, hα, hβ, _, ht⟩ := h
    have hden : 0 < ((n - 1).factorial : ℝ) * β ^ n * Real.Gamma α :=
      mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos hβ n))
        (Real.Gamma_pos_of_pos hα)
    exact mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg ht.le _) (abs_nonneg c)) hden.le)
      (Real.kratzel_nonneg _ _ _)
  · exact le_rfl

@[fun_prop]
theorem measurable_erlangStacyPDFReal (n : ℕ) (α β c : ℝ) :
    Measurable (erlangStacyPDFReal n α β c) := by
  unfold erlangStacyPDFReal
  have hs : MeasurableSet {t : ℝ | 0 < n ∧ 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < t} :=
    (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter measurableSet_Ioi)))
  exact Measurable.ite hs (by fun_prop) measurable_const

/-- Extended nonnegative density of `Erlang-St(n; α, β; c)`. -/
@[pp_nodot]
def erlangStacyPDF (n : ℕ) (α β c t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (erlangStacyPDFReal n α β c t)

/-- Unfolds `Papers.arxiv_2303_10226.erlangStacyPDF`. -/
theorem erlangStacyPDF_def (n : ℕ) (α β c t : ℝ) :
    erlangStacyPDF n α β c t = ENNReal.ofReal (erlangStacyPDFReal n α β c t) := by rfl

@[fun_prop]
theorem measurable_erlangStacyPDF (n : ℕ) (α β c : ℝ) : Measurable (erlangStacyPDF n α β c) :=
  (measurable_erlangStacyPDFReal n α β c).ennreal_ofReal

/-- Probability measure of the Erlang-Stacy distribution `Erlang-St(n; α, β; c)` on `ℝ`. -/
@[pp_nodot]
def erlangStacyMeasure (n : ℕ) (α β c : ℝ) : Measure ℝ :=
  volume.withDensity (erlangStacyPDF n α β c)

/-- Unfolds `Papers.arxiv_2303_10226.erlangStacyMeasure`. -/
theorem erlangStacyMeasure_def (n : ℕ) (α β c : ℝ) :
    erlangStacyMeasure n α β c = volume.withDensity (erlangStacyPDF n α β c) := by rfl

/-- `erlangStacyMeasure n α β c` is atomless (`NullSingletonClass`). -/
instance instNullSingletonClassErlangStacyMeasure (n : ℕ) (α β c : ℝ) :
    NullSingletonClass (erlangStacyMeasure n α β c) := by
  rw [erlangStacyMeasure_def]; infer_instance

/-- Almost every sample from `erlangStacyMeasure n α β c` lies in `(0, ∞)`. -/
theorem ae_pos_erlangStacyMeasure (n : ℕ) (α β c : ℝ) :
    ∀ᵐ t ∂erlangStacyMeasure n α β c, 0 < t := by
  rw [erlangStacyMeasure_def, ae_withDensity_iff (measurable_erlangStacyPDF n α β c)]
  refine ae_of_all _ fun t ht ↦ ?_
  by_contra hle
  rw [erlangStacyPDF_def, erlangStacyPDFReal_of_nonpos (not_lt.mp hle), ENNReal.ofReal_zero] at ht
  exact ht rfl

@[simp, grind =]
theorem erlangStacyPDFReal_one_left (α β c t : ℝ) :
    erlangStacyPDFReal 1 α β c t = expStacyPDFReal α β c t := by
  rw [erlangStacyPDFReal_def, expStacyPDFReal_def]
  simp only [zero_lt_one, true_and, tsub_self, pow_zero, one_mul, Nat.factorial_zero,
    Nat.cast_one, pow_one]

/-- At `n = 1`, `erlangStacyMeasure 1 α β c` coincides with `expStacyMeasure α β c`. -/
@[simp, grind =]
theorem erlangStacyMeasure_one_left (α β c : ℝ) :
    erlangStacyMeasure 1 α β c = expStacyMeasure α β c := by
  have heq : erlangStacyPDF 1 α β c = expStacyPDF α β c :=
    funext fun t ↦ by rw [erlangStacyPDF_def, expStacyPDF_def, erlangStacyPDFReal_one_left]
  rw [erlangStacyMeasure_def, expStacyMeasure_def, heq]

private lemma gammaRateKernel_apply {n : ℕ} (hn : 0 < n) (x : ℝ) :
    ((iidExpRateKernel n).map (fun v ↦ ∑ i : Fin n, v i)) x =
      if 0 < x then gammaMeasure n x else Measure.dirac 0 := by
  have hmsum : Measurable (fun v : Fin n → ℝ ↦ ∑ i : Fin n, v i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  rw [Kernel.map_apply _ hmsum]
  by_cases hx : 0 < x
  · rw [ite_eq_left hx, map_sum_iidExpRateKernel hn hx]
  · rw [ite_eq_right hx, iidExpRateKernel_of_nonpos n (not_lt.mp hx),
      Measure.map_dirac' hmsum 0]
    simp

/-- Gamma-mixture representation: mixing `x ↦ gammaMeasure n x` (`x > 0`) over `stacyMeasure α β c`
yields `erlangStacyMeasure n α β c`. -/
theorem bind_gammaMeasure_stacyMeasure {n : ℕ} {α β c : ℝ} (hn : 0 < n) (hα : 0 < α)
    (hβ : 0 < β) (hc : c ≠ 0) :
    (stacyMeasure α β c).bind (fun x ↦ if 0 < x then gammaMeasure n x else Measure.dirac 0) =
      erlangStacyMeasure n α β c := by
  let κ : Kernel ℝ ℝ := (iidExpRateKernel n).map (fun v ↦ ∑ i : Fin n, v i)
  have hκ_eq : (fun x : ℝ ↦ if 0 < x then gammaMeasure n x else Measure.dirac 0) = κ :=
    funext fun x ↦ (gammaRateKernel_apply hn x).symm
  have hst_int : Integrable (stacyPDFReal α β c) volume :=
    TauCeti.Probability.integrable_of_eq_withDensity
      ((stacyMeasure_eq_withDensity α β c).trans (by rw [funext (stacyPDF_def α β c)]))
      (measurable_stacyPDFReal α β c).aemeasurable
      (ae_of_all _ (stacyPDFReal_nonneg α β c))
  have hΓn : Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simpa [Nat.add_sub_cancel] using Real.Gamma_nat_eq_factorial m
  let G : ℝ → ℝ → ℝ≥0∞ := fun x t ↦ ENNReal.ofReal
    (if 0 < x ∧ 0 < t then
      (x ^ n / Real.Gamma n * t ^ (n - 1) * Real.exp (-(x * t))) * stacyPDFReal α β c x
    else 0)
  have hG : Measurable (Function.uncurry G) := ENNReal.measurable_ofReal.comp (Measurable.ite
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd))
    ((((measurable_fst.pow_const n).div_const _).mul (measurable_snd.pow_const (n - 1))).mul
      (measurable_fst.mul measurable_snd).neg.exp |>.mul
      ((measurable_stacyPDFReal α β c).comp measurable_fst))
    measurable_const)
  rw [hκ_eq]
  ext A hA
  rw [Measure.bind_apply hA κ.aemeasurable, stacyMeasure_eq_withDensity,
    funext (stacyPDF_def α β c),
    lintegral_withDensity_eq_lintegral_mul₀
      (measurable_stacyPDFReal α β c).ennreal_ofReal.aemeasurable
      (κ.measurable_coe hA).aemeasurable,
    erlangStacyMeasure_def, withDensity_apply _ hA]
  have hlhs : (∫⁻ x : ℝ, ((fun a ↦ ENNReal.ofReal (stacyPDFReal α β c a)) *
        fun a ↦ κ a A) x) =
      ∫⁻ x : ℝ, ∫⁻ t in A, G x t ∂volume ∂volume := by
    refine lintegral_congr fun x ↦ ?_
    simp only [Pi.mul_apply]
    by_cases hx : 0 < x
    · rw [gammaRateKernel_apply hn x, ite_eq_left hx,
        TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal, withDensity_apply _ hA,
        ← lintegral_const_mul _ (measurable_gammaPDFReal (n : ℝ) x).ennreal_ofReal]
      have ht0 : ∀ᵐ t : ℝ ∂volume.restrict A, t ≠ 0 :=
        ae_restrict_of_ae (by rw [ae_iff]; simp_rw [Classical.not_not]; exact measure_singleton 0)
      refine lintegral_congr_ae (ht0.mono fun t ht_ne ↦ ?_)
      dsimp only [G]
      by_cases ht : 0 < t
      · rw [TauCeti.Probability.gammaPDFReal_of_nonneg ht.le,
          ite_eq_left (⟨hx, ht⟩ : 0 < x ∧ 0 < t),
          ← ENNReal.ofReal_mul (stacyPDFReal_nonneg α β c x), Real.rpow_natCast,
          show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hn, Nat.cast_one],
          Real.rpow_natCast, mul_comm (stacyPDFReal α β c x)]
      · have ht_neg : t < 0 := lt_of_le_of_ne (not_lt.mp ht) ht_ne
        rw [gammaPDFReal, ite_eq_right (not_le.mpr ht_neg), ENNReal.ofReal_zero, mul_zero,
          ite_eq_right fun h ↦ ht h.2, ENNReal.ofReal_zero]
    · simp [stacyPDFReal_of_nonpos (not_lt.mp hx), G, hx]
  rw [hlhs, lintegral_lintegral_swap hG.aemeasurable]
  refine setLIntegral_congr_fun hA fun t _ ↦ ?_
  rw [erlangStacyPDF_def]
  by_cases ht : 0 < t
  · have hG_eq : (∫⁻ x : ℝ, G x t) =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((t ^ (n - 1) / Real.Gamma n) *
          (x ^ n * Real.exp (-(x * t)) * stacyPDFReal α β c x)) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : 0 < x
      · simp only [mem_Ioi, hx, indicator_of_mem, G, ht, and_self, ↓reduceIte]
        congr 1; ring
      · simp [G, hx]
    have hint_x : IntegrableOn (fun x : ℝ ↦
        (t ^ (n - 1) / Real.Gamma n) * (x ^ n * Real.exp (-(x * t)) * stacyPDFReal α β c x))
        (Ioi 0) :=
      (integrableOn_pow_mul_exp_neg_mul hst_int (stacyPDFReal_nonneg α β c) n ht).const_mul _
    rw [hG_eq, ← ofReal_integral_eq_lintegral_ofReal hint_x
      (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun x (hx : 0 < x) ↦ by
        have h1 : 0 ≤ t ^ (n - 1) / Real.Gamma n :=
          div_nonneg (pow_nonneg ht.le _) (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hn)).le
        exact mul_nonneg h1 (mul_nonneg (mul_nonneg (pow_nonneg hx.le n) (Real.exp_pos _).le)
          (stacyPDFReal_nonneg α β c x)))]
    congr 1
    rw [integral_const_mul, erlangStacyPDFReal_of_pos hn hα hβ hc ht]
    have hcongr : ∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-(x * t)) * stacyPDFReal α β c x =
        |c| * β ^ (c * α) / Real.Gamma α *
          ∫ x in Ioi (0 : ℝ), x ^ (c * α + (n : ℝ) - 1) * Real.exp (-((β * x) ^ c) - t * x) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      rw [stacyPDFReal_of_pos hα hβ hc hx]
      have hxpow : x ^ n * x ^ (c * α - 1) = x ^ (c * α + (n : ℝ) - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hx]; congr 1; ring
      have hexp : Real.exp (-(x * t)) * Real.exp (-((β * x) ^ c)) =
          Real.exp (-((β * x) ^ c) - t * x) := by rw [← Real.exp_add]; congr 1; ring
      calc x ^ n * Real.exp (-(x * t)) *
            (|c| * β ^ (c * α) / Real.Gamma α * x ^ (c * α - 1) * Real.exp (-((β * x) ^ c)))
          = |c| * β ^ (c * α) / Real.Gamma α * (x ^ n * x ^ (c * α - 1)) *
              (Real.exp (-(x * t)) * Real.exp (-((β * x) ^ c))) := by ring
        _ = |c| * β ^ (c * α) / Real.Gamma α *
              (x ^ (c * α + (n : ℝ) - 1) * Real.exp (-((β * x) ^ c) - t * x)) := by
            rw [hxpow, hexp]; ring
    rw [hcongr, Real.integral_Ioi_stacy_laplace_nat hα hβ hc n ht, hΓn]
    have hbp : β ^ (c * α) * β ^ (-(c * α + (n : ℝ))) = (β ^ n)⁻¹ := by
      rw [← Real.rpow_add hβ, show c * α + -(c * α + (n : ℝ)) = -(n : ℝ) by ring,
        Real.rpow_neg hβ.le, Real.rpow_natCast]
    calc t ^ (n - 1) / ((n - 1).factorial : ℝ) *
          (|c| * β ^ (c * α) / Real.Gamma α *
            (β ^ (-(c * α + (n : ℝ))) * Real.kratzel (-c) (-c * α - (n : ℝ)) (t / β)))
        = t ^ (n - 1) * |c| / (((n - 1).factorial : ℝ) * Real.Gamma α) *
            (β ^ (c * α) * β ^ (-(c * α + (n : ℝ)))) *
            Real.kratzel (-c) (-c * α - (n : ℝ)) (t / β) := by ring
      _ = t ^ (n - 1) * |c| / (((n - 1).factorial : ℝ) * β ^ n * Real.Gamma α) *
            Real.kratzel (-c) (-c * α - (n : ℝ)) (t / β) := by rw [hbp]; ring
  · simp [G, ht, erlangStacyPDFReal_of_nonpos (not_lt.mp ht)]

private lemma snd_compProd_gammaRateKernel_stacyMeasure {n : ℕ} {α β c : ℝ} (hn : 0 < n)
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) :
    (stacyMeasure α β c ⊗ₘ (iidExpRateKernel n).map (fun v ↦ ∑ i : Fin n, v i)).snd =
      erlangStacyMeasure n α β c := by
  have hst : IsProbabilityMeasure (stacyMeasure α β c) := isProbabilityMeasure_stacyMeasure hα hβ hc
  rw [Measure.snd_compProd, funext (gammaRateKernel_apply hn),
    bind_gammaMeasure_stacyMeasure hn hα hβ hc]

/-- `erlangStacyMeasure n α β c` is a probability measure for `0 < n`, `0 < α`, `0 < β`, and
`c ≠ 0`. -/
theorem isProbabilityMeasure_erlangStacyMeasure {n : ℕ} {α β c : ℝ} (hn : 0 < n) (hα : 0 < α)
    (hβ : 0 < β) (hc : c ≠ 0) :
    IsProbabilityMeasure (erlangStacyMeasure n α β c) := by
  have hst : IsProbabilityMeasure (stacyMeasure α β c) := isProbabilityMeasure_stacyMeasure hα hβ hc
  have hmk : IsMarkovKernel ((iidExpRateKernel n).map (fun v ↦ ∑ i : Fin n, v i)) :=
    Kernel.IsMarkovKernel.map _ (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
  rw [← snd_compProd_gammaRateKernel_stacyMeasure hn hα hβ hc]
  infer_instance

/-! ### 3. Multivariate Exp-Stacy-II and Erlang-Stacy properties (Theorem 2) -/

/-- Multivariate Exp-Stacy-II law: if `ξ ∼ Stacy(α, β; c)` and `(τ | ξ) ∼ iidExpRateKernel k`
(`0 < k`), then `(τ₁, …, τ_k) ∼ Exp-Stacy-II(α, β; c)`. -/
theorem hasLaw_multivariateExpStacyIIMeasure_of_hasCondDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} {ξ : Ω → ℝ} {τ : Fin k → Ω → ℝ} {α β c : ℝ} (hk : 0 < k)
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hτ : HasCondDistrib (fun ω i ↦ τ i ω) ξ (iidExpRateKernel k) P) :
    HasLaw (fun ω i ↦ τ i ω) (multivariateExpStacyIIMeasure k α β c) P := by
  have hpair : HasLaw (fun ω ↦ (ξ ω, fun i ↦ τ i ω)) (stacyMeasure α β c ⊗ₘ iidExpRateKernel k) P :=
    hξ.prodMk_of_hasCondDistrib hτ
  rw [← snd_compProd_iidExpRateKernel_stacyMeasure hk hα hβ hc]
  have hsm := hasLaw_map (P := stacyMeasure α β c ⊗ₘ iidExpRateKernel k) measurable_snd.aemeasurable
  exact hsm.fun_comp hpair

/-- Coordinate marginals: each coordinate `τ i` has law `expStacyMeasure α β c`. -/
theorem hasLaw_coord_expStacyMeasure_of_hasCondDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} {ξ : Ω → ℝ} {τ : Fin k → Ω → ℝ} {α β c : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hc : c ≠ 0) (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hτ : HasCondDistrib (fun ω j ↦ τ j ω) ξ (iidExpRateKernel k) P) (i : Fin k) :
    HasLaw (τ i) (expStacyMeasure α β c) P := by
  have hst : IsProbabilityMeasure (stacyMeasure α β c) := isProbabilityMeasure_stacyMeasure hα hβ hc
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hcond_i : HasCondDistrib (τ i) ξ expRateKernel P := by
    simpa [Function.comp_def] using hτ.comp_left (measurable_pi_apply i)
  exact hasLaw_expStacyMeasure_of_hasCondDistrib hα hβ hc hξ hcond_i

/-- Multivariate quotient representation: `(τ₁, …, τ_k) =ᵈ (η₁ / ξ, …, η_k / ξ)` for i.i.d.
`η_i ∼ Exp(1)` independent of `ξ`. -/
theorem identDistrib_div_of_hasCondDistrib_iidExpRateKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} {ξ : Ω → ℝ} {τ η : Fin k → Ω → ℝ} {α β c : ℝ} (hk : 0 < k)
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hτ : HasCondDistrib (fun ω i ↦ τ i ω) ξ (iidExpRateKernel k) P)
    (hindep : iIndepFun η P) (hη : ∀ i, HasLaw (η i) (expMeasure 1) P)
    (hind_ξ : IndepFun (fun ω i ↦ η i ω) ξ P) :
    IdentDistrib (fun ω i ↦ τ i ω) (fun ω i ↦ η i ω / ξ ω) P P := by
  have hdiv_cond := hasCondDistrib_div_iidExpRateKernel hindep hη hind_ξ
    (ae_pos_of_hasLaw_stacyMeasure hξ) hξ.aemeasurable
  exact (hasLaw_multivariateExpStacyIIMeasure_of_hasCondDistrib hk hα hβ hc hξ hτ).identDistrib
    (hasLaw_multivariateExpStacyIIMeasure_of_hasCondDistrib hk hα hβ hc hξ hdiv_cond)

/-- Sum law: `T_n = ∑ i : Fin n, τ i` has law `erlangStacyMeasure n α β c` for `0 < n`. -/
theorem hasLaw_sum_erlangStacyMeasure_of_hasCondDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {ξ : Ω → ℝ} {τ : Fin n → Ω → ℝ} {α β c : ℝ} (hn : 0 < n)
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hτ : HasCondDistrib (fun ω i ↦ τ i ω) ξ (iidExpRateKernel n) P) :
    HasLaw (fun ω ↦ ∑ i : Fin n, τ i ω) (erlangStacyMeasure n α β c) P := by
  have hst : IsProbabilityMeasure (stacyMeasure α β c) := isProbabilityMeasure_stacyMeasure hα hβ hc
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hsum_cond : HasCondDistrib (fun ω ↦ ∑ i : Fin n, τ i ω) ξ
      ((iidExpRateKernel n).map (fun v ↦ ∑ i : Fin n, v i)) P :=
    hτ.comp_left (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
  have hpair := hξ.prodMk_of_hasCondDistrib hsum_cond
  rw [← snd_compProd_gammaRateKernel_stacyMeasure hn hα hβ hc]
  exact (hasLaw_map measurable_snd.aemeasurable).fun_comp hpair

/-- Measure-level real-power moment divergence for `erlangStacyMeasure n α β c` when `0 < n` and
`-(n : ℝ) < z` fails or `α ≤ z / c` (specialized here to `0 ≤ z` and `α ≤ z / c`). -/
theorem lintegral_rpow_erlangStacyMeasure_eq_top {n : ℕ} {α β c z : ℝ} (hn : 0 < n)
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hz0 : -(n : ℝ) < z) (hzc : α ≤ z / c) :
    ∫⁻ t, ENNReal.ofReal (t ^ z) ∂erlangStacyMeasure n α β c = ⊤ := by
  let κ : Kernel ℝ ℝ := (iidExpRateKernel n).map (fun v ↦ ∑ i : Fin n, v i)
  rw [← snd_compProd_gammaRateKernel_stacyMeasure hn hα hβ hc, Measure.snd,
    lintegral_map (by fun_prop) measurable_snd,
    Measure.lintegral_compProd (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 ^ z)) (by fun_prop)]
  have hae : (fun x : ℝ ↦ ∫⁻ t, ENNReal.ofReal (t ^ z) ∂κ x) =ᵐ[stacyMeasure α β c]
      fun x : ℝ ↦ ENNReal.ofReal (Real.Gamma (n + z) / Real.Gamma n) *
        ENNReal.ofReal (x ^ (-z)) := by
    filter_upwards [ae_pos_stacyMeasure α β c] with x hx
    dsimp only [κ]
    rw [gammaRateKernel_apply hn x, ite_eq_left hx]
    have hint_t : Integrable (fun t : ℝ ↦ t ^ z) (gammaMeasure n x) :=
      (TauCeti.Probability.integrable_rpow_gammaMeasure_iff (Nat.cast_pos.mpr hn) hx z).mpr hz0
    have hnn_t : 0 ≤ᵐ[gammaMeasure n x] fun t : ℝ ↦ t ^ z :=
      (TauCeti.Probability.ae_pos_gammaMeasure n x).mono fun _ ht ↦ Real.rpow_nonneg ht.le z
    have hpos_c : 0 ≤ Real.Gamma (n + z) / Real.Gamma n :=
      div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
        (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hn)).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t hnn_t,
      TauCeti.Probability.integral_rpow_gammaMeasure (Nat.cast_pos.mpr hn) hx hz0,
      show x ^ (-z) * Real.Gamma (n + z) / Real.Gamma n =
        (Real.Gamma (n + z) / Real.Gamma n) * x ^ (-z) by ring,
      ENNReal.ofReal_mul hpos_c]
  have hpos_const : 0 < Real.Gamma (n + z) / Real.Gamma n :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hn))
  rw [lintegral_congr_ae hae, lintegral_const_mul _ (by fun_prop),
    lintegral_rpow_stacyMeasure_eq_top hα hβ hc (by linarith [show (-z) / c = -(z / c) by ring]),
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos_const).ne']

/-- Sharp real-power moment integrability for `erlangStacyMeasure n α β c` when `-(n : ℝ) < z`. -/
theorem integrable_rpow_erlangStacyMeasure_iff_of_gt {n : ℕ} {α β c z : ℝ} (hn : 0 < n)
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hz0 : -(n : ℝ) < z) :
    Integrable (fun t : ℝ ↦ t ^ z) (erlangStacyMeasure n α β c) ↔ z / c < α := by
  let κ : Kernel ℝ ℝ := (iidExpRateKernel n).map (fun v ↦ ∑ i : Fin n, v i)
  refine ⟨fun hint ↦ ?_, fun hzc ↦ ?_⟩
  · by_contra hle
    have htop := lintegral_rpow_erlangStacyMeasure_eq_top hn hα hβ hc hz0 (not_lt.mp hle)
    have hlt : ∫⁻ t, ENNReal.ofReal (t ^ z) ∂erlangStacyMeasure n α β c < ⊤ := by
      refine (lintegral_congr_ae ?_).trans_lt hint.2
      filter_upwards [ae_pos_erlangStacyMeasure n α β c] with t ht
      exact (Real.eNorm_eq_ofReal (Real.rpow_pos_of_pos ht z).le).symm
    exact hlt.ne htop
  · have hfin : HasFiniteIntegral (fun t : ℝ ↦ t ^ z) (erlangStacyMeasure n α β c) := by
      rw [hasFiniteIntegral_iff_eNorm]
      have hcongr : (∫⁻ t, ‖t ^ z‖ₑ ∂erlangStacyMeasure n α β c) =
          ∫⁻ t, ENNReal.ofReal (t ^ z) ∂erlangStacyMeasure n α β c := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_pos_erlangStacyMeasure n α β c] with t ht
        exact Real.eNorm_eq_ofReal (Real.rpow_pos_of_pos ht z).le
      rw [hcongr, ← snd_compProd_gammaRateKernel_stacyMeasure hn hα hβ hc, Measure.snd,
        lintegral_map (by fun_prop) measurable_snd,
        Measure.lintegral_compProd (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 ^ z)) (by fun_prop)]
      have hae : (fun x : ℝ ↦ ∫⁻ t, ENNReal.ofReal (t ^ z) ∂κ x) =ᵐ[stacyMeasure α β c]
          fun x : ℝ ↦ ENNReal.ofReal (Real.Gamma (n + z) / Real.Gamma n) *
            ENNReal.ofReal (x ^ (-z)) := by
        filter_upwards [ae_pos_stacyMeasure α β c] with x hx
        dsimp only [κ]
        rw [gammaRateKernel_apply hn x, ite_eq_left hx]
        have hint_t : Integrable (fun t : ℝ ↦ t ^ z) (gammaMeasure n x) :=
          (TauCeti.Probability.integrable_rpow_gammaMeasure_iff (Nat.cast_pos.mpr hn) hx z).mpr hz0
        have hnn_t : 0 ≤ᵐ[gammaMeasure n x] fun t : ℝ ↦ t ^ z :=
          (TauCeti.Probability.ae_pos_gammaMeasure n x).mono fun _ ht ↦ Real.rpow_nonneg ht.le z
        have hpos_c : 0 ≤ Real.Gamma (n + z) / Real.Gamma n :=
          div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
            (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hn)).le
        rw [← ofReal_integral_eq_lintegral_ofReal hint_t hnn_t,
          TauCeti.Probability.integral_rpow_gammaMeasure (Nat.cast_pos.mpr hn) hx hz0,
          show x ^ (-z) * Real.Gamma (n + z) / Real.Gamma n =
            (Real.Gamma (n + z) / Real.Gamma n) * x ^ (-z) by ring,
          ENNReal.ofReal_mul hpos_c]
      have hx_int : Integrable (fun x : ℝ ↦ x ^ (-z)) (stacyMeasure α β c) :=
        (integrable_rpow_stacyMeasure_iff hα hβ hc (-z)).mpr
          (by linarith [show (-z) / c = -(z / c) by ring])
      have hx_lt : ∫⁻ x, ENNReal.ofReal (x ^ (-z)) ∂stacyMeasure α β c < ⊤ := by
        refine (lintegral_congr_ae ?_).trans_lt hx_int.2
        filter_upwards [ae_pos_stacyMeasure α β c] with x hx
        exact (Real.eNorm_eq_ofReal (Real.rpow_pos_of_pos hx (-z)).le).symm
      rw [lintegral_congr_ae hae, lintegral_const_mul _ (by fun_prop)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx_lt
    exact ⟨(by fun_prop : Measurable fun t : ℝ ↦ t ^ z).aestronglyMeasurable, hfin⟩

/-- Real-power moment formula for `erlangStacyMeasure n α β c` on `-(n : ℝ) < z` and `z / c < α`. -/
theorem integral_rpow_erlangStacyMeasure {n : ℕ} {α β c z : ℝ} (hn : 0 < n) (hα : 0 < α)
    (hβ : 0 < β) (hc : c ≠ 0) (hz0 : -(n : ℝ) < z) (hzc : z / c < α) :
    ∫ t, t ^ z ∂erlangStacyMeasure n α β c =
      Real.Gamma (n + z) / Real.Gamma n * β ^ z / Real.Gamma α * Real.Gamma (α - z / c) := by
  have hst : IsProbabilityMeasure (stacyMeasure α β c) := isProbabilityMeasure_stacyMeasure hα hβ hc
  let κ : Kernel ℝ ℝ := (iidExpRateKernel n).map (fun v ↦ ∑ i : Fin n, v i)
  have hint_snd : Integrable (fun t : ℝ ↦ t ^ z) (stacyMeasure α β c ⊗ₘ κ).snd := by
    rw [snd_compProd_gammaRateKernel_stacyMeasure hn hα hβ hc]
    exact (integrable_rpow_erlangStacyMeasure_iff_of_gt hn hα hβ hc hz0).mpr hzc
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ z) (stacyMeasure α β c ⊗ₘ κ) := by
    rw [Measure.snd] at hint_snd
    exact (integrable_map_measure (by fun_prop) measurable_snd.aemeasurable).mp hint_snd
  rw [← snd_compProd_gammaRateKernel_stacyMeasure hn hα hβ hc, Measure.snd,
    integral_map measurable_snd.aemeasurable (by fun_prop), Measure.integral_compProd hint_prod]
  have hae : (fun x : ℝ ↦ ∫ t, t ^ z ∂κ x) =ᵐ[stacyMeasure α β c]
      fun x : ℝ ↦ (Real.Gamma (n + z) / Real.Gamma n) * x ^ (-z) := by
    filter_upwards [ae_pos_stacyMeasure α β c] with x hx
    dsimp only [κ]
    rw [gammaRateKernel_apply hn x, ite_eq_left hx,
      TauCeti.Probability.integral_rpow_gammaMeasure (Nat.cast_pos.mpr hn) hx hz0]
    ring
  rw [integral_congr_ae hae, integral_const_mul,
    integral_rpow_stacyMeasure hα hβ hc (by linarith [show (-z) / c = -(z / c) by ring]),
    Real.rpow_neg hβ.le, show α + -z / c = α - z / c by ring]
  field_simp [(Real.rpow_pos_of_pos hβ z).ne', (Real.Gamma_pos_of_pos hα).ne']

/-- Sharp mean integrability for `erlangStacyMeasure n α β c` (`0 < n`):
`Integrable id ↔ 1 / c < α`. -/
@[simp]
theorem integrable_id_erlangStacyMeasure_iff {n : ℕ} {α β c : ℝ} (hn : 0 < n) (hα : 0 < α)
    (hβ : 0 < β) (hc : c ≠ 0) :
    Integrable id (erlangStacyMeasure n α β c) ↔ 1 / c < α := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hz0 : -(n : ℝ) < 1 := by linarith
  have heq : (id : ℝ → ℝ) =ᵐ[erlangStacyMeasure n α β c] fun t : ℝ ↦ t ^ (1 : ℝ) :=
    (ae_pos_erlangStacyMeasure n α β c).mono fun t _ ↦ (Real.rpow_one t).symm
  rw [integrable_congr heq, integrable_rpow_erlangStacyMeasure_iff_of_gt hn hα hβ hc hz0]

/-- Measure-level mean of `erlangStacyMeasure n α β c` on `1 / c < α`. -/
theorem integral_id_erlangStacyMeasure {n : ℕ} {α β c : ℝ} (hn : 0 < n) (hα : 0 < α)
    (hβ : 0 < β) (hc : c ≠ 0) (h1c : 1 / c < α) :
    ∫ t, t ∂erlangStacyMeasure n α β c =
      (n : ℝ) * β / Real.Gamma α * Real.Gamma (α - 1 / c) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have heq : ∫ t, t ∂erlangStacyMeasure n α β c =
      ∫ t, t ^ (1 : ℝ) ∂erlangStacyMeasure n α β c :=
    integral_congr_ae ((ae_pos_erlangStacyMeasure n α β c).mono fun t _ ↦ (Real.rpow_one t).symm)
  rw [heq, integral_rpow_erlangStacyMeasure hn hα hβ hc (by linarith) h1c,
    Real.Gamma_add_one hn_pos.ne', mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hn_pos).ne',
    Real.rpow_one]

/-- Measure-level variance of `erlangStacyMeasure n α β c` on `max (1 / c) (2 / c) < α`. -/
theorem variance_id_erlangStacyMeasure {n : ℕ} {α β c : ℝ} (hn : 0 < n) (hα : 0 < α)
    (hβ : 0 < β) (hc : c ≠ 0) (hmax : max (1 / c) (2 / c) < α) :
    variance id (erlangStacyMeasure n α β c) =
      (n : ℝ) * β ^ 2 / Real.Gamma α *
        (((n : ℝ) + 1) * Real.Gamma (α - 2 / c) -
          (n : ℝ) / Real.Gamma α * (Real.Gamma (α - 1 / c)) ^ 2) := by
  have hprob : IsProbabilityMeasure (erlangStacyMeasure n α β c) :=
    isProbabilityMeasure_erlangStacyMeasure hn hα hβ hc
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1c : 1 / c < α := (le_max_left _ _).trans_lt hmax
  have h2c : 2 / c < α := (le_max_right _ _).trans_lt hmax
  have hsq_int : Integrable (fun t : ℝ ↦ t ^ 2) (erlangStacyMeasure n α β c) :=
    ((integrable_rpow_erlangStacyMeasure_iff_of_gt hn hα hβ hc (by linarith : -(n : ℝ) < 2)).mpr
      h2c).congr (ae_of_all _ fun t ↦ Real.rpow_two t)
  have hLp : MemLp id 2 (erlangStacyMeasure n α β c) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hsq_int
  have hm2 : ∫ t, t ^ 2 ∂erlangStacyMeasure n α β c =
      (n : ℝ) * ((n : ℝ) + 1) * β ^ 2 / Real.Gamma α * Real.Gamma (α - 2 / c) := by
    have hr := integral_rpow_erlangStacyMeasure hn hα hβ hc (by linarith : -(n : ℝ) < 2) h2c
    have hΓ2 : Real.Gamma ((n : ℝ) + 2) / Real.Gamma n = (n : ℝ) * ((n : ℝ) + 1) := by
      rw [show (n : ℝ) + 2 = ((n : ℝ) + 1) + 1 by ring, Real.Gamma_add_one (by positivity),
        Real.Gamma_add_one hn_pos.ne']
      field_simp [(Real.Gamma_pos_of_pos hn_pos).ne']
    rw [integral_congr_ae (ae_of_all _ fun t ↦ (Real.rpow_two t).symm), hr, hΓ2, Real.rpow_two]
  rw [variance_eq_sub hLp]
  simp only [Pi.pow_apply, id_eq, hm2, integral_id_erlangStacyMeasure hn hα hβ hc h1c]
  ring

/-- Sharp mean integrability for `T_n = ∑ i : Fin n, τ i` (`0 < n`): `Integrable ↔ 1 / c < α`. -/
theorem integrable_sum_of_hasCondDistrib_iidExpRateKernel_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {ξ : Ω → ℝ} {τ : Fin n → Ω → ℝ} {α β c : ℝ} (hn : 0 < n)
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hτ : HasCondDistrib (fun ω i ↦ τ i ω) ξ (iidExpRateKernel n) P) :
    Integrable (fun ω ↦ ∑ i : Fin n, τ i ω) P ↔ 1 / c < α := by
  have hlaw := hasLaw_sum_erlangStacyMeasure_of_hasCondDistrib hn hα hβ hc hξ hτ
  rw [← integrable_id_erlangStacyMeasure_iff hn hα hβ hc, ← hlaw.map_eq,
    integrable_map_measure aestronglyMeasurable_id hlaw.aemeasurable]
  rfl

/-- Mean of `T_n = ∑ i : Fin n, τ i` on `1 / c < α`. -/
theorem integral_sum_of_hasCondDistrib_iidExpRateKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {ξ : Ω → ℝ} {τ : Fin n → Ω → ℝ} {α β c : ℝ} (hn : 0 < n)
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hτ : HasCondDistrib (fun ω i ↦ τ i ω) ξ (iidExpRateKernel n) P) (h1c : 1 / c < α) :
    ∫ ω, (∑ i : Fin n, τ i ω) ∂P =
      (n : ℝ) * β / Real.Gamma α * Real.Gamma (α - 1 / c) := by
  have hlaw := hasLaw_sum_erlangStacyMeasure_of_hasCondDistrib hn hα hβ hc hξ hτ
  rw [hlaw.integral_eq, integral_id_erlangStacyMeasure hn hα hβ hc h1c]

/-- Mean divergence of `T_n = ∑ i : Fin n, τ i` when `α ≤ 1 / c`. -/
theorem lintegral_sum_eq_top_of_hasCondDistrib_iidExpRateKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {ξ : Ω → ℝ} {τ : Fin n → Ω → ℝ} {α β c : ℝ} (hn : 0 < n)
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hτ : HasCondDistrib (fun ω i ↦ τ i ω) ξ (iidExpRateKernel n) P) (h1c : α ≤ 1 / c) :
    ∫⁻ ω, ENNReal.ofReal (∑ i : Fin n, τ i ω) ∂P = ⊤ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlaw := hasLaw_sum_erlangStacyMeasure_of_hasCondDistrib hn hα hβ hc hξ hτ
  have heq : (∫⁻ t, ENNReal.ofReal t ∂erlangStacyMeasure n α β c) =
      ∫⁻ t, ENNReal.ofReal (t ^ (1 : ℝ)) ∂erlangStacyMeasure n α β c :=
    lintegral_congr_ae ((ae_pos_erlangStacyMeasure n α β c).mono fun t _ ↦ by
      dsimp only; rw [Real.rpow_one])
  rw [hlaw.lintegral_comp (f := ENNReal.ofReal) (by fun_prop), heq,
    lintegral_rpow_erlangStacyMeasure_eq_top hn hα hβ hc (by linarith) h1c]

/-- Boundary divergence counterexample 1 for `erlangStacyMeasure`: at `(n, α, β, c) = (2, 1, 1, 1)`
(`1 / c = 1 ≤ α`), the first moment diverges to `⊤`. -/
theorem lintegral_id_erlangStacyMeasure_one_boundary :
    ∫⁻ t, ENNReal.ofReal t ∂erlangStacyMeasure 2 1 1 1 = ⊤ := by
  have heq : (∫⁻ t, ENNReal.ofReal t ∂erlangStacyMeasure 2 1 1 1) =
      ∫⁻ t, ENNReal.ofReal (t ^ (1 : ℝ)) ∂erlangStacyMeasure 2 1 1 1 :=
    lintegral_congr_ae ((ae_pos_erlangStacyMeasure 2 1 1 1).mono fun t _ ↦ by
      dsimp only; rw [Real.rpow_one])
  rw [heq]
  exact lintegral_rpow_erlangStacyMeasure_eq_top two_pos zero_lt_one zero_lt_one one_ne_zero
    (by norm_num) (by norm_num)

/-- Boundary divergence counterexample 2 for `erlangStacyMeasure`: at `(n, α, β, c) = (2, 2, 1, 1)`
(`max(1 / c, 2 / c) = 2 ≤ α`), the second moment diverges to `⊤`. -/
theorem lintegral_sq_erlangStacyMeasure_two_boundary :
    ∫⁻ t, ENNReal.ofReal (t ^ (2 : ℝ)) ∂erlangStacyMeasure 2 2 1 1 = ⊤ :=
  lintegral_rpow_erlangStacyMeasure_eq_top two_pos two_pos zero_lt_one one_ne_zero
    (by norm_num) (by norm_num)

/-- Repaired variance of `T_n = ∑ i : Fin n, τ i` on `max (1 / c) (2 / c) < α`. -/
theorem variance_sum_of_hasCondDistrib_iidExpRateKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {ξ : Ω → ℝ} {τ : Fin n → Ω → ℝ} {α β c : ℝ} (hn : 0 < n)
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hτ : HasCondDistrib (fun ω i ↦ τ i ω) ξ (iidExpRateKernel n) P)
    (hmax : max (1 / c) (2 / c) < α) :
    variance (fun ω ↦ ∑ i : Fin n, τ i ω) P =
      (n : ℝ) * β ^ 2 / Real.Gamma α *
        (((n : ℝ) + 1) * Real.Gamma (α - 2 / c) -
          (n : ℝ) / Real.Gamma α * (Real.Gamma (α - 1 / c)) ^ 2) := by
  have hlaw := hasLaw_sum_erlangStacyMeasure_of_hasCondDistrib hn hα hβ hc hξ hτ
  rw [hlaw.variance_eq, variance_id_erlangStacyMeasure hn hα hβ hc hmax]

/-- Sum quotient representation: `∑ i : Fin n, τ i =ᵈ (∑ i : Fin n, η i) / ξ` for i.i.d.
`η_i ∼ Exp(1)` independent of `ξ`. -/
theorem identDistrib_sum_div_of_hasCondDistrib_iidExpRateKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {ξ : Ω → ℝ} {τ η : Fin n → Ω → ℝ} {α β c : ℝ} (hn : 0 < n)
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hτ : HasCondDistrib (fun ω i ↦ τ i ω) ξ (iidExpRateKernel n) P)
    (hindep : iIndepFun η P) (hη : ∀ i, HasLaw (η i) (expMeasure 1) P)
    (hind_ξ : IndepFun (fun ω i ↦ η i ω) ξ P) :
    IdentDistrib (fun ω ↦ ∑ i : Fin n, τ i ω) (fun ω ↦ (∑ i : Fin n, η i ω) / ξ ω) P P := by
  have hvec := identDistrib_div_of_hasCondDistrib_iidExpRateKernel hn hα hβ hc hξ hτ hindep hη
    hind_ξ
  have hcomp := hvec.comp (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
  simpa [Function.comp_def, Finset.sum_div] using hcomp

/-- Gamma quotient law: if `θ ∼ Gamma(n, 1)` (`0 < n`) is independent of `ξ ∼ Stacy(α, β; c)`, then
`θ / ξ ∼ Erlang-St(n; α, β; c)`. -/
theorem hasLaw_gamma_div_erlangStacyMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ξ θ : Ω → ℝ} {α β c : ℝ} (hn : 0 < n) (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hξ : HasLaw ξ (stacyMeasure α β c) P) (hθ : HasLaw θ (gammaMeasure n 1) P)
    (hind : IndepFun θ ξ P) :
    HasLaw (fun ω ↦ θ ω / ξ ω) (erlangStacyMeasure n α β c) P := by
  have hst : IsProbabilityMeasure (stacyMeasure α β c) := isProbabilityMeasure_stacyMeasure hα hβ hc
  have hgm : IsProbabilityMeasure (gammaMeasure n 1) :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hn) zero_lt_one
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hprod : HasLaw (fun ω ↦ (ξ ω, θ ω)) ((stacyMeasure α β c).prod (gammaMeasure n 1)) P :=
    hind.symm.hasLaw_prod hξ hθ
  have hm_div : Measurable (fun p : ℝ × ℝ ↦ p.2 / p.1) := measurable_snd.div measurable_fst
  have hmap : ((stacyMeasure α β c).prod (gammaMeasure n 1)).map (fun p : ℝ × ℝ ↦ p.2 / p.1) =
      erlangStacyMeasure n α β c := by
    rw [← bind_gammaMeasure_stacyMeasure hn hα hβ hc]
    ext A hA
    rw [Measure.map_apply hm_div hA, Measure.prod_apply (hm_div hA),
      Measure.bind_apply hA
        (((iidExpRateKernel n).map (fun v ↦ ∑ i : Fin n, v i)).aemeasurable.congr
          (ae_of_all _ fun x ↦ gammaRateKernel_apply hn x))]
    refine lintegral_congr_ae ((ae_pos_stacyMeasure α β c).mono fun x hx ↦ ?_)
    dsimp only
    rw [ite_eq_left hx]
    have hscale : (gammaMeasure n 1).map (fun y : ℝ ↦ y / x) = gammaMeasure n x := by
      rw [show (fun y : ℝ ↦ y / x) = (x⁻¹ * ·) by ext y; ring,
        TauCeti.Probability.gammaMeasure_map_const_mul (inv_pos.mpr hx), div_inv_eq_mul, one_mul]
    rw [← hscale, Measure.map_apply (measurable_div_const x) hA]
    rfl
  rw [← hmap]
  exact (hasLaw_map hm_div.aemeasurable).fun_comp hprod

/-- Gamma quotient equivalence: if `θ ∼ Gamma(n, 1)` (`0 < n`) is independent of `ξ`, then
`∑ i : Fin n, τ i =ᵈ θ / ξ`. -/
theorem identDistrib_sum_gamma_div_of_hasCondDistrib_iidExpRateKernel {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {ξ θ : Ω → ℝ} {τ : Fin n → Ω → ℝ}
    {α β c : ℝ} (hn : 0 < n) (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hτ : HasCondDistrib (fun ω i ↦ τ i ω) ξ (iidExpRateKernel n) P)
    (hθ : HasLaw θ (gammaMeasure n 1) P) (hind : IndepFun θ ξ P) :
    IdentDistrib (fun ω ↦ ∑ i : Fin n, τ i ω) (fun ω ↦ θ ω / ξ ω) P P :=
  (hasLaw_sum_erlangStacyMeasure_of_hasCondDistrib hn hα hβ hc hξ hτ).identDistrib
    (hasLaw_gamma_div_erlangStacyMeasure hn hα hβ hc hξ hθ hind)

/-- Measure-level positive scaling of `erlangStacyMeasure`: for `0 < s`, pushing
`Erlang-St(n; α, β; c)` forward along `t ↦ s * t` yields `Erlang-St(n; α, s * β; c)`. -/
theorem erlangStacyMeasure_map_const_mul {n : ℕ} {α β c s : ℝ} (hn : 0 < n) (hα : 0 < α)
    (hβ : 0 < β) (hc : c ≠ 0) (hs : 0 < s) :
    (erlangStacyMeasure n α β c).map (fun t : ℝ ↦ s * t) = erlangStacyMeasure n α (s * β) c := by
  rw [erlangStacyMeasure_def, erlangStacyMeasure_def,
    show (fun t : ℝ ↦ s * t) = fun t ↦ 0 + s * t by ext; simp,
    TauCeti.Probability.map_affine_withDensity_volume _ hs.ne']
  refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
  rw [TauCeti.Probability.affineDensity_apply, sub_zero, erlangStacyPDF_def, erlangStacyPDF_def]
  by_cases hy : 0 < y
  · rw [erlangStacyPDFReal_of_pos hn hα hβ hc (div_pos hy hs),
      erlangStacyPDFReal_of_pos hn hα (mul_pos hs hβ) hc hy,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg s)), abs_of_pos hs]
    congr 1
    have hsn : s * s ^ (n - 1) = s ^ n := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simp [pow_succ']
    rw [div_pow, div_div, mul_pow, ← hsn]
    have hfac : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hs.ne', (pow_pos hs (n - 1)).ne', (pow_pos hβ n).ne', hfac,
      (Real.Gamma_pos_of_pos hα).ne']
  · have hy' : y ≤ 0 := not_lt.mp hy
    rw [erlangStacyPDFReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hy' hs.le),
      erlangStacyPDFReal_of_nonpos hy', ENNReal.ofReal_zero, mul_zero]

/-- Standalone random-variable positive scaling for `Erlang-St(n; α, β; c)`. -/
theorem hasLaw_const_mul_of_hasLaw_erlangStacyMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : Ω → ℝ} {n : ℕ} {α β c s : ℝ} (hn : 0 < n) (hα : 0 < α) (hβ : 0 < β)
    (hc : c ≠ 0) (hs : 0 < s) (hT : HasLaw T (erlangStacyMeasure n α β c) P) :
    HasLaw (fun ω ↦ s * T ω) (erlangStacyMeasure n α (s * β) c) P := by
  rw [← erlangStacyMeasure_map_const_mul hn hα hβ hc hs]
  exact (hasLaw_map (X := fun t : ℝ ↦ s * t) (by fun_prop)).fun_comp hT

/-- Positive scaling of Erlang-Stacy sums: for `0 < s`,
`s * ∑ i : Fin n, τ i ∼ Erlang-St(n; α, s * β; c)`. -/
theorem hasLaw_const_mul_sum_erlangStacyMeasure_of_hasCondDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {ξ : Ω → ℝ} {τ : Fin n → Ω → ℝ} {α β c s : ℝ} (hn : 0 < n)
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hs : 0 < s)
    (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hτ : HasCondDistrib (fun ω i ↦ τ i ω) ξ (iidExpRateKernel n) P) :
    HasLaw (fun ω ↦ s * ∑ i : Fin n, τ i ω) (erlangStacyMeasure n α (s * β) c) P :=
  hasLaw_const_mul_of_hasLaw_erlangStacyMeasure hn hα hβ hc hs
    (hasLaw_sum_erlangStacyMeasure_of_hasCondDistrib hn hα hβ hc hξ hτ)

/-! ### 4. Beta-prime specialization at `c = 1` and joint non-vacuity witness -/

/-- Beta-prime specialization at `c = 1`: for `0 < n`, `0 < α`, and `0 < β`, pushing
`erlangStacyMeasure n α β 1` forward along `t ↦ t / β` yields
`TauCeti.Probability.betaPrimeMeasure n α`. -/
theorem erlangStacyMeasure_map_div_eq_betaPrimeMeasure {n : ℕ} {α β : ℝ} (hn : 0 < n)
    (hα : 0 < α) (hβ : 0 < β) :
    (erlangStacyMeasure n α β 1).map (fun t : ℝ ↦ t / β) =
      TauCeti.Probability.betaPrimeMeasure n α := by
  let Q : Measure (ℝ × ℝ) := (gammaMeasure n 1).prod (stacyMeasure α β 1)
  have hgm : IsProbabilityMeasure (gammaMeasure n 1) :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hn) zero_lt_one
  have hst : IsProbabilityMeasure (stacyMeasure α β 1) :=
    isProbabilityMeasure_stacyMeasure hα hβ one_ne_zero
  have hQ : IsProbabilityMeasure Q := inferInstance
  have hθ : HasLaw Prod.fst (gammaMeasure n 1) Q := measurePreserving_fst.hasLaw
  have hξ : HasLaw Prod.snd (stacyMeasure α β 1) Q := measurePreserving_snd.hasLaw
  have hind : IndepFun Prod.fst Prod.snd Q :=
    (indepFun_iff_hasLaw_prodMk_prod hθ hξ).mpr (HasLaw.id (μ := Q))
  have hT := hasLaw_gamma_div_erlangStacyMeasure hn hα hβ one_ne_zero hξ hθ hind
  have hdiv : HasLaw (fun p : ℝ × ℝ ↦ (p.1 / p.2) / β)
      ((erlangStacyMeasure n α β 1).map (fun t : ℝ ↦ t / β)) Q :=
    (hasLaw_map (X := fun t : ℝ ↦ t / β) (by fun_prop)).fun_comp hT
  have hY : HasLaw (fun p : ℝ × ℝ ↦ β * p.2) (gammaMeasure α 1) Q := by
    have h1 := hasLaw_const_mul_of_hasLaw_stacyMeasure hβ hξ
    rwa [div_self hβ.ne', stacyMeasure_one_right hα zero_lt_one] at h1
  have hindY : IndepFun Prod.fst (fun p : ℝ × ℝ ↦ β * p.2) Q :=
    hind.comp measurable_id (measurable_const.mul measurable_id)
  have hbp := TauCeti.Probability.hasLaw_betaPrime_of_gammaMeasure (Nat.cast_pos.mpr hn) hα
    zero_lt_one hindY hθ hY
  have heq : (fun p : ℝ × ℝ ↦ (p.1 / p.2) / β) = fun p ↦ p.1 / (β * p.2) := by
    ext p; rw [div_div, mul_comm p.2 β]
  rw [← hdiv.map_eq, heq, hbp.map_eq]

/-- Closed-form Erlang-Stacy density at `c = 1` in terms of `ProbabilityTheory.beta`: for `0 < n`,
`0 < α`, `0 < β`, and `0 < t`,
`erlangStacyPDFReal n α β 1 t =
  t ^ (n - 1) * β ^ α / ((t + β) ^ (α + n) * beta n α)`. -/
theorem erlangStacyPDFReal_one_right {n : ℕ} {α β t : ℝ} (hn : 0 < n) (hα : 0 < α) (hβ : 0 < β)
    (ht : 0 < t) :
    erlangStacyPDFReal n α β 1 t =
      t ^ (n - 1) * β ^ α / ((t + β) ^ (α + (n : ℝ)) * beta (n : ℝ) α) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have htβ : -1 < t / β := by linarith [div_pos ht hβ]
  have hΓn : Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simpa [Nat.add_sub_cancel] using Real.Gamma_nat_eq_factorial m
  rw [erlangStacyPDFReal_of_pos hn hα hβ one_ne_zero ht, abs_one,
    show (-1 : ℝ) * α - (n : ℝ) = -(α + (n : ℝ)) by ring,
    Real.kratzel_neg_one_left htβ (by linarith : -(α + (n : ℝ)) < 0), neg_neg, ← hΓn, beta,
    add_comm (n : ℝ) α]
  have h1t : 1 + t / β = (t + β) / β := by field_simp [hβ.ne']; ring
  have hpow : ((t + β) / β) ^ (-(α + (n : ℝ))) =
      β ^ (α + (n : ℝ)) / (t + β) ^ (α + (n : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) hβ.le, inv_div]
  have hb : β ^ (α + (n : ℝ)) = β ^ α * β ^ n := by rw [Real.rpow_add hβ, Real.rpow_natCast]
  rw [h1t, hpow, hb]
  field_simp [(pow_pos hβ n).ne', (Real.Gamma_pos_of_pos hn_pos).ne',
    (Real.Gamma_pos_of_pos hα).ne', (Real.Gamma_pos_of_pos (add_pos hα hn_pos)).ne',
    (Real.rpow_pos_of_pos (by positivity : 0 < t + β) (α + (n : ℝ))).ne']

/-- Mean of `erlangStacyMeasure n α β 1` for `0 < n`, `1 < α`, and `0 < β`:
`∫ t, t ∂erlangStacyMeasure n α β 1 = n * β / (α - 1)`. -/
theorem integral_id_erlangStacyMeasure_one_right {n : ℕ} {α β : ℝ} (hn : 0 < n) (hα : 1 < α)
    (hβ : 0 < β) :
    ∫ t, t ∂erlangStacyMeasure n α β 1 = (n : ℝ) * β / (α - 1) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  rw [integral_id_erlangStacyMeasure hn hα0 hβ one_ne_zero (by simpa using hα), div_one,
    show Real.Gamma α = (α - 1) * Real.Gamma (α - 1) by
      conv_lhs => rw [show α = (α - 1) + 1 by ring, Real.Gamma_add_one hα1.ne']]
  field_simp [hα1.ne', (Real.Gamma_pos_of_pos hα1).ne']

/-- Variance of `erlangStacyMeasure n α β 1` for `0 < n`, `2 < α`, and `0 < β`:
`variance id (erlangStacyMeasure n α β 1) = n * β ^ 2 * (n + α - 1) / ((α - 1) ^ 2 * (α - 2))`. -/
theorem variance_id_erlangStacyMeasure_one_right {n : ℕ} {α β : ℝ} (hn : 0 < n) (hα : 2 < α)
    (hβ : 0 < β) :
    variance id (erlangStacyMeasure n α β 1) =
      (n : ℝ) * β ^ 2 * ((n : ℝ) + α - 1) / ((α - 1) ^ 2 * (α - 2)) := by
  have hbp_eq : erlangStacyMeasure n α β 1 =
      (TauCeti.Probability.betaPrimeMeasure n α).map (fun u : ℝ ↦ 0 + β * u) := by
    rw [← erlangStacyMeasure_map_div_eq_betaPrimeMeasure hn (by linarith) hβ,
      Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : ((fun u : ℝ ↦ 0 + β * u) ∘ fun t : ℝ ↦ t / β) = id := by
      ext t; dsimp only [Function.comp_apply, id_eq]; field_simp [hβ.ne']; ring
    rw [hcomp, Measure.map_id]
  have hprob : IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure n α) :=
    TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure (Nat.cast_pos.mpr hn) (by linarith)
  rw [hbp_eq, TauCeti.Probability.variance_id_map_affine,
    TauCeti.Probability.variance_id_betaPrimeMeasure (Nat.cast_pos.mpr hn) hα]
  ring

/-- Non-vacuity witness: for `0 < n`, `0 < α`, `0 < β`, and `c ≠ 0`, the product probability space
`(ℝ × (Fin n → ℝ), (stacyMeasure α β c).prod (Measure.pi fun _ : Fin n ↦ expMeasure 1))`
simultaneously satisfies all hypotheses and conclusions of Theorem 2. -/
theorem exists_erlangStacy_model_witness {n : ℕ} {α β c : ℝ} (hn : 0 < n) (hα : 0 < α)
    (hβ : 0 < β) (hc : c ≠ 0) :
    let P : Measure (ℝ × (Fin n → ℝ)) :=
      (stacyMeasure α β c).prod (Measure.pi fun _ : Fin n ↦ expMeasure 1)
    let ξ : ℝ × (Fin n → ℝ) → ℝ := Prod.fst
    let η : Fin n → ℝ × (Fin n → ℝ) → ℝ := fun i p ↦ p.2 i
    let τ : Fin n → ℝ × (Fin n → ℝ) → ℝ := fun i p ↦ p.2 i / p.1
    IsProbabilityMeasure P ∧
      HasLaw ξ (stacyMeasure α β c) P ∧
      iIndepFun η P ∧
      (∀ i, HasLaw (η i) (expMeasure 1) P) ∧
      IndepFun (fun p i ↦ η i p) ξ P ∧
      HasCondDistrib (fun p i ↦ τ i p) ξ (iidExpRateKernel n) P ∧
      HasLaw (fun p ↦ ∑ i : Fin n, τ i p) (erlangStacyMeasure n α β c) P := by
  have hst : IsProbabilityMeasure (stacyMeasure α β c) := isProbabilityMeasure_stacyMeasure hα hβ hc
  have hexp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let μ_pi : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
  let P : Measure (ℝ × (Fin n → ℝ)) := (stacyMeasure α β c).prod μ_pi
  have hP : IsProbabilityMeasure P := inferInstance
  have hξ : HasLaw Prod.fst (stacyMeasure α β c) P := measurePreserving_fst.hasLaw
  have hπ : HasLaw Prod.snd μ_pi P := measurePreserving_snd.hasLaw
  have hη (i : Fin n) : HasLaw (fun p : ℝ × (Fin n → ℝ) ↦ p.2 i) (expMeasure 1) P :=
    (measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) i).hasLaw.fun_comp hπ
  have hindep : iIndepFun (fun (i : Fin n) (p : ℝ × (Fin n → ℝ)) ↦ p.2 i) P := by
    refine (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hη i).aemeasurable).mpr ?_
    rw [show (fun p : ℝ × (Fin n → ℝ) ↦ fun i ↦ p.2 i) = Prod.snd from rfl, hπ.map_eq]
    exact congrArg Measure.pi (funext fun i ↦ ((hη i).map_eq).symm)
  have hind_ξ : IndepFun Prod.snd Prod.fst P :=
    ((indepFun_iff_hasLaw_prodMk_prod hξ hπ).mpr (HasLaw.id (μ := P))).symm
  have hcond := hasCondDistrib_div_iidExpRateKernel hindep hη hind_ξ
    (ae_pos_of_hasLaw_stacyMeasure hξ) hξ.aemeasurable
  exact ⟨hP, hξ, hindep, hη, hind_ξ, hcond,
    hasLaw_sum_erlangStacyMeasure_of_hasCondDistrib hn hα hβ hc hξ hcond⟩

end Papers.arxiv_2303_10226

end
