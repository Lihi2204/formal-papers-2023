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

public import Papers.arxiv_2303_10226.PoissonCounting
public import Papers.arxiv_2303_10226.Stacy

import TauCeti.Probability.Distributions.Affine

/-!
# Exp-Stacy Distributions, Bivariate Mixtures, Moments, and Bayesian Posterior Regression

Formalization of the first half of Section 2 (*Exp-Stacy and Erlang-Stacy Distributions*,
lines 94–206: Definitions 1 and 2, Theorem 1(a)–(h), and the `c = 1` / `c = -1` specializations)
of Jordanova, Savov, Tchorbadjieff, and Stehlík, *Mixed Poisson process with Stacy mixing
variable - Working version* (`arXiv:2303.10226v1`).

## Main declarations

* `Papers.arxiv_2303_10226.expStacyPDFReal`, `Papers.arxiv_2303_10226.expStacyPDF`,
  `Papers.arxiv_2303_10226.expStacyMeasure`,
  `Papers.arxiv_2303_10226.integral_Ioi_kratzel_expStacy`,
  `Papers.arxiv_2303_10226.snd_compProd_expRateKernel_stacyMeasure`,
  `Papers.arxiv_2303_10226.isProbabilityMeasure_expStacyMeasure`,
  `Papers.arxiv_2303_10226.expStacyPDFReal_one_right`,
  `Papers.arxiv_2303_10226.expStacyPDFReal_neg_one_right`: Exp-Stacy density and measure,
  properness,
  mixture identity, and `c = 1` / `c = -1` closed forms.
* `Papers.arxiv_2303_10226.bivariateExpStacyIPDFReal`,
  `Papers.arxiv_2303_10226.bivariateExpStacyIPDF`,
  `Papers.arxiv_2303_10226.bivariateExpStacyIMeasure`,
  `Papers.arxiv_2303_10226.map_swap_compProd_expRateKernel_stacyMeasure`,
  `Papers.arxiv_2303_10226.isProbabilityMeasure_bivariateExpStacyIMeasure`: bivariate Exp-Stacy-I
  joint
  density and measure.
* `Papers.arxiv_2303_10226.hasLaw_expStacyMeasure_of_hasCondDistrib`,
  `Papers.arxiv_2303_10226.expStacyMeasure_map_const_mul`,
  `Papers.arxiv_2303_10226.hasLaw_const_mul_expStacyMeasure_of_hasCondDistrib`,
  `Papers.arxiv_2303_10226.identDistrib_div_of_hasCondDistrib_expRateKernel`: marginal, scaling,
  and
  quotient representations.
* `Papers.arxiv_2303_10226.integrable_rpow_expStacyMeasure_iff`,
  `Papers.arxiv_2303_10226.integrable_rpow_of_hasCondDistrib_expRateKernel_iff`,
  `Papers.arxiv_2303_10226.integral_rpow_of_hasCondDistrib_expRateKernel`,
  `Papers.arxiv_2303_10226.lintegral_rpow_eq_top_of_hasCondDistrib_expRateKernel`,
  `Papers.arxiv_2303_10226.variance_of_hasCondDistrib_expRateKernel`: sharp real-power moments,
  variance,
  and divergence outside `-1 < z ∧ z / c < α`.
* `Papers.arxiv_2303_10226.hasLaw_bivariateExpStacyIMeasure_of_hasCondDistrib`,
  `Papers.arxiv_2303_10226.identDistrib_pair_div_of_hasCondDistrib_expRateKernel`,
  `Papers.arxiv_2303_10226.expStacyPosteriorPDFReal`,
  `Papers.arxiv_2303_10226.expStacyPosteriorKernel`,
  `Papers.arxiv_2303_10226.compProd_expStacyPosteriorKernel`,
  `Papers.arxiv_2303_10226.hasCondDistrib_expStacyPosteriorKernel`,
  `Papers.arxiv_2303_10226.condDistrib_ae_eq_expStacyPosteriorKernel`: joint `(τ, ξ)` law and
  Bayesian
  posterior Markov kernel.
* `Papers.arxiv_2303_10226.condExp_tau_given_xi_expStacy`,
  `Papers.arxiv_2303_10226.integral_id_expStacyPosteriorKernel`,
  `Papers.arxiv_2303_10226.condExp_xi_given_tau_expStacy`,
  `Papers.arxiv_2303_10226.expStacyPosteriorKernel_one_right`,
  `Papers.arxiv_2303_10226.integral_id_expStacyPosteriorKernel_one_right`: mean-square regressions
  and
  `c = 1` Gamma posterior notes.
* `Papers.arxiv_2303_10226.exists_expStacy_model_witness`,
  `Papers.arxiv_2303_10226.expStacyPDFReal_neg_one_counterexample`,
  `Papers.arxiv_2303_10226.lintegral_literal_bivariateExpStacy_eq_top`,
  `Papers.arxiv_2303_10226.integral_literal_bivariateExpStacy_eq_half`,
  `Papers.arxiv_2303_10226.lintegral_rpow_expStacyMeasure_neg_one_boundary`,
  `Papers.arxiv_2303_10226.lintegral_rpow_expStacyMeasure_pos_one_boundary`,
  `Papers.arxiv_2303_10226.lintegral_sq_expStacyMeasure_two_boundary`: joint model witness and
  formalization-note counterexamples.

## Source correspondence

* `arXiv_2023.tex` (`arXiv:2303.10226v1`, Section 2, lines 94–206):
  - Definition 1 (`\label{Def:1}`, `\label{ExpStacyDensity}`, lines 96–125):
    `Papers.arxiv_2303_10226.expStacyPDFReal`, `Papers.arxiv_2303_10226.expStacyPDF`,
    `Papers.arxiv_2303_10226.expStacyMeasure`,
    `Papers.arxiv_2303_10226.integral_Ioi_kratzel_expStacy`,
    `Papers.arxiv_2303_10226.isProbabilityMeasure_expStacyMeasure`,
    `Papers.arxiv_2303_10226.expStacyPDFReal_one_right`,
    `Papers.arxiv_2303_10226.expStacyPDFReal_neg_one_right`.
  - Definition 2 (`\label{BivariateExpStacyDensity}`, lines 126–134):
    `Papers.arxiv_2303_10226.bivariateExpStacyIPDFReal`,
    `Papers.arxiv_2303_10226.bivariateExpStacyIPDF`,
    `Papers.arxiv_2303_10226.bivariateExpStacyIMeasure`,
    `Papers.arxiv_2303_10226.map_swap_compProd_expRateKernel_stacyMeasure`.
  - Theorem 1(a)–(h) and `c = 1` notes (lines 139–206):
    `Papers.arxiv_2303_10226.hasLaw_expStacyMeasure_of_hasCondDistrib`,
    `Papers.arxiv_2303_10226.hasLaw_const_mul_expStacyMeasure_of_hasCondDistrib`,
    `Papers.arxiv_2303_10226.identDistrib_div_of_hasCondDistrib_expRateKernel`,
    `Papers.arxiv_2303_10226.integrable_rpow_of_hasCondDistrib_expRateKernel_iff`,
    `Papers.arxiv_2303_10226.integral_rpow_of_hasCondDistrib_expRateKernel`,
    `Papers.arxiv_2303_10226.variance_of_hasCondDistrib_expRateKernel`,
    `Papers.arxiv_2303_10226.hasLaw_bivariateExpStacyIMeasure_of_hasCondDistrib`,
    `Papers.arxiv_2303_10226.identDistrib_pair_div_of_hasCondDistrib_expRateKernel`,
    `Papers.arxiv_2303_10226.hasCondDistrib_expStacyPosteriorKernel`,
    `Papers.arxiv_2303_10226.condExp_tau_given_xi_expStacy`,
    `Papers.arxiv_2303_10226.integral_id_expStacyPosteriorKernel`,
    `Papers.arxiv_2303_10226.condExp_xi_given_tau_expStacy`,
    `Papers.arxiv_2303_10226.expStacyPosteriorKernel_one_right`,
    `Papers.arxiv_2303_10226.integral_id_expStacyPosteriorKernel_one_right`.

## Formalization notes

Three minor statement discrepancies in `arXiv:2303.10226v1` (lines 94–206) are repaired and
accompanied by concrete counterexamples:
1. **Line 122 (`c = -1` Bessel specialization)**: the inline formula places `β` in the numerator
   rather than the denominator (`t / β`); `expStacyPDFReal_neg_one_right` gives the exact Bessel
   density and `expStacyPDFReal_neg_one_counterexample` refutes the literal formula at
   `(α, β, c, t) = (1/2, 2, -1, 2)`.
2. **Definition 2 (`\label{BivariateExpStacyDensity}`, line 129)**: the displayed joint density
   writes `t * x^(c * α - 1)` instead of `x * x^(c * α - 1) = x^(c * α)` from
   `P_τ(t | ξ = x) * P_ξ(x)`; the literal expression integrates to `⊤` at `(1, 1, 1)` and `1 / 2`
   at `(3, 1, 1)`.
3. **Theorem 1(d) (lines 145–146)**: weak inequalities `z ≥ -1`, `z / c ≤ α`, and
   `max(2 / c, 1 / c) ≤ α` diverge at the boundary (`lintegral_rpow_expStacyMeasure_eq_top`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2303_10226

open ProbabilityTheory

/-! ### 1. Univariate Exp-Stacy distribution -/

private lemma kratzel_shift_cond_of_ne_zero {α c : ℝ} (hα : 0 < α) (hc : c ≠ 0) (n : ℕ) :
    0 < -c ∨ -c * α - (n : ℝ) < 0 := by
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · exact Or.inl (neg_pos.mpr hc_neg)
  · have hmul : 0 < c * α := mul_pos hc_pos hα
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact Or.inr (by linarith)

/-- Real-valued probability density function of the Exp-Stacy distribution `Exp-St(α, β; c)`:
`P_τ(t) = |c| / (β * Γ(α)) * Z_{-c}^{-c * α - 1}(t / β)` for `0 < α`, `0 < β`, `c ≠ 0`, `0 < t`,
and `0` otherwise. -/
@[pp_nodot]
def expStacyPDFReal (α β c t : ℝ) : ℝ :=
  if 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < t then
    |c| / (β * Real.Gamma α) * Real.kratzel (-c) (-c * α - 1) (t / β)
  else 0

/-- Unfolds `Papers.arxiv_2303_10226.expStacyPDFReal`. -/
theorem expStacyPDFReal_def (α β c t : ℝ) :
    expStacyPDFReal α β c t =
      if 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < t then
        |c| / (β * Real.Gamma α) * Real.kratzel (-c) (-c * α - 1) (t / β)
      else 0 := by rfl

@[simp, grind =]
theorem expStacyPDFReal_of_pos {α β c t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (ht : 0 < t) :
    expStacyPDFReal α β c t =
      |c| / (β * Real.Gamma α) * Real.kratzel (-c) (-c * α - 1) (t / β) := by
  simp [expStacyPDFReal_def, hα, hβ, hc, ht]

@[simp, grind =]
theorem expStacyPDFReal_of_nonpos {α β c t : ℝ} (ht : t ≤ 0) : expStacyPDFReal α β c t = 0 := by
  simp [expStacyPDFReal_def, not_lt.mpr ht]

@[simp, grind =]
theorem expStacyPDFReal_of_not_valid {α β c : ℝ} (h : ¬ (0 < α ∧ 0 < β ∧ c ≠ 0)) (t : ℝ) :
    expStacyPDFReal α β c t = 0 := by
  rw [expStacyPDFReal_def]
  split_ifs with ht
  · exact (h ⟨ht.1, ht.2.1, ht.2.2.1⟩).elim
  · rfl

/-- `expStacyPDFReal` is nonnegative everywhere. -/
theorem expStacyPDFReal_nonneg (α β c t : ℝ) : 0 ≤ expStacyPDFReal α β c t := by
  rw [expStacyPDFReal_def]
  split_ifs with h
  · exact mul_nonneg (div_nonneg (abs_nonneg c) (mul_pos h.2.1 (Real.Gamma_pos_of_pos h.1)).le)
      (Real.kratzel_nonneg _ _ _)
  · exact le_rfl

/-- Strict positivity of `expStacyPDFReal` on `(0, ∞)` at valid parameters. -/
theorem expStacyPDFReal_pos {α β c t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (ht : 0 < t) :
    0 < expStacyPDFReal α β c t := by
  rw [expStacyPDFReal_of_pos hα hβ hc ht]
  have hk : 0 < Real.kratzel (-c) (-c * α - 1) (t / β) := by
    simpa using Real.kratzel_pos_of_pos (div_pos ht hβ) (kratzel_shift_cond_of_ne_zero hα hc 1)
  exact mul_pos (div_pos (abs_pos.mpr hc) (mul_pos hβ (Real.Gamma_pos_of_pos hα))) hk

/-- Measurability of `t ↦ expStacyPDFReal α β c t`. -/
@[fun_prop]
theorem measurable_expStacyPDFReal (α β c : ℝ) : Measurable (expStacyPDFReal α β c) := by
  unfold expStacyPDFReal
  exact Measurable.ite ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter measurableSet_Ioi))) (by fun_prop) measurable_const

/-- Extended nonnegative density `ENNReal.ofReal (expStacyPDFReal α β c t)` of `Exp-St(α, β; c)`. -/
@[pp_nodot]
def expStacyPDF (α β c t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (expStacyPDFReal α β c t)

/-- Unfolds `Papers.arxiv_2303_10226.expStacyPDF`. -/
theorem expStacyPDF_def (α β c t : ℝ) :
    expStacyPDF α β c t = ENNReal.ofReal (expStacyPDFReal α β c t) := by rfl

@[fun_prop]
theorem measurable_expStacyPDF (α β c : ℝ) : Measurable (expStacyPDF α β c) :=
  (measurable_expStacyPDFReal α β c).ennreal_ofReal

/-- Probability measure of the Exp-Stacy distribution `Exp-St(α, β; c)` on `ℝ`. -/
@[pp_nodot]
def expStacyMeasure (α β c : ℝ) : Measure ℝ :=
  volume.withDensity (expStacyPDF α β c)

/-- Unfolds `Papers.arxiv_2303_10226.expStacyMeasure`. -/
theorem expStacyMeasure_def (α β c : ℝ) :
    expStacyMeasure α β c = volume.withDensity (expStacyPDF α β c) := by rfl

/-- `expStacyMeasure α β c` is atomless (`NullSingletonClass`). -/
instance instNullSingletonClassExpStacyMeasure (α β c : ℝ) :
    NullSingletonClass (expStacyMeasure α β c) := by
  rw [expStacyMeasure_def]; infer_instance

/-- Properness integral identity: for `0 < α`, `0 < β`, and `c ≠ 0`,
`∫ t in Ioi 0, Real.kratzel (-c) (-c * α - 1) (t / β) = β * Real.Gamma α / |c|`. -/
theorem integral_Ioi_kratzel_expStacy {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) :
    ∫ t in Ioi (0 : ℝ), Real.kratzel (-c) (-c * α - 1) (t / β) = β * Real.Gamma α / |c| := by
  have hdiv : (-c * α - 1 + 1) / (-c) = α := by
    field_simp [neg_ne_zero.mpr hc]; ring
  have hm := Real.integral_Ioi_rpow_mul_kratzel_div (ρ := -c) (ν := -c * α - 1) (s := 1)
    (neg_ne_zero.mpr hc) hβ zero_lt_one (by rw [hdiv]; exact hα)
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, abs_neg, Real.Gamma_one, mul_one,
    hdiv] at hm
  rw [hm]; ring

/-- Mixture representation: `(stacyMeasure α β c ⊗ₘ expRateKernel).snd = expStacyMeasure α β c`. -/
theorem snd_compProd_expRateKernel_stacyMeasure {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc : c ≠ 0) :
    (stacyMeasure α β c ⊗ₘ expRateKernel).snd = expStacyMeasure α β c := by
  have hμ : stacyMeasure α β c = volume.withDensity (ENNReal.ofReal ∘ stacyPDFReal α β c) :=
    (stacyMeasure_eq_withDensity α β c).trans (by rw [funext (stacyPDF_def α β c)]; rfl)
  rw [snd_compProd_expRateKernel hμ (measurable_stacyPDFReal α β c) (stacyPDFReal_nonneg α β c)
      (fun x hx ↦ stacyPDFReal_of_nonpos hx), expStacyMeasure_def]
  refine withDensity_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [expStacyPDF_def]
  congr 1
  by_cases ht : 0 < t
  · rw [ite_eq_left ht, expStacyPDFReal_of_pos hα hβ hc ht]
    have hcongr : ∫ x in Ioi (0 : ℝ), x * Real.exp (-(t * x)) * stacyPDFReal α β c x =
        |c| * β ^ (c * α) / Real.Gamma α *
          ∫ x in Ioi (0 : ℝ), x ^ (c * α + (1 : ℕ) - 1) * Real.exp (-((β * x) ^ c) - t * x) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      rw [stacyPDFReal_of_pos hα hβ hc hx, Nat.cast_one, add_sub_cancel_right]
      have hxpow : x * x ^ (c * α - 1) = x ^ (c * α) := by
        calc x * x ^ (c * α - 1) = x ^ (1 : ℝ) * x ^ (c * α - 1) := by rw [Real.rpow_one]
          _ = x ^ (c * α) := by rw [← Real.rpow_add hx, add_sub_cancel]
      have hexp : Real.exp (-(t * x)) * Real.exp (-((β * x) ^ c)) =
          Real.exp (-((β * x) ^ c) - t * x) := by rw [← Real.exp_add]; congr 1; ring
      calc x * Real.exp (-(t * x)) *
            (|c| * β ^ (c * α) / Real.Gamma α * x ^ (c * α - 1) * Real.exp (-((β * x) ^ c)))
          = |c| * β ^ (c * α) / Real.Gamma α * (x * x ^ (c * α - 1)) *
              (Real.exp (-(t * x)) * Real.exp (-((β * x) ^ c))) := by ring
        _ = |c| * β ^ (c * α) / Real.Gamma α *
              (x ^ (c * α) * Real.exp (-((β * x) ^ c) - t * x)) := by rw [hxpow, hexp]; ring
    rw [hcongr, Real.integral_Ioi_stacy_laplace_nat hα hβ hc 1 ht, Nat.cast_one]
    have hbp : β ^ (c * α) * β ^ (-(c * α + 1)) = β⁻¹ := by
      rw [← Real.rpow_add hβ, show c * α + -(c * α + 1) = -1 by ring, Real.rpow_neg_one]
    calc |c| * β ^ (c * α) / Real.Gamma α *
          (β ^ (-(c * α + 1)) * Real.kratzel (-c) (-c * α - 1) (t / β))
        = |c| / Real.Gamma α * (β ^ (c * α) * β ^ (-(c * α + 1))) *
            Real.kratzel (-c) (-c * α - 1) (t / β) := by ring
      _ = |c| / (β * Real.Gamma α) * Real.kratzel (-c) (-c * α - 1) (t / β) := by rw [hbp]; ring
  · rw [ite_eq_right ht, expStacyPDFReal_of_nonpos (not_lt.mp ht)]

/-- For `0 < α`, `0 < β`, and `c ≠ 0`, `expStacyMeasure α β c` is a probability measure. -/
theorem isProbabilityMeasure_expStacyMeasure {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) :
    IsProbabilityMeasure (expStacyMeasure α β c) := by
  have hst : IsProbabilityMeasure (stacyMeasure α β c) := isProbabilityMeasure_stacyMeasure hα hβ hc
  rw [← snd_compProd_expRateKernel_stacyMeasure hα hβ hc]
  infer_instance

/-- Almost every sample from `expStacyMeasure α β c` lies in `(0, ∞)`. -/
theorem ae_pos_expStacyMeasure (α β c : ℝ) : ∀ᵐ t ∂expStacyMeasure α β c, 0 < t := by
  rw [expStacyMeasure_def, ae_withDensity_iff (measurable_expStacyPDF α β c)]
  refine ae_of_all _ fun t ht ↦ ?_
  by_contra hle
  rw [expStacyPDF_def, expStacyPDFReal_of_nonpos (not_lt.mp hle), ENNReal.ofReal_zero] at ht
  exact ht rfl

/-- If `HasLaw τ (expStacyMeasure α β c) P`, then `τ` has a Lebesgue density. -/
theorem hasPDF_of_hasLaw_expStacyMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → ℝ} {α β c : ℝ} (hτ : HasLaw τ (expStacyMeasure α β c) P) : HasPDF τ P := by
  rw [expStacyMeasure_def] at hτ
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity (measurable_expStacyPDF α β c).aemeasurable
    hτ

/-- If `HasLaw τ (expStacyMeasure α β c) P`, then `pdf τ P =ᵐ[volume] expStacyPDF α β c`. -/
theorem pdf_eq_expStacyPDF_of_hasLaw_expStacyMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {τ : Ω → ℝ} {α β c : ℝ} (hτ : HasLaw τ (expStacyMeasure α β c) P) :
    pdf τ P =ᵐ[volume] expStacyPDF α β c := by
  rw [expStacyMeasure_def] at hτ
  exact TauCeti.Probability.pdf_eq_of_hasLaw_withDensity (measurable_expStacyPDF α β c).aemeasurable
    hτ

/-- If `HasLaw τ (expStacyMeasure α β c) P`, then `0 < τ` almost surely. -/
theorem ae_pos_of_hasLaw_expStacyMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → ℝ} {α β c : ℝ} (hτ : HasLaw τ (expStacyMeasure α β c) P) : ∀ᵐ ω ∂P, 0 < τ ω :=
  (hτ.ae_iff measurableSet_Ioi.mem).mpr (ae_pos_expStacyMeasure α β c)

/-- Lomax / shifted-Pareto closed form at `c = 1`: for `0 < α`, `0 < β`, and `0 < t`,
`expStacyPDFReal α β 1 t = α * β ^ α / (t + β) ^ (α + 1)`. -/
theorem expStacyPDFReal_one_right {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) :
    expStacyPDFReal α β 1 t = α * β ^ α / (t + β) ^ (α + 1) := by
  have htβ : -1 < t / β := by linarith [div_pos ht hβ]
  rw [expStacyPDFReal_of_pos hα hβ one_ne_zero ht, abs_one,
    show (-1 : ℝ) * α - 1 = -(α + 1) by ring,
    Real.kratzel_neg_one_left htβ (by linarith : -(α + 1) < 0), neg_neg,
    Real.Gamma_add_one hα.ne']
  have h1t : 1 + t / β = (t + β) / β := by field_simp [hβ.ne']; ring
  have hpow : ((t + β) / β) ^ (-(α + 1)) = β ^ (α + 1) / (t + β) ^ (α + 1) := by
    rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) hβ.le, inv_div]
  have hb : β ^ (α + 1) = β ^ α * β := by rw [Real.rpow_add hβ, Real.rpow_one]
  rw [h1t, hpow, hb]
  field_simp [hβ.ne', (Real.Gamma_pos_of_pos hα).ne',
    (Real.rpow_pos_of_pos (by positivity : 0 < t + β) (α + 1)).ne']

/-- Repaired Macdonald modified Bessel closed form at `c = -1`: for `0 < α`, `0 < β`, and `0 < t`,
`expStacyPDFReal α β (-1) t =
  2 / (β * Γ(α)) * (t / β) ^ ((α - 1) / 2) * Real.besselK (α - 1) (2 * √(t / β))`. -/
theorem expStacyPDFReal_neg_one_right {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) :
    expStacyPDFReal α β (-1) t =
      2 / (β * Real.Gamma α) * (t / β) ^ ((α - 1) / 2) * Real.besselK (α - 1) (2 * √(t / β)) := by
  rw [expStacyPDFReal_of_pos hα hβ (by norm_num) ht, abs_neg, abs_one, neg_neg, one_mul,
    Real.kratzel_one_left (div_pos ht hβ)]
  ring

/-- Counterexample to the literal inline `c = -1` expression at `(α, β, c, t) = (1 / 2, 2, -1, 2)`.
-/
theorem expStacyPDFReal_neg_one_counterexample :
    expStacyPDFReal (1 / 2) 2 (-1) 2 ≠
      2 * (2 / Real.Gamma (1 / 2)) * √(((2 : ℝ) * 2) ^ ((1 / 2 : ℝ) - 1)) *
        Real.besselK ((1 / 2 : ℝ) - 1) (2 * √((2 : ℝ) * 2)) := by
  rw [expStacyPDFReal_neg_one_right (by norm_num) (by norm_num) (by norm_num)]
  have h2div : (2 : ℝ) / 2 = 1 := by norm_num
  have hsqrt4 : √((2 : ℝ) * 2) = 2 := by
    rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have h4pow : ((2 : ℝ) * 2) ^ ((1 / 2 : ℝ) - 1) = 1 / 2 := by
    rw [show (2 : ℝ) * 2 = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]; norm_num
  rw [h2div, Real.one_rpow, mul_one, Real.sqrt_one, mul_one, h4pow, hsqrt4,
    show (2 : ℝ) * 2 = 4 by norm_num, show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
  have hb4_le : Real.besselK (-1 / 2) 4 ≤ Real.exp (-2) * Real.besselK (-1 / 2) 2 := by
    rw [Real.besselK_def, Real.besselK_def, ← integral_const_mul]
    refine setIntegral_mono_on (Real.integrableOn_exp_neg_mul_cosh_mul_cosh _ (by norm_num))
      ((Real.integrableOn_exp_neg_mul_cosh_mul_cosh _ (by norm_num)).const_mul _)
      measurableSet_Ioi fun u _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.cosh_pos _).le
    have hcosh : 1 ≤ Real.cosh u := by
      rw [Real.cosh_eq]
      have h := mul_inv_cancel₀ (Real.exp_pos u).ne'
      rw [← Real.exp_neg] at h
      have hsq : 0 ≤ (Real.exp u - 1) ^ 2 * Real.exp (-u) :=
        mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      have hexp : (Real.exp u - 1) ^ 2 * Real.exp (-u) = Real.exp u - 2 + Real.exp (-u) := by
        linear_combination (Real.exp u - 2) * h
      linarith
    linarith
  have hcoef_lt : 4 * √(1 / 2 : ℝ) * Real.exp (-2) < 1 := by
    have hexp1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hexp2 : 4 < Real.exp 2 := by
      have hsq : (2 : ℝ) * 2 < Real.exp 1 * Real.exp 1 :=
        mul_lt_mul'' hexp1 hexp1 zero_le_two zero_le_two
      rwa [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) * 2 = 4 by norm_num]
        at hsq
    have hs1 : √(1 / 2 : ℝ) < √1 := Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    rw [Real.sqrt_one] at hs1
    have hlt_exp : 4 * √(1 / 2 : ℝ) < Real.exp 2 := (by linarith : 4 * √(1 / 2 : ℝ) < 4).trans hexp2
    calc 4 * √(1 / 2 : ℝ) * Real.exp (-2)
        < Real.exp 2 * Real.exp (-2) := mul_lt_mul_of_pos_right hlt_exp (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hk2_pos : 0 < Real.besselK (-1 / 2) 2 := Real.besselK_pos _ (by norm_num)
  have hg_pos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have h1 : 4 * √(1 / 2 : ℝ) * Real.besselK (-1 / 2) 4 < Real.besselK (-1 / 2) 2 := by
    calc 4 * √(1 / 2 : ℝ) * Real.besselK (-1 / 2) 4
        ≤ 4 * √(1 / 2 : ℝ) * (Real.exp (-2) * Real.besselK (-1 / 2) 2) :=
          mul_le_mul_of_nonneg_left hb4_le (by positivity)
      _ = (4 * √(1 / 2 : ℝ) * Real.exp (-2)) * Real.besselK (-1 / 2) 2 := by ring
      _ < 1 * Real.besselK (-1 / 2) 2 := mul_lt_mul_of_pos_right hcoef_lt hk2_pos
      _ = Real.besselK (-1 / 2) 2 := one_mul _
  have h2 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hg_pos)
  have hrhs_lt :
      2 * (2 / Real.Gamma (1 / 2)) * √(1 / 2 : ℝ) * Real.besselK (-1 / 2) 4 <
        2 / (2 * Real.Gamma (1 / 2)) * Real.besselK (-1 / 2) 2 := by
    linarith [show (Real.Gamma (1 / 2))⁻¹ * (4 * √(1 / 2 : ℝ) * Real.besselK (-1 / 2) 4) =
        2 * (2 / Real.Gamma (1 / 2)) * √(1 / 2 : ℝ) * Real.besselK (-1 / 2) 4 by ring,
      show (Real.Gamma (1 / 2))⁻¹ * Real.besselK (-1 / 2) 2 =
        2 / (2 * Real.Gamma (1 / 2)) * Real.besselK (-1 / 2) 2 by field_simp [hg_pos.ne']]
  exact hrhs_lt.ne'

/-! ### 2. Bivariate Exp-Stacy distribution of the first kind -/

/-- Repaired joint density of the bivariate Exp-Stacy distribution `Exp-Stacy-I(α, β; c)` on
`ℝ × ℝ`, matching `P_τ(t | ξ = x) * P_ξ(x)` on `(0, ∞) × (0, ∞)`. -/
@[pp_nodot]
def bivariateExpStacyIPDFReal (α β c : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < p.1 ∧ 0 < p.2 then
    |c| * β ^ (c * α) / Real.Gamma α * p.2 ^ (c * α) * Real.exp (-((β * p.2) ^ c) - p.1 * p.2)
  else 0

/-- Unfolds `Papers.arxiv_2303_10226.bivariateExpStacyIPDFReal`. -/
theorem bivariateExpStacyIPDFReal_def (α β c : ℝ) (p : ℝ × ℝ) :
    bivariateExpStacyIPDFReal α β c p =
      if 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < p.1 ∧ 0 < p.2 then
        |c| * β ^ (c * α) / Real.Gamma α * p.2 ^ (c * α) * Real.exp (-((β * p.2) ^ c) - p.1 * p.2)
      else 0 := by rfl

@[simp, grind =]
theorem bivariateExpStacyIPDFReal_of_pos {α β c t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (ht : 0 < t) (hx : 0 < x) :
    bivariateExpStacyIPDFReal α β c (t, x) =
      |c| * β ^ (c * α) / Real.Gamma α * x ^ (c * α) * Real.exp (-((β * x) ^ c) - t * x) := by
  simp [bivariateExpStacyIPDFReal_def, hα, hβ, hc, ht, hx]

/-- `bivariateExpStacyIPDFReal` is nonnegative everywhere. -/
theorem bivariateExpStacyIPDFReal_nonneg (α β c : ℝ) (p : ℝ × ℝ) :
    0 ≤ bivariateExpStacyIPDFReal α β c p := by
  rw [bivariateExpStacyIPDFReal_def]
  split_ifs with h
  · obtain ⟨hα, hβ, _, _, hx⟩ := h
    exact mul_nonneg
      (mul_nonneg (div_nonneg (mul_nonneg (abs_nonneg c) (Real.rpow_pos_of_pos hβ _).le)
        (Real.Gamma_pos_of_pos hα).le) (Real.rpow_pos_of_pos hx _).le)
      (Real.exp_pos _).le
  · exact le_rfl

@[fun_prop]
theorem measurable_bivariateExpStacyIPDFReal (α β c : ℝ) :
    Measurable (bivariateExpStacyIPDFReal α β c) := by
  unfold bivariateExpStacyIPDFReal
  have hs : MeasurableSet {p : ℝ × ℝ | 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < p.1 ∧ 0 < p.2} :=
    (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const measurable_snd))))
  exact Measurable.ite hs (by fun_prop) measurable_const

/-- Extended nonnegative joint density of `Exp-Stacy-I(α, β; c)`. -/
@[pp_nodot]
def bivariateExpStacyIPDF (α β c : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (bivariateExpStacyIPDFReal α β c p)

/-- Unfolds `Papers.arxiv_2303_10226.bivariateExpStacyIPDF`. -/
theorem bivariateExpStacyIPDF_def (α β c : ℝ) (p : ℝ × ℝ) :
    bivariateExpStacyIPDF α β c p = ENNReal.ofReal (bivariateExpStacyIPDFReal α β c p) := by rfl

@[fun_prop]
theorem measurable_bivariateExpStacyIPDF (α β c : ℝ) : Measurable (bivariateExpStacyIPDF α β c) :=
  (measurable_bivariateExpStacyIPDFReal α β c).ennreal_ofReal

/-- Joint measure `Exp-Stacy-I(α, β; c)` on `ℝ × ℝ`. -/
@[pp_nodot]
def bivariateExpStacyIMeasure (α β c : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (bivariateExpStacyIPDF α β c)

/-- Unfolds `Papers.arxiv_2303_10226.bivariateExpStacyIMeasure`. -/
theorem bivariateExpStacyIMeasure_def (α β c : ℝ) :
    bivariateExpStacyIMeasure α β c = volume.withDensity (bivariateExpStacyIPDF α β c) := by rfl

/-- Exact identification of `(stacyMeasure α β c ⊗ₘ expRateKernel).map Prod.swap` with
`bivariateExpStacyIMeasure α β c`. -/
theorem map_swap_compProd_expRateKernel_stacyMeasure {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc : c ≠ 0) :
    (stacyMeasure α β c ⊗ₘ expRateKernel).map Prod.swap = bivariateExpStacyIMeasure α β c := by
  have hμ : stacyMeasure α β c = volume.withDensity (ENNReal.ofReal ∘ stacyPDFReal α β c) :=
    (stacyMeasure_eq_withDensity α β c).trans (by rw [funext (stacyPDF_def α β c)]; rfl)
  rw [map_swap_compProd_expRateKernel hμ (measurable_stacyPDFReal α β c) (stacyPDFReal_nonneg α β c)
      (fun x hx ↦ stacyPDFReal_of_nonpos hx), bivariateExpStacyIMeasure_def]
  refine withDensity_congr_ae (ae_of_all _ fun ⟨t, x⟩ ↦ ?_)
  dsimp only
  rw [bivariateExpStacyIPDF_def]
  congr 1
  by_cases htx : 0 < t ∧ 0 < x
  · obtain ⟨ht, hx⟩ := htx
    rw [ite_eq_left (⟨ht, hx⟩ : 0 < t ∧ 0 < x), stacyPDFReal_of_pos hα hβ hc hx,
      bivariateExpStacyIPDFReal_of_pos hα hβ hc ht hx]
    have hxpow : x * x ^ (c * α - 1) = x ^ (c * α) := by
      calc x * x ^ (c * α - 1) = x ^ (1 : ℝ) * x ^ (c * α - 1) := by rw [Real.rpow_one]
        _ = x ^ (c * α) := by rw [← Real.rpow_add hx, add_sub_cancel]
    have hexp : Real.exp (-(t * x)) * Real.exp (-((β * x) ^ c)) =
        Real.exp (-((β * x) ^ c) - t * x) := by rw [← Real.exp_add]; congr 1; ring
    calc x * Real.exp (-(t * x)) *
          (|c| * β ^ (c * α) / Real.Gamma α * x ^ (c * α - 1) * Real.exp (-((β * x) ^ c)))
        = |c| * β ^ (c * α) / Real.Gamma α * (x * x ^ (c * α - 1)) *
            (Real.exp (-(t * x)) * Real.exp (-((β * x) ^ c))) := by ring
      _ = |c| * β ^ (c * α) / Real.Gamma α * x ^ (c * α) *
            Real.exp (-((β * x) ^ c) - t * x) := by rw [hxpow, hexp]
  · rw [ite_eq_right htx, bivariateExpStacyIPDFReal_def,
      ite_eq_right fun h ↦ htx ⟨h.2.2.2.1, h.2.2.2.2⟩]

/-- `bivariateExpStacyIMeasure α β c` is a probability measure at valid parameters. -/
theorem isProbabilityMeasure_bivariateExpStacyIMeasure {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc : c ≠ 0) :
    IsProbabilityMeasure (bivariateExpStacyIMeasure α β c) := by
  have hst : IsProbabilityMeasure (stacyMeasure α β c) := isProbabilityMeasure_stacyMeasure hα hβ hc
  rw [← map_swap_compProd_expRateKernel_stacyMeasure hα hβ hc]
  exact (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance

/-- Counterexample 1 to the literal displayed joint density: at `(α, β, c) = (1, 1, 1)`, the
literal integrand `t * x ^ (c * α - 1) * exp (-((β * x) ^ c) - t * x)` integrates to `⊤` on
`(0, ∞) × (0, ∞)`. -/
theorem lintegral_literal_bivariateExpStacy_eq_top :
    ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      ENNReal.ofReal
        (|(1 : ℝ)| * p.1 * (1 : ℝ) ^ ((1 : ℝ) * 1) / Real.Gamma 1 *
          p.2 ^ ((1 : ℝ) * 1 - 1) * Real.exp (-(((1 : ℝ) * p.2) ^ (1 : ℝ)) - p.1 * p.2)) = ⊤ := by
  have hcongr : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        ENNReal.ofReal
          (|(1 : ℝ)| * p.1 * (1 : ℝ) ^ ((1 : ℝ) * 1) / Real.Gamma 1 *
            p.2 ^ ((1 : ℝ) * 1 - 1) * Real.exp (-(((1 : ℝ) * p.2) ^ (1 : ℝ)) - p.1 * p.2)) =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ENNReal.ofReal (p.1 * Real.exp (-p.2 - p.1 * p.2)) := by
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun ⟨t, x⟩ _ ↦ ?_
    simp [Real.Gamma_one]
  rw [hcongr, Measure.volume_eq_prod, setLIntegral_prod_symm _ (by fun_prop)]
  by_contra hne
  have hlt : (∫⁻ x in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (t * Real.exp (-x - t * x))) < ⊤ := lt_top_iff_ne_top.mpr hne
  have hinner : ∀ x ∈ Ioi (0 : ℝ),
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-x - t * x))) =
        ENNReal.ofReal (Real.exp (-x) * x ^ (-2 : ℝ)) := by
    intro x (hx : 0 < x)
    have h1 : IntegrableOn (fun t : ℝ ↦ t ^ ((2 : ℝ) - 1) * Real.exp (-(x * t))) (Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2 - 1) (b := x)
        (by norm_num) one_pos hx).congr_fun
        (fun t _ ↦ by dsimp only; rw [Real.rpow_one, neg_mul]) measurableSet_Ioi
    have hint_t : IntegrableOn
        (fun t : ℝ ↦ Real.exp (-x) * (t ^ ((2 : ℝ) - 1) * Real.exp (-(x * t)))) (Ioi 0) :=
      h1.const_mul (Real.exp (-x))
    have heq_t : EqOn (fun t : ℝ ↦ t * Real.exp (-x - t * x))
        (fun t : ℝ ↦ Real.exp (-x) * (t ^ ((2 : ℝ) - 1) * Real.exp (-(x * t)))) (Ioi 0) := by
      intro t _
      norm_num
      rw [sub_eq_add_neg, Real.exp_add, mul_comm t x]
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ congrArg ENNReal.ofReal (heq_t ht)),
      ← ofReal_integral_eq_lintegral_ofReal hint_t
        (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun t (ht : 0 < t) ↦ by
          positivity),
      integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) two_pos hx,
      Real.Gamma_two, mul_one, one_div, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner] at hlt
  have hfin : HasFiniteIntegral (fun x : ℝ ↦ Real.exp (-x) * x ^ (-2 : ℝ))
      (volume.restrict (Ioi 0)) := by
    rw [hasFiniteIntegral_iff_eNorm]
    refine (setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_).trans_lt hlt
    exact Real.eNorm_eq_ofReal (by positivity)
  have hint_Ioi : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ (-2 : ℝ)) (Ioi 0) :=
    ⟨(by fun_prop : Measurable fun x : ℝ ↦ Real.exp (-x) * x ^ (-2 : ℝ)).aestronglyMeasurable,
      hfin⟩
  have hint0 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ (-2 : ℝ)) (Ioo 0 1) :=
    hint_Ioi.mono_set Ioo_subset_Ioi_self
  have hpow : IntegrableOn (fun x : ℝ ↦ Real.exp (-1) * x ^ (-2 : ℝ)) (Ioo 0 1) := by
    refine hint0.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x ⟨hx0, hx1⟩
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx0 _))]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
      (Real.rpow_pos_of_pos hx0 _).le
  have hpow' : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Ioo (0 : ℝ) 1) := by
    rw [IntegrableOn]
    simpa [inv_mul_cancel_left₀ (Real.exp_pos (-1)).ne'] using hpow.const_mul (Real.exp (-1))⁻¹
  have hgt := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hpow'
  linarith

/-- Counterexample 2 to the literal displayed joint density: at `(α, β, c) = (3, 1, 1)`, the
literal integrand integrates over `(0, ∞) × (0, ∞)` to `1 / 2 ≠ 1`. -/
theorem integral_literal_bivariateExpStacy_eq_half :
    ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      |(1 : ℝ)| * p.1 * (1 : ℝ) ^ ((1 : ℝ) * 3) / Real.Gamma 3 *
        p.2 ^ ((1 : ℝ) * 3 - 1) * Real.exp (-(((1 : ℝ) * p.2) ^ (1 : ℝ)) - p.1 * p.2) = 1 / 2 := by
  have hΓ3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  let K : ℝ × ℝ → ℝ := fun p ↦
    (1 / 2 : ℝ) * (p.2 ^ 2 * Real.exp (-p.2)) * (p.1 * Real.exp (-(p.2 * p.1)))
  have hcongr : EqOn (fun p : ℝ × ℝ ↦
        |(1 : ℝ)| * p.1 * (1 : ℝ) ^ ((1 : ℝ) * 3) / Real.Gamma 3 *
          p.2 ^ ((1 : ℝ) * 3 - 1) * Real.exp (-(((1 : ℝ) * p.2) ^ (1 : ℝ)) - p.1 * p.2))
      K (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    rintro ⟨t, x⟩ ⟨_, _⟩
    dsimp only [K]
    norm_num [hΓ3]
    rw [sub_eq_add_neg, Real.exp_add, mul_comm t x]
    ring
  have hinner_int : ∀ x > (0 : ℝ), IntegrableOn (fun t : ℝ ↦ t * Real.exp (-(x * t))) (Ioi 0) := by
    intro x hx
    exact (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2 - 1) (b := x)
      (by norm_num) one_pos hx).congr_fun
      (fun t _ ↦ by dsimp only; norm_num) measurableSet_Ioi
  have hinner_val : ∀ x > (0 : ℝ),
      ∫ t in Ioi (0 : ℝ), t * Real.exp (-(x * t)) = x ^ (-2 : ℝ) := by
    intro x hx
    have hm := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) two_pos hx
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.Gamma_two, mul_one, one_div, Real.inv_rpow hx.le,
      ← Real.rpow_neg hx.le] at hm
    rw [← hm]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [Real.rpow_one]
  have hprod_int : Integrable K
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' (by fun_prop : Measurable K).aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (hinner_int x hx).const_mul ((1 / 2 : ℝ) * (x ^ 2 * Real.exp (-x)))
    · have hexp_half : IntegrableOn (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-x)) (Ioi 0) :=
        (integrableOn_exp_neg_Ioi 0).const_mul (1 / 2 : ℝ)
      refine hexp_half.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
      dsimp only [K]
      have hn : (∫ t in Ioi (0 : ℝ),
            ‖(1 / 2 : ℝ) * (x ^ 2 * Real.exp (-x)) * (t * Real.exp (-(x * t)))‖) =
          (1 / 2 : ℝ) * (x ^ 2 * Real.exp (-x)) *
            ∫ t in Ioi (0 : ℝ), t * Real.exp (-(x * t)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        exact Real.norm_of_nonneg (by positivity)
      have hxx : x ^ (2 : ℝ) * x ^ (-2 : ℝ) = 1 := by
        rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
      rw [hn, hinner_val x hx, ← Real.rpow_two]
      linear_combination -(1 / 2 : ℝ) * Real.exp (-x) * hxx
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) hcongr,
    Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hprod_int]
  have houter : ∫ x in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), K (t, x) =
      (1 / 2 : ℝ) * ∫ x in Ioi (0 : ℝ), Real.exp (-x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    dsimp only [K]
    have hxx : x ^ (2 : ℝ) * x ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
    rw [integral_const_mul, hinner_val x hx, ← Real.rpow_two]
    linear_combination (1 / 2 : ℝ) * Real.exp (-x) * hxx
  rw [houter, integral_exp_neg_Ioi_zero, mul_one]

/-! ### 3. Marginal law, scaling, quotient representation, moments, and joint law -/

/-- Marginal Exp-Stacy law: if `ξ ∼ Stacy(α, β; c)` and `(τ | ξ) ∼ expRateKernel`, then
`τ ∼ Exp-St(α, β; c)`. -/
theorem hasLaw_expStacyMeasure_of_hasCondDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ τ : Ω → ℝ} {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hξ : HasLaw ξ (stacyMeasure α β c) P) (hτ : HasCondDistrib τ ξ expRateKernel P) :
    HasLaw τ (expStacyMeasure α β c) P := by
  have hpair : HasLaw (fun ω ↦ (ξ ω, τ ω)) (stacyMeasure α β c ⊗ₘ expRateKernel) P :=
    hξ.prodMk_of_hasCondDistrib hτ
  rw [← snd_compProd_expRateKernel_stacyMeasure hα hβ hc]
  exact
    (hasLaw_map (P := stacyMeasure α β c ⊗ₘ expRateKernel) measurable_snd.aemeasurable).fun_comp
      hpair

/-- Measure-level positive scaling: pushing `Exp-St(α, β; c)` forward along `t ↦ k * t` (`0 < k`)
yields `Exp-St(α, k * β; c)`. -/
theorem expStacyMeasure_map_const_mul {α β c k : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hk : 0 < k) :
    (expStacyMeasure α β c).map (fun t : ℝ ↦ k * t) = expStacyMeasure α (k * β) c := by
  rw [expStacyMeasure_def, expStacyMeasure_def,
    show (fun t : ℝ ↦ k * t) = fun t ↦ 0 + k * t by ext; simp,
    TauCeti.Probability.map_affine_withDensity_volume _ hk.ne']
  refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
  rw [TauCeti.Probability.affineDensity_apply, sub_zero, expStacyPDF_def, expStacyPDF_def]
  by_cases hy : 0 < y
  · rw [expStacyPDFReal_of_pos hα hβ hc (div_pos hy hk),
      expStacyPDFReal_of_pos hα (mul_pos hk hβ) hc hy,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg k)), abs_of_pos hk]
    congr 1
    rw [div_div]
    field_simp [hk.ne', hβ.ne', (Real.Gamma_pos_of_pos hα).ne']
  · have hy' : y ≤ 0 := not_lt.mp hy
    rw [expStacyPDFReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hy' hk.le),
      expStacyPDFReal_of_nonpos hy', ENNReal.ofReal_zero, mul_zero]

/-- Standalone random-variable positive scaling for `Exp-St(α, β; c)`. -/
theorem hasLaw_const_mul_of_hasLaw_expStacyMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → ℝ} {α β c k : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hk : 0 < k)
    (hτ : HasLaw τ (expStacyMeasure α β c) P) :
    HasLaw (fun ω ↦ k * τ ω) (expStacyMeasure α (k * β) c) P := by
  rw [← expStacyMeasure_map_const_mul hα hβ hc hk]
  exact (hasLaw_map (X := fun t : ℝ ↦ k * t) (by fun_prop)).fun_comp hτ

/-- Positive scaling of conditionally exponential Stacy mixtures: for `0 < k`,
`k * τ ∼ Exp-St(α, k * β; c)`. -/
theorem hasLaw_const_mul_expStacyMeasure_of_hasCondDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ τ : Ω → ℝ} {α β c k : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hk : 0 < k) (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hτ : HasCondDistrib τ ξ expRateKernel P) :
    HasLaw (fun ω ↦ k * τ ω) (expStacyMeasure α (k * β) c) P :=
  hasLaw_const_mul_of_hasLaw_expStacyMeasure hα hβ hc hk
    (hasLaw_expStacyMeasure_of_hasCondDistrib hα hβ hc hξ hτ)

/-- Quotient representation: if `ξ ∼ Stacy(α, β; c)`, `η ∼ Exp(1)`, and `ξ` and `η` are
independent, then `η / ξ ∼ Exp-St(α, β; c)`. -/
theorem hasLaw_div_expStacyMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ η : Ω → ℝ} {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hξ : HasLaw ξ (stacyMeasure α β c) P) (hη : HasLaw η (expMeasure 1) P)
    (hind : IndepFun ξ η P) :
    HasLaw (fun ω ↦ η ω / ξ ω) (expStacyMeasure α β c) P :=
  hasLaw_expStacyMeasure_of_hasCondDistrib hα hβ hc hξ
    (hasCondDistrib_div_expRateKernel hη hind (ae_pos_of_hasLaw_stacyMeasure hξ) hξ.aemeasurable)

/-- Distributional equivalence `τ =ᵈ η / ξ` when `η ∼ Exp(1)` is independent of `ξ`. -/
theorem identDistrib_div_of_hasCondDistrib_expRateKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ τ η : Ω → ℝ} {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hξ : HasLaw ξ (stacyMeasure α β c) P) (hτ : HasCondDistrib τ ξ expRateKernel P)
    (hη : HasLaw η (expMeasure 1) P) (hind : IndepFun ξ η P) :
    IdentDistrib τ (fun ω ↦ η ω / ξ ω) P P :=
  (hasLaw_expStacyMeasure_of_hasCondDistrib hα hβ hc hξ hτ).identDistrib
    (hasLaw_div_expStacyMeasure hα hβ hc hξ hη hind)

/-- Measure-level moment divergence for `expStacyMeasure α β c` outside `-1 < z ∧ z / c < α`. -/
theorem lintegral_rpow_expStacyMeasure_eq_top {α β c z : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc : c ≠ 0) (hz : z ≤ -1 ∨ α ≤ z / c) :
    ∫⁻ t, ENNReal.ofReal (t ^ z) ∂expStacyMeasure α β c = ⊤ := by
  have hst : IsProbabilityMeasure (stacyMeasure α β c) := isProbabilityMeasure_stacyMeasure hα hβ hc
  rw [← snd_compProd_expRateKernel_stacyMeasure hα hβ hc, Measure.snd,
    lintegral_map (by fun_prop) measurable_snd,
    Measure.lintegral_compProd (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 ^ z)) (by fun_prop)]
  rcases le_or_gt z (-1) with hz1 | hz1
  · have hae : (fun x : ℝ ↦ ∫⁻ t, ENNReal.ofReal (t ^ z) ∂expRateKernel x) =ᵐ[stacyMeasure α β c]
        fun _ ↦ (⊤ : ℝ≥0∞) := by
      filter_upwards [ae_pos_stacyMeasure α β c] with x hx
      exact lintegral_rpow_expRateKernel_eq_top hx hz1
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  · have hzc : α ≤ z / c := hz.resolve_left (not_le.mpr hz1)
    have hae : (fun x : ℝ ↦ ∫⁻ t, ENNReal.ofReal (t ^ z) ∂expRateKernel x) =ᵐ[stacyMeasure α β c]
        fun x : ℝ ↦ ENNReal.ofReal (Real.Gamma (z + 1)) * ENNReal.ofReal (x ^ (-z)) := by
      filter_upwards [ae_pos_stacyMeasure α β c] with x hx
      have hint_t : Integrable (fun t : ℝ ↦ t ^ z) (expRateKernel x) :=
        (integrable_rpow_expRateKernel_iff hx z).mpr hz1
      have hnn_t : 0 ≤ᵐ[expRateKernel x] fun t : ℝ ↦ t ^ z := by
        rw [expRateKernel_of_pos hx]
        filter_upwards [TauCeti.Probability.ae_pos_expMeasure x] with t ht
        exact Real.rpow_nonneg ht.le z
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t hnn_t, integral_rpow_expRateKernel hx hz1,
        ENNReal.ofReal_mul (Real.Gamma_pos_of_pos (by linarith)).le]
    rw [lintegral_congr_ae hae, lintegral_const_mul _ (by fun_prop),
      lintegral_rpow_stacyMeasure_eq_top hα hβ hc (by linarith [show (-z) / c = -(z / c) by ring]),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.Gamma_pos_of_pos (by linarith))).ne']

/-- Sharp real-power moment integrability for `expStacyMeasure α β c`: `t ↦ t ^ z` is integrable
if and only if `-1 < z ∧ z / c < α`. -/
@[simp]
theorem integrable_rpow_expStacyMeasure_iff {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (z : ℝ) :
    Integrable (fun t : ℝ ↦ t ^ z) (expStacyMeasure α β c) ↔ -1 < z ∧ z / c < α := by
  refine ⟨fun hint ↦ ?_, fun ⟨hz1, hzc⟩ ↦ ?_⟩
  · by_contra hnot
    have hdisj : z ≤ -1 ∨ α ≤ z / c := by
      by_cases h1 : -1 < z
      · exact Or.inr (not_lt.mp fun h2 ↦ hnot ⟨h1, h2⟩)
      · exact Or.inl (not_lt.mp h1)
    have htop := lintegral_rpow_expStacyMeasure_eq_top hα hβ hc hdisj
    have hlt : ∫⁻ t, ENNReal.ofReal (t ^ z) ∂expStacyMeasure α β c < ⊤ := by
      refine (lintegral_congr_ae ?_).trans_lt hint.2
      filter_upwards [ae_pos_expStacyMeasure α β c] with t ht
      exact (Real.eNorm_eq_ofReal (Real.rpow_pos_of_pos ht z).le).symm
    exact hlt.ne htop
  · have hfin : HasFiniteIntegral (fun t : ℝ ↦ t ^ z) (expStacyMeasure α β c) := by
      rw [hasFiniteIntegral_iff_eNorm]
      have hcongr : (∫⁻ t, ‖t ^ z‖ₑ ∂expStacyMeasure α β c) =
          ∫⁻ t, ENNReal.ofReal (t ^ z) ∂expStacyMeasure α β c := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_pos_expStacyMeasure α β c] with t ht
        exact Real.eNorm_eq_ofReal (Real.rpow_pos_of_pos ht z).le
      rw [hcongr, ← snd_compProd_expRateKernel_stacyMeasure hα hβ hc, Measure.snd,
        lintegral_map (by fun_prop) measurable_snd,
        Measure.lintegral_compProd (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 ^ z)) (by fun_prop)]
      have hae : (fun x : ℝ ↦ ∫⁻ t, ENNReal.ofReal (t ^ z) ∂expRateKernel x) =ᵐ[stacyMeasure α β c]
          fun x : ℝ ↦ ENNReal.ofReal (Real.Gamma (z + 1)) * ENNReal.ofReal (x ^ (-z)) := by
        filter_upwards [ae_pos_stacyMeasure α β c] with x hx
        have hint_t : Integrable (fun t : ℝ ↦ t ^ z) (expRateKernel x) :=
          (integrable_rpow_expRateKernel_iff hx z).mpr hz1
        have hnn_t : 0 ≤ᵐ[expRateKernel x] fun t : ℝ ↦ t ^ z := by
          rw [expRateKernel_of_pos hx]
          filter_upwards [TauCeti.Probability.ae_pos_expMeasure x] with t ht
          exact Real.rpow_nonneg ht.le z
        rw [← ofReal_integral_eq_lintegral_ofReal hint_t hnn_t,
          integral_rpow_expRateKernel hx hz1,
          ENNReal.ofReal_mul (Real.Gamma_pos_of_pos (by linarith)).le]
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

/-- Measure-level raw moment formula for `expStacyMeasure α β c` on `-1 < z ∧ z / c < α`. -/
theorem integral_rpow_expStacyMeasure {α β c z : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hz : -1 < z) (hzc : z / c < α) :
    ∫ t, t ^ z ∂expStacyMeasure α β c =
      Real.Gamma (z + 1) * β ^ z / Real.Gamma α * Real.Gamma (α - z / c) := by
  have hst : IsProbabilityMeasure (stacyMeasure α β c) := isProbabilityMeasure_stacyMeasure hα hβ hc
  have hint_snd : Integrable (fun t : ℝ ↦ t ^ z) (stacyMeasure α β c ⊗ₘ expRateKernel).snd := by
    rw [snd_compProd_expRateKernel_stacyMeasure hα hβ hc]
    exact (integrable_rpow_expStacyMeasure_iff hα hβ hc z).mpr ⟨hz, hzc⟩
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ z) (stacyMeasure α β c ⊗ₘ expRateKernel) := by
    rw [Measure.snd] at hint_snd
    exact (integrable_map_measure (by fun_prop) measurable_snd.aemeasurable).mp hint_snd
  rw [← snd_compProd_expRateKernel_stacyMeasure hα hβ hc, Measure.snd,
    integral_map measurable_snd.aemeasurable (by fun_prop), Measure.integral_compProd hint_prod]
  have hae : (fun x : ℝ ↦ ∫ t, t ^ z ∂expRateKernel x) =ᵐ[stacyMeasure α β c]
      fun x : ℝ ↦ Real.Gamma (z + 1) * x ^ (-z) := by
    filter_upwards [ae_pos_stacyMeasure α β c] with x hx
    exact integral_rpow_expRateKernel hx hz
  rw [integral_congr_ae hae, integral_const_mul,
    integral_rpow_stacyMeasure hα hβ hc (by linarith [show (-z) / c = -(z / c) by ring]),
    Real.rpow_neg hβ.le, show α + -z / c = α - z / c by ring]
  field_simp [(Real.rpow_pos_of_pos hβ z).ne', (Real.Gamma_pos_of_pos hα).ne']

/-- Sharp real-power moment integrability for conditionally exponential Stacy mixtures:
`Integrable (fun ω ↦ τ ω ^ z) P ↔ -1 < z ∧ z / c < α`. -/
theorem integrable_rpow_of_hasCondDistrib_expRateKernel_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ τ : Ω → ℝ} {α β c z : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hξ : HasLaw ξ (stacyMeasure α β c) P) (hτ : HasCondDistrib τ ξ expRateKernel P) :
    Integrable (fun ω ↦ τ ω ^ z) P ↔ -1 < z ∧ z / c < α := by
  have hlaw := hasLaw_expStacyMeasure_of_hasCondDistrib hα hβ hc hξ hτ
  rw [← integrable_rpow_expStacyMeasure_iff hα hβ hc z, ← hlaw.map_eq,
    integrable_map_measure (by fun_prop) hlaw.aemeasurable]
  rfl

/-- Real-power moment formula for conditionally exponential Stacy mixtures on `-1 < z` and
`z / c < α`. -/
theorem integral_rpow_of_hasCondDistrib_expRateKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ τ : Ω → ℝ} {α β c z : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hξ : HasLaw ξ (stacyMeasure α β c) P) (hτ : HasCondDistrib τ ξ expRateKernel P)
    (hz : -1 < z) (hzc : z / c < α) :
    ∫ ω, τ ω ^ z ∂P = Real.Gamma (z + 1) * β ^ z / Real.Gamma α * Real.Gamma (α - z / c) := by
  have hlaw := hasLaw_expStacyMeasure_of_hasCondDistrib hα hβ hc hξ hτ
  exact (hlaw.integral_comp (f := fun t : ℝ ↦ t ^ z) (by fun_prop)).trans
    (integral_rpow_expStacyMeasure hα hβ hc hz hzc)

/-- Moment divergence for conditionally exponential Stacy mixtures when `z ≤ -1 ∨ α ≤ z / c`. -/
theorem lintegral_rpow_eq_top_of_hasCondDistrib_expRateKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ τ : Ω → ℝ} {α β c z : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hξ : HasLaw ξ (stacyMeasure α β c) P) (hτ : HasCondDistrib τ ξ expRateKernel P)
    (hz : z ≤ -1 ∨ α ≤ z / c) :
    ∫⁻ ω, ENNReal.ofReal (τ ω ^ z) ∂P = ⊤ := by
  have hlaw := hasLaw_expStacyMeasure_of_hasCondDistrib hα hβ hc hξ hτ
  rw [hlaw.lintegral_comp (f := fun t : ℝ ↦ ENNReal.ofReal (t ^ z)) (by fun_prop),
    lintegral_rpow_expStacyMeasure_eq_top hα hβ hc hz]

/-- Boundary divergence witness at `z = -1` (`(α, β, c) = (1, 1, 1)`). -/
theorem lintegral_rpow_expStacyMeasure_neg_one_boundary :
    ∫⁻ t, ENNReal.ofReal (t ^ (-1 : ℝ)) ∂expStacyMeasure 1 1 1 = ⊤ :=
  lintegral_rpow_expStacyMeasure_eq_top zero_lt_one zero_lt_one one_ne_zero (Or.inl le_rfl)

/-- Boundary divergence witness at `z / c = α` (`(α, β, c, z) = (1, 1, 1, 1)`). -/
theorem lintegral_rpow_expStacyMeasure_pos_one_boundary :
    ∫⁻ t, ENNReal.ofReal (t ^ (1 : ℝ)) ∂expStacyMeasure 1 1 1 = ⊤ :=
  lintegral_rpow_expStacyMeasure_eq_top zero_lt_one zero_lt_one one_ne_zero (Or.inr (by norm_num))

/-- Boundary divergence witness at `max(2 / c, 1 / c) = α` (`(α, β, c) = (2, 1, 1)`). -/
theorem lintegral_sq_expStacyMeasure_two_boundary :
    ∫⁻ t, ENNReal.ofReal (t ^ (2 : ℝ)) ∂expStacyMeasure 2 1 1 = ⊤ :=
  lintegral_rpow_expStacyMeasure_eq_top two_pos zero_lt_one one_ne_zero (Or.inr (by norm_num))

/-- Measure-level variance of `expStacyMeasure α β c` on `max (2 / c) (1 / c) < α`. -/
theorem variance_id_expStacyMeasure {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hmax : max (2 / c) (1 / c) < α) :
    variance id (expStacyMeasure α β c) =
      β ^ 2 / Real.Gamma α *
        (2 * Real.Gamma (α - 2 / c) - 1 / Real.Gamma α * (Real.Gamma (α - 1 / c)) ^ 2) := by
  have hprob : IsProbabilityMeasure (expStacyMeasure α β c) :=
    isProbabilityMeasure_expStacyMeasure hα hβ hc
  have h2c : 2 / c < α := (le_max_left _ _).trans_lt hmax
  have h1c : 1 / c < α := (le_max_right _ _).trans_lt hmax
  have hsq_int : Integrable (fun t : ℝ ↦ t ^ 2) (expStacyMeasure α β c) :=
    ((integrable_rpow_expStacyMeasure_iff hα hβ hc 2).mpr ⟨by norm_num, h2c⟩).congr
      (ae_of_all _ fun t ↦ Real.rpow_two t)
  have hLp : MemLp id 2 (expStacyMeasure α β c) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hsq_int
  have hm1 : ∫ t, t ∂expStacyMeasure α β c = β / Real.Gamma α * Real.Gamma (α - 1 / c) := by
    have hr := integral_rpow_expStacyMeasure hα hβ hc (by norm_num : (-1 : ℝ) < 1) h1c
    have hcongr : ∫ t, t ∂expStacyMeasure α β c = ∫ t, t ^ (1 : ℝ) ∂expStacyMeasure α β c := by
      refine integral_congr_ae ?_
      filter_upwards [ae_pos_expStacyMeasure α β c] with t _
      rw [Real.rpow_one]
    rw [hcongr, hr, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, one_mul, Real.rpow_one]
  have hm2 : ∫ t, t ^ 2 ∂expStacyMeasure α β c =
      2 * β ^ 2 / Real.Gamma α * Real.Gamma (α - 2 / c) := by
    have hr := integral_rpow_expStacyMeasure hα hβ hc (by norm_num : (-1 : ℝ) < 2) h2c
    have hΓ3 : Real.Gamma (2 + 1) = 2 := by
      rw [show (2 : ℝ) + 1 = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    rw [integral_congr_ae (ae_of_all _ fun t ↦ (Real.rpow_two t).symm), hr, hΓ3, Real.rpow_two]
  rw [variance_eq_sub hLp]
  simp only [Pi.pow_apply, id_eq, hm2, hm1]
  ring

/-- Repaired variance formula for conditionally exponential Stacy mixtures on
`max (2 / c) (1 / c) < α`. -/
theorem variance_of_hasCondDistrib_expRateKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ τ : Ω → ℝ} {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hξ : HasLaw ξ (stacyMeasure α β c) P) (hτ : HasCondDistrib τ ξ expRateKernel P)
    (hmax : max (2 / c) (1 / c) < α) :
    variance τ P =
      β ^ 2 / Real.Gamma α *
        (2 * Real.Gamma (α - 2 / c) - 1 / Real.Gamma α * (Real.Gamma (α - 1 / c)) ^ 2) := by
  have hlaw := hasLaw_expStacyMeasure_of_hasCondDistrib hα hβ hc hξ hτ
  rw [hlaw.variance_eq, variance_id_expStacyMeasure hα hβ hc hmax]

/-- Joint `(τ, ξ)` distribution: `(τ, ξ) ∼ Exp-Stacy-I(α, β; c)`. -/
theorem hasLaw_bivariateExpStacyIMeasure_of_hasCondDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ τ : Ω → ℝ} {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hξ : HasLaw ξ (stacyMeasure α β c) P) (hτ : HasCondDistrib τ ξ expRateKernel P) :
    HasLaw (fun ω ↦ (τ ω, ξ ω)) (bivariateExpStacyIMeasure α β c) P := by
  have hpair : HasLaw (fun ω ↦ (ξ ω, τ ω)) (stacyMeasure α β c ⊗ₘ expRateKernel) P :=
    hξ.prodMk_of_hasCondDistrib hτ
  rw [← map_swap_compProd_expRateKernel_stacyMeasure hα hβ hc]
  exact
    (hasLaw_map (P := stacyMeasure α β c ⊗ₘ expRateKernel) measurable_swap.aemeasurable).fun_comp
      hpair

/-- Joint distributional equivalence `(τ, ξ) =ᵈ (η / ξ, ξ)` when `η ∼ Exp(1)` is independent of
`ξ`. -/
theorem identDistrib_pair_div_of_hasCondDistrib_expRateKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ τ η : Ω → ℝ} {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hξ : HasLaw ξ (stacyMeasure α β c) P) (hτ : HasCondDistrib τ ξ expRateKernel P)
    (hη : HasLaw η (expMeasure 1) P) (hind : IndepFun ξ η P) :
    IdentDistrib (fun ω ↦ (τ ω, ξ ω)) (fun ω ↦ (η ω / ξ ω, ξ ω)) P P :=
  (hasLaw_bivariateExpStacyIMeasure_of_hasCondDistrib hα hβ hc hξ hτ).identDistrib
    (hasLaw_bivariateExpStacyIMeasure_of_hasCondDistrib hα hβ hc hξ
      (hasCondDistrib_div_expRateKernel hη hind (ae_pos_of_hasLaw_stacyMeasure hξ)
        hξ.aemeasurable))

/-! ### 4. Bayesian posterior kernel, regressions, and `c = 1` posterior notes -/

/-- Posterior probability density function `P_ξ(x | τ = t)` of `ξ` given `τ = t`:
`x ^ (c * α) * exp (-t * x - (β * x) ^ c) * β ^ (c * α + 1) / Z_{-c}^{-c * α - 1}(t / β)` for
`0 < α`, `0 < β`, `c ≠ 0`, `0 < t`, and `0 < x`, and `0` otherwise. -/
@[pp_nodot]
def expStacyPosteriorPDFReal (α β c t x : ℝ) : ℝ :=
  if 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < t ∧ 0 < x then
    x ^ (c * α) * Real.exp (-t * x - (β * x) ^ c) * β ^ (c * α + 1) /
      Real.kratzel (-c) (-c * α - 1) (t / β)
  else 0

/-- Unfolds `Papers.arxiv_2303_10226.expStacyPosteriorPDFReal`. -/
theorem expStacyPosteriorPDFReal_def (α β c t x : ℝ) :
    expStacyPosteriorPDFReal α β c t x =
      if 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < t ∧ 0 < x then
        x ^ (c * α) * Real.exp (-t * x - (β * x) ^ c) * β ^ (c * α + 1) /
          Real.kratzel (-c) (-c * α - 1) (t / β)
      else 0 := by rfl

@[simp, grind =]
theorem expStacyPosteriorPDFReal_of_pos {α β c t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (ht : 0 < t) (hx : 0 < x) :
    expStacyPosteriorPDFReal α β c t x =
      x ^ (c * α) * Real.exp (-t * x - (β * x) ^ c) * β ^ (c * α + 1) /
        Real.kratzel (-c) (-c * α - 1) (t / β) := by
  simp [expStacyPosteriorPDFReal_def, hα, hβ, hc, ht, hx]

@[simp, grind =]
theorem expStacyPosteriorPDFReal_of_nonpos {α β c t x : ℝ} (hx : x ≤ 0) :
    expStacyPosteriorPDFReal α β c t x = 0 := by
  simp [expStacyPosteriorPDFReal_def, not_lt.mpr hx]

/-- `expStacyPosteriorPDFReal` is nonnegative everywhere. -/
theorem expStacyPosteriorPDFReal_nonneg (α β c t x : ℝ) :
    0 ≤ expStacyPosteriorPDFReal α β c t x := by
  rw [expStacyPosteriorPDFReal_def]
  split_ifs with h
  · obtain ⟨_, hβ, _, _, hx⟩ := h
    exact div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hx _).le (Real.exp_pos _).le)
      (Real.rpow_pos_of_pos hβ _).le) (Real.kratzel_nonneg _ _ _)
  · exact le_rfl

@[fun_prop]
theorem measurable_uncurry_expStacyPosteriorPDFReal (α β c : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ expStacyPosteriorPDFReal α β c p.1 p.2) := by
  unfold expStacyPosteriorPDFReal
  have hs : MeasurableSet {p : ℝ × ℝ | 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < p.1 ∧ 0 < p.2} :=
    (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const measurable_snd))))
  exact Measurable.ite hs (by fun_prop) measurable_const

@[fun_prop]
theorem measurable_expStacyPosteriorPDFReal (α β c t : ℝ) :
    Measurable (expStacyPosteriorPDFReal α β c t) :=
  (measurable_uncurry_expStacyPosteriorPDFReal α β c).comp (measurable_const.prodMk measurable_id)

/-- Extended nonnegative posterior density `P_ξ(x | τ = t)`. -/
@[pp_nodot]
def expStacyPosteriorPDF (α β c t x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (expStacyPosteriorPDFReal α β c t x)

/-- Unfolds `Papers.arxiv_2303_10226.expStacyPosteriorPDF`. -/
theorem expStacyPosteriorPDF_def (α β c t x : ℝ) :
    expStacyPosteriorPDF α β c t x = ENNReal.ofReal (expStacyPosteriorPDFReal α β c t x) := by rfl

@[fun_prop]
theorem measurable_expStacyPosteriorPDF (α β c t : ℝ) :
    Measurable (expStacyPosteriorPDF α β c t) :=
  (measurable_expStacyPosteriorPDFReal α β c t).ennreal_ofReal

/-- Posterior Markov kernel `expStacyPosteriorKernel α β c` on `ℝ`, sending `t > 0` (at valid
parameters) to `volume.withDensity (expStacyPosteriorPDF α β c t)` and invalid / nonpositive inputs
to `Measure.dirac 0`. -/
@[pp_nodot]
def expStacyPosteriorKernel (α β c : ℝ) : Kernel ℝ ℝ where
  toFun t :=
    if 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < t then
      volume.withDensity (expStacyPosteriorPDF α β c t)
    else Measure.dirac 0
  measurable' := by
    have hm_wd : Measurable (fun t : ℝ ↦ volume.withDensity (expStacyPosteriorPDF α β c t)) := by
      refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
      simp_rw [withDensity_apply _ hs, ← lintegral_indicator hs]
      have h_ind : Measurable (fun p : ℝ × ℝ ↦
          s.indicator (expStacyPosteriorPDF α β c p.1) p.2) := by
        have heq : (fun p : ℝ × ℝ ↦ s.indicator (expStacyPosteriorPDF α β c p.1) p.2) =
            (Set.univ ×ˢ s).indicator fun p : ℝ × ℝ ↦ expStacyPosteriorPDF α β c p.1 p.2 := by
          ext ⟨t, x⟩; by_cases hx : x ∈ s <;> simp [hx]
        rw [heq]
        exact ((measurable_uncurry_expStacyPosteriorPDFReal α β c).ennreal_ofReal).indicator
          (MeasurableSet.univ.prod hs)
      exact h_ind.lintegral_prod_right'
    have hs : MeasurableSet {t : ℝ | 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < t} :=
      (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        ((MeasurableSet.const _).inter measurableSet_Ioi))
    exact Measurable.ite hs hm_wd measurable_const

/-- Unfolds `expStacyPosteriorKernel`. -/
theorem expStacyPosteriorKernel_def (α β c t : ℝ) :
    expStacyPosteriorKernel α β c t =
      if 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < t then
        volume.withDensity (expStacyPosteriorPDF α β c t)
      else Measure.dirac 0 := by rfl

@[simp, grind =]
theorem expStacyPosteriorKernel_of_pos {α β c t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (ht : 0 < t) :
    expStacyPosteriorKernel α β c t = volume.withDensity (expStacyPosteriorPDF α β c t) := by
  simp [expStacyPosteriorKernel_def, hα, hβ, hc, ht]

/-- `expStacyPosteriorKernel α β c` is a Markov kernel for all `α, β, c : ℝ`. -/
instance instIsMarkovKernelExpStacyPosteriorKernel (α β c : ℝ) :
    IsMarkovKernel (expStacyPosteriorKernel α β c) := by
  refine ⟨fun t ↦ ?_⟩
  rw [expStacyPosteriorKernel_def]
  split_ifs with h
  · obtain ⟨hα, hβ, hc, ht⟩ := h
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hk_pos : 0 < Real.kratzel (-c) (-c * α - 1) (t / β) :=
      Real.kratzel_pos_of_pos (div_pos ht hβ)
        (by simpa using kratzel_shift_cond_of_ne_zero hα hc 1)
    have hsupp : expStacyPosteriorPDF α β c t =
        (Ioi (0 : ℝ)).indicator fun y ↦ ENNReal.ofReal
          (β ^ (c * α + 1) / Real.kratzel (-c) (-c * α - 1) (t / β) *
            (y ^ (c * α + (1 : ℕ) - 1) * Real.exp (-((β * y) ^ c) - t * y))) := by
      ext x
      by_cases hx : 0 < x
      · simp only [mem_Ioi, hx, indicator_of_mem, expStacyPosteriorPDF_def,
          expStacyPosteriorPDFReal_of_pos hα hβ hc ht hx, Nat.cast_one, add_sub_cancel_right]
        congr 1
        have hexp : Real.exp (-t * x - (β * x) ^ c) = Real.exp (-((β * x) ^ c) - t * x) := by
          congr 1; ring
        rw [hexp]; ring
      · simp only [mem_Ioi, hx, not_false_eq_true, indicator_of_notMem, expStacyPosteriorPDF_def,
          expStacyPosteriorPDFReal_of_nonpos (not_lt.mp hx), ENNReal.ofReal_zero]
    rw [hsupp, lintegral_indicator measurableSet_Ioi]
    have hint_y : IntegrableOn (fun y : ℝ ↦
        β ^ (c * α + 1) / Real.kratzel (-c) (-c * α - 1) (t / β) *
          (y ^ (c * α + (1 : ℕ) - 1) * Real.exp (-((β * y) ^ c) - t * y))) (Ioi 0) := by
      have hp : c < 0 ∨ 0 < c * α + (1 : ℕ) := by
        rcases lt_or_gt_of_ne hc with hlt | hgt
        · exact Or.inl hlt
        · have hca : 0 < c * α := mul_pos hgt hα
          exact Or.inr (by norm_num; linarith)
      exact (Real.integrableOn_rpow_mul_exp_neg_rpow_sub_mul hβ hc ht hp).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_y
      (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun y (hy : 0 < y) ↦ by
        have hb : 0 < β ^ (c * α + 1) := Real.rpow_pos_of_pos hβ _
        have hy' : 0 < y ^ (c * α + (1 : ℕ) - 1) := Real.rpow_pos_of_pos hy _
        positivity),
      integral_const_mul, Real.integral_Ioi_stacy_laplace_nat hα hβ hc 1 ht, Nat.cast_one]
    have hbp : β ^ (c * α + 1) * β ^ (-(c * α + 1)) = 1 := by
      rw [← Real.rpow_add hβ, add_neg_cancel, Real.rpow_zero]
    have hval : β ^ (c * α + 1) / Real.kratzel (-c) (-c * α - 1) (t / β) *
        (β ^ (-(c * α + 1)) * Real.kratzel (-c) (-c * α - 1) (t / β)) = 1 := by
      rw [div_mul_eq_mul_div, ← mul_assoc, hbp, one_mul, div_self hk_pos.ne']
    rw [hval, ENNReal.ofReal_one]
  · infer_instance

/-- Bayes' reversal identity: `expStacyMeasure α β c ⊗ₘ expStacyPosteriorKernel α β c` equals
`bivariateExpStacyIMeasure α β c`. -/
theorem compProd_expStacyPosteriorKernel {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) :
    expStacyMeasure α β c ⊗ₘ expStacyPosteriorKernel α β c = bivariateExpStacyIMeasure α β c := by
  have hprob : IsProbabilityMeasure (expStacyMeasure α β c) :=
    isProbabilityMeasure_expStacyMeasure hα hβ hc
  ext S hS
  rw [expStacyMeasure_def, Measure.compProd_apply hS,
    lintegral_withDensity_eq_lintegral_mul₀ (measurable_expStacyPDF α β c).aemeasurable
      (Kernel.measurable_kernel_prodMk_left hS).aemeasurable,
    bivariateExpStacyIMeasure_def, withDensity_apply _ hS, ← lintegral_indicator hS,
    Measure.volume_eq_prod,
    lintegral_prod _ ((measurable_bivariateExpStacyIPDF α β c).indicator hS).aemeasurable]
  refine lintegral_congr fun t ↦ ?_
  simp only [Pi.mul_apply]
  by_cases ht : 0 < t
  · have hm_ind : Measurable ((Prod.mk t ⁻¹' S).indicator (expStacyPosteriorPDF α β c t)) :=
      (measurable_expStacyPosteriorPDF α β c t).indicator (measurable_prodMk_left hS)
    rw [expStacyPosteriorKernel_of_pos hα hβ hc ht,
      withDensity_apply _ (measurable_prodMk_left hS),
      ← lintegral_indicator (measurable_prodMk_left hS),
      ← lintegral_const_mul _ hm_ind]
    refine lintegral_congr fun x ↦ ?_
    by_cases htS : (t, x) ∈ S
    · simp only [indicator_of_mem (show x ∈ Prod.mk t ⁻¹' S from htS), indicator_of_mem htS,
        expStacyPDF_def, expStacyPosteriorPDF_def, bivariateExpStacyIPDF_def,
        ← ENNReal.ofReal_mul (expStacyPDFReal_nonneg α β c t)]
      congr 1
      by_cases hx : 0 < x
      · have hk_pos : 0 < Real.kratzel (-c) (-c * α - 1) (t / β) :=
          Real.kratzel_pos_of_pos (div_pos ht hβ)
            (by simpa using kratzel_shift_cond_of_ne_zero hα hc 1)
        rw [expStacyPDFReal_of_pos hα hβ hc ht, expStacyPosteriorPDFReal_of_pos hα hβ hc ht hx,
          bivariateExpStacyIPDFReal_of_pos hα hβ hc ht hx]
        have hb : β ^ (c * α + 1) = β ^ (c * α) * β := by rw [Real.rpow_add hβ, Real.rpow_one]
        have hexp : Real.exp (-t * x - (β * x) ^ c) = Real.exp (-((β * x) ^ c) - t * x) := by
          congr 1; ring
        rw [hb, hexp]
        rw [neg_mul] at hk_pos
        field_simp [hβ.ne', (Real.Gamma_pos_of_pos hα).ne', hk_pos.ne']
      · rw [expStacyPosteriorPDFReal_of_nonpos (not_lt.mp hx), mul_zero,
          bivariateExpStacyIPDFReal_def, ite_eq_right fun h ↦ hx h.2.2.2.2]
    · simp [indicator_of_notMem (show x ∉ Prod.mk t ⁻¹' S from htS), indicator_of_notMem htS]
  · simp only [expStacyPDF_def, expStacyPDFReal_of_nonpos (not_lt.mp ht), ENNReal.ofReal_zero,
      zero_mul]
    symm
    refine (lintegral_eq_zero_iff
      (((measurable_bivariateExpStacyIPDF α β c).indicator hS).comp measurable_prodMk_left)).mpr
      (ae_of_all _ fun x ↦ ?_)
    by_cases htS : (t, x) ∈ S
    · simp [indicator_of_mem htS, bivariateExpStacyIPDF_def, bivariateExpStacyIPDFReal_def, ht]
    · simp [indicator_of_notMem htS]

/-- Conditional distribution of `ξ` given `τ` is `expStacyPosteriorKernel α β c`. -/
theorem hasCondDistrib_expStacyPosteriorKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ τ : Ω → ℝ} {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hξ : HasLaw ξ (stacyMeasure α β c) P) (hτ : HasCondDistrib τ ξ expRateKernel P) :
    HasCondDistrib ξ τ (expStacyPosteriorKernel α β c) P := by
  have hτ_law := hasLaw_expStacyMeasure_of_hasCondDistrib hα hβ hc hξ hτ
  have hbiv := hasLaw_bivariateExpStacyIMeasure_of_hasCondDistrib hα hβ hc hξ hτ
  rw [HasCondDistrib, hτ_law.map_eq, compProd_expStacyPosteriorKernel hα hβ hc]
  exact hbiv

/-- Almost-everywhere agreement of `condDistrib ξ τ P` with `expStacyPosteriorKernel α β c`. -/
theorem condDistrib_ae_eq_expStacyPosteriorKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {ξ τ : Ω → ℝ} {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hξ_meas : Measurable ξ) (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hτ : HasCondDistrib τ ξ expRateKernel P) :
    condDistrib ξ τ P =ᵐ[P.map τ] expStacyPosteriorKernel α β c := by
  have hpost := hasCondDistrib_expStacyPosteriorKernel hα hβ hc hξ hτ
  exact condDistrib_ae_eq_of_measure_eq_compProd hpost.aemeasurable_fst hξ_meas.aemeasurable
    hpost.map_eq

/-- Prior mean-square regression `P[τ | σ(ξ)] =ᵐ[P] 1 / ξ` when `1 / c < α`. -/
theorem condExp_tau_given_xi_expStacy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ τ : Ω → ℝ} {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hξ_meas : Measurable ξ) (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hτ : HasCondDistrib τ ξ expRateKernel P) (h1c : 1 / c < α) :
    P[τ | MeasurableSpace.comap ξ inferInstance] =ᵐ[P] fun ω ↦ 1 / ξ ω := by
  have hst : IsProbabilityMeasure (stacyMeasure α β c) := isProbabilityMeasure_stacyMeasure hα hβ hc
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hτ_rpow := (integrable_rpow_of_hasCondDistrib_expRateKernel_iff (z := 1) hα hβ hc hξ hτ).mpr
    ⟨by norm_num, h1c⟩
  have hτ_int : Integrable τ P :=
    hτ_rpow.congr ((ae_pos_of_hasLaw_expStacyMeasure
      (hasLaw_expStacyMeasure_of_hasCondDistrib hα hβ hc hξ hτ)).mono fun ω _ ↦ Real.rpow_one (τ ω))
  exact condExp_expRateKernel hξ_meas hτ (ae_pos_of_hasLaw_stacyMeasure hξ) hτ_int

/-- Posterior kernel mean-square regression: for `0 < α`, `0 < β`, `c ≠ 0`, and `0 < t`,
`∫ x, x ∂expStacyPosteriorKernel α β c t =
  Z_{-c}^{-c * α - 2}(t / β) / (β * Z_{-c}^{-c * α - 1}(t / β))`. -/
theorem integral_id_expStacyPosteriorKernel {α β c t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (ht : 0 < t) :
    ∫ x, x ∂expStacyPosteriorKernel α β c t =
      Real.kratzel (-c) (-c * α - 2) (t / β) /
        (β * Real.kratzel (-c) (-c * α - 1) (t / β)) := by
  rw [expStacyPosteriorKernel_of_pos hα hβ hc ht, funext (expStacyPosteriorPDF_def α β c t)]
  have hwd := TauCeti.Probability.integral_withDensity_ofReal (μ := volume)
    (measurable_expStacyPosteriorPDFReal α β c t).aemeasurable
    (ae_of_all _ (expStacyPosteriorPDFReal_nonneg α β c t)) id
  have hcompl : ∀ x ∉ Ioi (0 : ℝ), expStacyPosteriorPDFReal α β c t x • x = 0 := by
    intro x hx
    rw [expStacyPosteriorPDFReal_of_nonpos (not_lt.mp hx), zero_smul]
  have hIoi : ∫ x in Ioi (0 : ℝ), expStacyPosteriorPDFReal α β c t x • x =
      β ^ (c * α + 1) / Real.kratzel (-c) (-c * α - 1) (t / β) *
        ∫ x in Ioi (0 : ℝ), x ^ (c * α + (2 : ℕ) - 1) * Real.exp (-((β * x) ^ c) - t * x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [smul_eq_mul, expStacyPosteriorPDFReal_of_pos hα hβ hc ht hx, Nat.cast_ofNat]
    have hxpow : x ^ (c * α) * x = x ^ (c * α + 2 - 1) := by
      calc x ^ (c * α) * x = x ^ (c * α) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = x ^ (c * α + 2 - 1) := by rw [← Real.rpow_add hx]; congr 1; ring
    have hexp : Real.exp (-t * x - (β * x) ^ c) = Real.exp (-((β * x) ^ c) - t * x) := by
      congr 1; ring
    rw [hexp]
    calc x ^ (c * α) * Real.exp (-((β * x) ^ c) - t * x) * β ^ (c * α + 1) /
          Real.kratzel (-c) (-c * α - 1) (t / β) * x
        = β ^ (c * α + 1) / Real.kratzel (-c) (-c * α - 1) (t / β) *
            ((x ^ (c * α) * x) * Real.exp (-((β * x) ^ c) - t * x)) := by ring
      _ = β ^ (c * α + 1) / Real.kratzel (-c) (-c * α - 1) (t / β) *
            (x ^ (c * α + 2 - 1) * Real.exp (-((β * x) ^ c) - t * x)) := by rw [hxpow]
  have hk_pos : 0 < Real.kratzel (-c) (-c * α - 1) (t / β) :=
    Real.kratzel_pos_of_pos (div_pos ht hβ)
      (by simpa using kratzel_shift_cond_of_ne_zero hα hc 1)
  have hbp : β ^ (c * α + 1) * β ^ (-(c * α + 2)) = β⁻¹ := by
    rw [← Real.rpow_add hβ, show c * α + 1 + -(c * α + 2) = -1 by ring, Real.rpow_neg_one]
  simp only [id_eq] at hwd ⊢
  rw [hwd, ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, hIoi,
    Real.integral_Ioi_stacy_laplace_nat hα hβ hc 2 ht, Nat.cast_ofNat]
  calc β ^ (c * α + 1) / Real.kratzel (-c) (-c * α - 1) (t / β) *
        (β ^ (-(c * α + 2)) * Real.kratzel (-c) (-c * α - 2) (t / β))
      = (β ^ (c * α + 1) * β ^ (-(c * α + 2))) * Real.kratzel (-c) (-c * α - 2) (t / β) /
          Real.kratzel (-c) (-c * α - 1) (t / β) := by ring
    _ = Real.kratzel (-c) (-c * α - 2) (t / β) /
          (β * Real.kratzel (-c) (-c * α - 1) (t / β)) := by
        rw [hbp]; field_simp [hβ.ne', hk_pos.ne']

/-- Posterior `condExp` regression `P[ξ | σ(τ)]` when `-1 / c < α`. -/
theorem condExp_xi_given_tau_expStacy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ τ : Ω → ℝ} {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hτ_meas : Measurable τ) (hξ_meas : Measurable ξ)
    (hξ : HasLaw ξ (stacyMeasure α β c) P) (hτ : HasCondDistrib τ ξ expRateKernel P)
    (h1c : -1 / c < α) :
    P[ξ | MeasurableSpace.comap τ inferInstance] =ᵐ[P] fun ω ↦
      Real.kratzel (-c) (-c * α - 2) (τ ω / β) /
        (β * Real.kratzel (-c) (-c * α - 1) (τ ω / β)) := by
  have hst : IsProbabilityMeasure (stacyMeasure α β c) := isProbabilityMeasure_stacyMeasure hα hβ hc
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hξ_rpow := (integrable_rpow_of_hasLaw_stacyMeasure_iff (δ := 1) hα hβ hc hξ).mpr
    (by linarith [show (-1 : ℝ) / c = -(1 / c) by ring])
  have hξ_int : Integrable ξ P :=
    hξ_rpow.congr ((ae_pos_of_hasLaw_stacyMeasure hξ).mono fun ω _ ↦ Real.rpow_one (ξ ω))
  have hcd := ae_of_ae_map hτ_meas.aemeasurable
    (condDistrib_ae_eq_expStacyPosteriorKernel hα hβ hc hξ_meas hξ hτ)
  have hτ_pos := ae_pos_of_hasLaw_expStacyMeasure
    (hasLaw_expStacyMeasure_of_hasCondDistrib hα hβ hc hξ hτ)
  filter_upwards [condExp_ae_eq_integral_condDistrib' hτ_meas hξ_int, hcd, hτ_pos] with ω h1 h2 hpos
  rw [h1, h2, integral_id_expStacyPosteriorKernel hα hβ hc hpos]

/-- Conjugate Gamma posterior at `c = 1`: for `0 < α`, `0 < β`, and `0 < t`,
`expStacyPosteriorKernel α β 1 t = gammaMeasure (α + 1) (t + β)`. -/
theorem expStacyPosteriorKernel_one_right {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) :
    expStacyPosteriorKernel α β 1 t = gammaMeasure (α + 1) (t + β) := by
  rw [expStacyPosteriorKernel_of_pos hα hβ one_ne_zero ht,
    TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
  have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]; simp_rw [Classical.not_not]; exact measure_singleton 0
  refine withDensity_congr_ae (h0.mono fun x hx0 ↦ ?_)
  rw [expStacyPosteriorPDF_def]
  congr 1
  by_cases hx : 0 < x
  · have htβ : -1 < t / β := by linarith [div_pos ht hβ]
    rw [expStacyPosteriorPDFReal_of_pos hα hβ one_ne_zero ht hx,
      TauCeti.Probability.gammaPDFReal_of_nonneg hx.le, one_mul, Real.rpow_one,
      show (-1 : ℝ) * α - 1 = -(α + 1) by ring,
      Real.kratzel_neg_one_left htβ (by linarith : -(α + 1) < 0), neg_neg, add_sub_cancel_right]
    have h1t : 1 + t / β = (t + β) / β := by field_simp [hβ.ne']; ring
    have hpow : ((t + β) / β) ^ (-(α + 1)) = β ^ (α + 1) / (t + β) ^ (α + 1) := by
      rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) hβ.le, inv_div]
    have hexp : Real.exp (-t * x - β * x) = Real.exp (-((t + β) * x)) := by congr 1; ring
    rw [h1t, hpow, hexp]
    field_simp [(Real.rpow_pos_of_pos hβ (α + 1)).ne',
      (Real.rpow_pos_of_pos (by positivity : 0 < t + β) (α + 1)).ne',
      (Real.Gamma_pos_of_pos (by positivity : 0 < α + 1)).ne']
  · have hx_neg : x < 0 := lt_of_le_of_ne (not_lt.mp hx) hx0
    rw [expStacyPosteriorPDFReal_of_nonpos hx_neg.le, gammaPDFReal,
      ite_eq_right (not_le.mpr hx_neg)]

/-- Posterior mean at `c = 1`: `∫ x, x ∂expStacyPosteriorKernel α β 1 t = (α + 1) / (t + β)`. -/
theorem integral_id_expStacyPosteriorKernel_one_right {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : 0 < t) :
    ∫ x, x ∂expStacyPosteriorKernel α β 1 t = (α + 1) / (t + β) := by
  rw [expStacyPosteriorKernel_one_right hα hβ ht,
    TauCeti.Probability.integral_id_gammaMeasure (by positivity) (by positivity)]

/-! ### 5. Joint intended-domain non-vacuity witness -/

/-- Non-vacuity witness: for any `0 < α`, `0 < β`, and `c ≠ 0`, the product probability space
`(ℝ × ℝ, (stacyMeasure α β c).prod (expMeasure 1))` with `ξ = Prod.fst`, `η = Prod.snd`, and
`τ p = p.2 / p.1` simultaneously satisfies all hypotheses and conclusions of the Exp-Stacy model. -/
theorem exists_expStacy_model_witness {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) :
    let P : Measure (ℝ × ℝ) := (stacyMeasure α β c).prod (expMeasure 1)
    let ξ : ℝ × ℝ → ℝ := Prod.fst
    let η : ℝ × ℝ → ℝ := Prod.snd
    let τ : ℝ × ℝ → ℝ := fun p ↦ p.2 / p.1
    IsProbabilityMeasure P ∧
      HasLaw ξ (stacyMeasure α β c) P ∧
      HasLaw η (expMeasure 1) P ∧
      IndepFun ξ η P ∧
      HasCondDistrib τ ξ expRateKernel P ∧
      HasLaw τ (expStacyMeasure α β c) P := by
  have hst : IsProbabilityMeasure (stacyMeasure α β c) := isProbabilityMeasure_stacyMeasure hα hβ hc
  have hexp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let P : Measure (ℝ × ℝ) := (stacyMeasure α β c).prod (expMeasure 1)
  have hP : IsProbabilityMeasure P := inferInstance
  have hξ : HasLaw Prod.fst (stacyMeasure α β c) P := measurePreserving_fst.hasLaw
  have hη : HasLaw Prod.snd (expMeasure 1) P := measurePreserving_snd.hasLaw
  have hind : IndepFun Prod.fst Prod.snd P :=
    (indepFun_iff_hasLaw_prodMk_prod hξ hη).mpr (HasLaw.id (μ := P))
  have hcond : HasCondDistrib (fun p : ℝ × ℝ ↦ p.2 / p.1) Prod.fst expRateKernel P :=
    hasCondDistrib_div_expRateKernel hη hind (ae_pos_of_hasLaw_stacyMeasure hξ) hξ.aemeasurable
  exact ⟨hP, hξ, hη, hind, hcond, hasLaw_expStacyMeasure_of_hasCondDistrib hα hβ hc hξ hcond⟩

end Papers.arxiv_2303_10226

end
