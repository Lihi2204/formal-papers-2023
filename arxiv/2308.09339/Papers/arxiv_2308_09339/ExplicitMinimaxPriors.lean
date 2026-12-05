module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzo Maruyama, Takeru Matsuda, "Minimaxity
   under half-Cauchy type priors", arXiv:2308.09339, https://arxiv.org/abs/2308.09339. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09339.Defs
public import Papers.arxiv_2308_09339.PriorProperties
public import Papers.arxiv_2308_09339.Minimaxity
public import Papers.arxiv_2308_09339.MinimaxityCriterion
public import Papers.arxiv_2308_09339.ShrinkageAsymptotics
public import Papers.arxiv_2308_09339.ExamplesAndMCMC

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Explicit Minimax Priors, Propriety Boundaries, and Concrete Examples

Complete Section 4 explicit minimax prior families, boundary propriety/impropriety criteria,
posterior proposal and target integrability, Section 5.3 shrinkage asymptotics and
non-monotonicity, and concrete `p = 10` non-vacuity checks from Maruyama and Matsuda
(`arXiv:2308.09339v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_09339.differentiableAt_const_one`,
  `Papers.arxiv_2308_09339.differentiableAt_logAdjustedH`,
  `Papers.arxiv_2308_09339.differentiableAt_hypergeometricH`: differentiability of the three
  prior modifiers `h(\kappa)` on their respective domains.
- `Papers.arxiv_2308_09339.halfCauchy_not_satisfies_cor_minimax`,
  `Papers.arxiv_2308_09339.halfCauchy_not_satisfies_thm_minimax`,
  `Papers.arxiv_2308_09339.halfCauchyVariantParam_symm_requires_seven`,
  `Papers.arxiv_2308_09339.isMinimaxGaussianMean_halfCauchyVariant`,
  `Papers.arxiv_2308_09339.priorKappa_integrableOn_halfCauchyVariant`: Section 4.1
  exclusion of `a = b = 1/2`, sharpness of `p \ge 7` for symmetric `a = b \in (0, 1)`, and
  minimaxity and propriety of the `a_*` half-Cauchy variant `\eqref{a_star}`.
- `Papers.arxiv_2308_09339.integrableOn_inv_mul_logAdjustedH_of_lt_neg_one`,
  `Papers.arxiv_2308_09339.not_integrableOn_inv_mul_logAdjustedH_of_ge_neg_one`,
  `Papers.arxiv_2308_09339.minimax_logAdjustedH_antitone`,
  `Papers.arxiv_2308_09339.minimax_logAdjustedH_antitone_of_gt`,
  `Papers.arxiv_2308_09339.minimax_logAdjustedH_monotone`,
  `Papers.arxiv_2308_09339.minimax_logAdjustedH_monotone_of_gt_or_lt_neg_one`,
  `Papers.arxiv_2308_09339.priorKappa_integrableOn_logAdjustedBoundary`,
  `Papers.arxiv_2308_09339.isMinimaxGaussianMean_logAdjustedBoundary`: Section 4.2 boundary
  integrability threshold `c_2 < -1`, Corollary 4.1, and
  proper-boundary minimaxity `\eqref{choice.ex1}` for `p \ge 5`.
- `Papers.arxiv_2308_09339.not_integrableOn_inv_mul_hypergeometricH`,
  `Papers.arxiv_2308_09339.minimax_hypergeometricH_antitone`,
  `Papers.arxiv_2308_09339.minimax_hypergeometricH_antitone_of_gt`,
  `Papers.arxiv_2308_09339.minimax_hypergeometricH_antitone_of_ge_neg_two`,
  `Papers.arxiv_2308_09339.minimax_hypergeometricH_monotone`,
  `Papers.arxiv_2308_09339.minimax_hypergeometricH_monotone_of_gt`: Section 4.3 boundary
  non-integrability and Corollary 4.2, including both the
  repaired lower bound `-(p/2 + a + 2) \le H(1)` and recovery of the printed inequality for
  `-2 \le a`.
- `Papers.arxiv_2308_09339.betaProposalUnnorm_integrableOn`,
  `Papers.arxiv_2308_09339.posteriorKappaUnnorm_integrableOn`,
  `Papers.arxiv_2308_09339.shrinkageFactor_halfCauchyVariant_asymptotics`,
  `Papers.arxiv_2308_09339.shrinkageFactor_logAdjustedBoundary_asymptotics`,
  and concrete `p = 10` witness theorems: Section 5.1 integrability, Section 5.3 shrinkage
  asymptotics/non-monotonicity, and concrete `p = 10` instantiations.

## Source correspondence

- `arxiv_half_cauchy.tex` (`arXiv:2308.09339v1`): Section 4 (`\label{sec.example}`,
  `\eqref{a_star}`,
  `\eqref{minimax.proper.boundary.1}`--`\eqref{choice.ex1}`),
  Section 5.1, and Section 5.3.

## Formalization Notes

- For Corollary 4.2 Part 1 (`\ref{2.cor.minimax.example.1}`, line 987), the repaired
  condition `-(p/2 + a + 2) \le d + c_3 c_4 / (1 + c_3)` is used in
  `minimax_hypergeometricH_antitone` and `minimax_hypergeometricH_antitone_of_gt`, while
  `minimax_hypergeometricH_antitone_of_ge_neg_two` recovers the printed inequality when
  `-2 \le a`.
-/

public section

namespace Papers.arxiv_2308_09339

open Filter MeasureTheory Set
open scoped Topology

/-! ### Differentiability of modifier functions `h` -/

/-- The constant modifier `h(\kappa) \equiv 1` is differentiable at `\kappa = 1`. -/
theorem differentiableAt_const_one : DifferentiableAt ℝ (fun _ : ℝ ↦ (1 : ℝ)) 1 :=
  differentiableAt_const 1

/-- For `c_1 > 0` and `\kappa \in (0, 1]`, the log-adjusted modifier
`h(\kappa) = (1 + c_1 \log(1/\kappa))^{c_2}` is differentiable at `\kappa`. -/
theorem differentiableAt_logAdjustedH {c₁ : ℝ} (hc₁ : 0 < c₁) (c₂ : ℝ) {κ : ℝ}
    (hκ : κ ∈ Set.Ioc (0 : ℝ) 1) :
    DifferentiableAt ℝ (logAdjustedH c₁ c₂) κ := by
  have hκ0 : κ ≠ 0 := hκ.1.ne'
  have hbase_pos : 0 < 1 + c₁ * Real.log (1 / κ) :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg hc₁.le (Real.log_nonneg ((one_le_div hκ.1).mpr hκ.2)))
  have hdiv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-(κ ^ 2)⁻¹) κ := by
    simpa [one_div] using hasDerivAt_inv hκ0
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 / x)) (-(κ ^ 2)⁻¹ / (1 / κ)) κ :=
    hdiv.log (div_ne_zero one_ne_zero hκ0)
  have hinner : HasDerivAt (fun x : ℝ ↦ 1 + c₁ * Real.log (1 / x))
      (c₁ * (-(κ ^ 2)⁻¹ / (1 / κ))) κ :=
    (hlog.const_mul c₁).const_add 1
  have hpow : HasDerivAt (logAdjustedH c₁ c₂)
      (c₁ * (-(κ ^ 2)⁻¹ / (1 / κ)) * c₂ *
        (1 + c₁ * Real.log (1 / κ)) ^ (c₂ - 1)) κ := by
    rw [logAdjustedH_def]
    exact hinner.rpow_const (Or.inl hbase_pos.ne')
  exact hpow.differentiableAt

/-- For `c_3 > 0` and `\kappa \ge 0`, the hypergeometric inverted-beta modifier
`h(\kappa) = (1 + c_3 \kappa)^{c_4} \exp(d \kappa)` is differentiable at `\kappa`. -/
theorem differentiableAt_hypergeometricH {c₃ : ℝ} (hc₃ : 0 < c₃) (c₄ d : ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) :
    DifferentiableAt ℝ (hypergeometricH c₃ c₄ d) κ := by
  have hbase_pos : 0 < 1 + c₃ * κ :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc₃.le hκ)
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 + c₃ * x) c₃ κ := by
    simpa using ((hasDerivAt_id κ).const_mul c₃).const_add 1
  have hpow : HasDerivAt (fun x : ℝ ↦ (1 + c₃ * x) ^ c₄)
      (c₃ * c₄ * (1 + c₃ * κ) ^ (c₄ - 1)) κ :=
    hlin.rpow_const (Or.inl hbase_pos.ne')
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (d * x)) (Real.exp (d * κ) * d) κ := by
    simpa using ((hasDerivAt_id κ).const_mul d).exp
  have hprod : HasDerivAt (hypergeometricH c₃ c₄ d)
      (c₃ * c₄ * (1 + c₃ * κ) ^ (c₄ - 1) * Real.exp (d * κ) +
        (1 + c₃ * κ) ^ c₄ * (Real.exp (d * κ) * d)) κ := by
    rw [hypergeometricH_def]
    exact hpow.mul hexp
  exact hprod.differentiableAt

/-! ### Section 4.1: Half-Cauchy exclusion and symmetric `a_*` variant -/

/-- The standard half-Cauchy prior (`a = b = 1/2`, `h \equiv 1`) fails the Corollary 3.1
minimaxity condition `(p + 2a + 2)/(3p/2 + a) \le b` for every dimension `p`. -/
theorem halfCauchy_not_satisfies_cor_minimax (p : ℕ) :
    ¬ (((p : ℝ) + 2 * (1 / 2 : ℝ) + 2) / (3 * (p : ℝ) / 2 + (1 / 2 : ℝ)) ≤ (1 / 2 : ℝ)) := by
  intro hle
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hden : 0 < 3 * (p : ℝ) / 2 + (1 / 2 : ℝ) := by linarith
  have hmul := (div_le_iff₀ hden).mp hle
  linarith

/-- The standard half-Cauchy prior (`a = b = 1/2`, `h \equiv 1`) fails the Theorem 3.1
minimaxity threshold `0 \le 3p/2 + a - (p + 2a + 2)/b` for every dimension `p`. -/
theorem halfCauchy_not_satisfies_thm_minimax (p : ℕ) :
    ¬ (0 ≤ 3 * (p : ℝ) / 2 + (1 / 2 : ℝ) - ((p : ℝ) + 2 * (1 / 2 : ℝ) + 2) / (1 / 2 : ℝ)) := by
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  linarith

/-- Sharpness of `p \ge 7` in Section 4.1: for symmetric exponents `a = b \in (0, 1)` with
`h \equiv 1`, the Corollary 3.1 condition `(p + 2a + 2)/(3p/2 + a) \le a` implies `7 \le p`. -/
theorem halfCauchyVariantParam_symm_requires_seven {p : ℕ} {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hle : ((p : ℝ) + 2 * a + 2) / (3 * (p : ℝ) / 2 + a) ≤ a) :
    7 ≤ p := by
  by_contra hlt
  have hp6 : (p : ℝ) ≤ 6 := by
    exact_mod_cast Nat.lt_succ_iff.mp (Nat.lt_of_not_le hlt)
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hden : 0 < 3 * (p : ℝ) / 2 + a := by linarith [ha.1]
  have hmul : (p : ℝ) + 2 * a + 2 ≤ a * (3 * (p : ℝ) / 2 + a) := (div_le_iff₀ hden).mp hle
  have hdiff : 0 ≤ a ^ 2 - 2 * a - 2 + (p : ℝ) * (3 * a / 2 - 1) := by linarith
  rcases le_or_gt (3 * a / 2 - 1) 0 with hslope | hslope
  · have hterm1 : a ^ 2 - 2 * a - 2 < 0 := by nlinarith [ha.1, ha.2]
    have hterm2 : (p : ℝ) * (3 * a / 2 - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp_nn hslope
    linarith
  · have hterm2 : (p : ℝ) * (3 * a / 2 - 1) ≤ 6 * (3 * a / 2 - 1) :=
      mul_le_mul_of_nonneg_right hp6 hslope.le
    have hfact : a ^ 2 - 2 * a - 2 + 6 * (3 * a / 2 - 1) = (a + 8) * (a - 1) := by ring
    have hneg : (a + 8) * (a - 1) < 0 :=
      mul_neg_of_pos_of_neg (by linarith [ha.1]) (by linarith [ha.2])
    linarith

/-- Minimaxity of the Bayes estimator under the half-Cauchy variant `\eqref{a_star}`
(`a = b = a_*`, `h \equiv 1`) for every `p \ge 7`. -/
theorem isMinimaxGaussianMean_halfCauchyVariant {p : ℕ} (hp : 7 ≤ p) :
    IsMinimaxGaussianMean p
      (bayesEstimator p (halfCauchyVariantParam p) (halfCauchyVariantParam p) (fun _ ↦ 1)) := by
  have hp' : (7 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
  have ha := halfCauchyVariantParam_mem_Ioo hp
  have H := regularPriorAssumptions_const_one ha.2 ha.1 ha.2
  have hfin : MarginalFiniteCond p (halfCauchyVariantParam p) (fun _ ↦ 1) :=
    marginalFiniteCond_of_neg_half_lt (by linarith) (fun _ ↦ 1)
  have hH_anti : AntitoneOn (logDerivRatio (fun _ ↦ 1)) (Set.Icc 0 1) := by
    intro _ _ _ _ _
    simp
  have hH1 : -((p : ℝ) / 2 + halfCauchyVariantParam p + 2) ≤
      logDerivRatio (fun _ ↦ 1) 1 := by
    rw [logDerivRatio_const_one]
    linarith [ha.1]
  exact minimax_of_antitone_logDerivRatio H differentiableAt_const_one hfin
    (by linarith) (by linarith) hH_anti hH1 (halfCauchyVariantParam_fixedPoint hp).le

/-- Propriety of the half-Cauchy variant shrinkage prior `\pi(\kappa)` for every `p \ge 7`. -/
theorem priorKappa_integrableOn_halfCauchyVariant {p : ℕ} (hp : 7 ≤ p) :
    MeasureTheory.IntegrableOn
      (priorKappa (halfCauchyVariantParam p) (halfCauchyVariantParam p) (fun _ ↦ 1))
      (Set.Ioo 0 1) := by
  have ha := halfCauchyVariantParam_mem_Ioo hp
  exact priorKappa_integrableOn (regularPriorAssumptions_const_one ha.2 ha.1 ha.2) (Or.inl ha.1)

/-! ### Section 4.2: Log-adjusted boundary integrability and Corollary 4.1 -/

private theorem hasDerivAt_neg_logAdjusted_succ {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₂ ≠ -1)
    {κ : ℝ} (hκ : κ ≠ 0) (hbase : 1 + c₁ * Real.log (1 / κ) ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ -(1 + c₁ * Real.log (1 / x)) ^ (c₂ + 1) / (c₁ * (c₂ + 1)))
      (κ⁻¹ * logAdjustedH c₁ c₂ κ) κ := by
  have hc₂1 : c₂ + 1 ≠ 0 := by intro h; exact hc₂ (by linarith)
  have hdiv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-(κ ^ 2)⁻¹) κ := by
    simpa [one_div] using hasDerivAt_inv hκ
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 / x)) (-(κ ^ 2)⁻¹ / (1 / κ)) κ :=
    hdiv.log (div_ne_zero one_ne_zero hκ)
  have hinner : HasDerivAt (fun x : ℝ ↦ 1 + c₁ * Real.log (1 / x))
      (c₁ * (-(κ ^ 2)⁻¹ / (1 / κ))) κ :=
    (hlog.const_mul c₁).const_add 1
  have hpow : HasDerivAt (fun x : ℝ ↦ (1 + c₁ * Real.log (1 / x)) ^ (c₂ + 1))
      (c₁ * (-(κ ^ 2)⁻¹ / (1 / κ)) * (c₂ + 1) * (1 + c₁ * Real.log (1 / κ)) ^ c₂) κ := by
    simpa [add_sub_cancel_right] using hinner.rpow_const (p := c₂ + 1) (Or.inl hbase)
  refine (hpow.neg.div_const (c₁ * (c₂ + 1))).congr_deriv ?_
  rw [logAdjustedH_apply]
  field_simp [hκ, hc₁.ne', hc₂1]

/-- Boundary propriety for the log-adjusted modifier at `a = 0`: for every `c_1 > 0` and
`c_2 < -1`, `\kappa^{-1} (1 + c_1 \log(1/\kappa))^{c_2}` is integrable on `(0, 1)`. -/
theorem integrableOn_inv_mul_logAdjustedH_of_lt_neg_one {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₂ < -1) :
    MeasureTheory.IntegrableOn (fun κ ↦ κ⁻¹ * logAdjustedH c₁ c₂ κ) (Set.Ioo 0 1) := by
  let F : ℝ → ℝ := fun x ↦ -(1 + c₁ * Real.log (1 / x)) ^ (c₂ + 1) / (c₁ * (c₂ + 1))
  have hc₂_ne : c₂ ≠ -1 := hc₂.ne
  have hc₂1_ne : c₂ + 1 ≠ 0 := by linarith
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (x⁻¹ * logAdjustedH c₁ c₂ x) x := by
    intro x hx
    have hbase : 0 < 1 + c₁ * Real.log (1 / x) :=
      add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg hc₁.le (Real.log_nonneg ((one_le_div hx.1).mpr hx.2.le)))
    exact hasDerivAt_neg_logAdjusted_succ hc₁ hc₂_ne hx.1.ne' hbase.ne'
  have hnonneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ x⁻¹ * logAdjustedH c₁ c₂ x := fun x hx ↦
    mul_nonneg (inv_nonneg.mpr hx.1.le) (logAdjustedH_pos hc₁ c₂ hx.1 hx.2.le).le
  have htend0 : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hinv : Filter.Tendsto (fun x : ℝ ↦ 1 / x) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    have hden_top : Filter.Tendsto (fun x : ℝ ↦ 1 + c₁ * Real.log (1 / x))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ (1 : ℝ)
        ((Real.tendsto_log_atTop.comp hinv).const_mul_atTop hc₁)
    have hrpow_zero : Filter.Tendsto (fun x : ℝ ↦ (1 + c₁ * Real.log (1 / x)) ^ (c₂ + 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      refine ((tendsto_rpow_neg_atTop (by linarith : 0 < -(c₂ + 1))).comp hden_top).congr
        fun x ↦ ?_
      dsimp only [Function.comp_apply]
      rw [neg_neg]
    simpa [F] using (hrpow_zero.neg.div_const (c₁ * (c₂ + 1)))
  have htend1 : Filter.Tendsto F (nhdsWithin 1 (Set.Iio 1)) (nhds (-1 / (c₁ * (c₂ + 1)))) := by
    have hcont : ContinuousAt F 1 := by
      have h1 : ContinuousAt (fun x : ℝ ↦ 1 / x) 1 :=
        continuousAt_const.div continuousAt_id one_ne_zero
      have hbase : ContinuousAt (fun x : ℝ ↦ 1 + c₁ * Real.log (1 / x)) 1 :=
        continuousAt_const.add (continuousAt_const.mul (h1.log (by norm_num)))
      exact ((hbase.rpow continuousAt_const (Or.inl (by simp))).neg).div_const _
    have hval : F 1 = -1 / (c₁ * (c₂ + 1)) := by simp [F]
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  set F' : ℝ → ℝ := Function.update (Function.update F 0 0) 1 (-1 / (c₁ * (c₂ + 1)))
  have hderiv' : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F' (x⁻¹ * logAdjustedH c₁ c₂ x) x := by
    intro x hx
    refine (hderiv x hx).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    simp [F', Function.update_of_ne hy.2.ne, Function.update_of_ne hy.1.ne']
  have hcont' : ContinuousOn F' (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_update_iff, continuousOn_update_iff, Icc_sdiff_right, Ico_sdiff_left]
    refine ⟨⟨fun z hz ↦ (hderiv z hz).continuousAt.continuousWithinAt, ?_⟩, ?_⟩
    · exact fun _ ↦ htend0.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)
    · rintro -
      refine (htend1.congr' ?_).mono_left (nhdsWithin_mono _ Ico_subset_Iio_self)
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with z hz
      simp [Function.update_of_ne hz.1.ne']
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
  exact intervalIntegral.integrableOn_deriv_of_nonneg hcont' hderiv' hnonneg

/-- Boundary impropriety for the log-adjusted modifier at `a = 0`: for every `c_1 > 0` and
`-1 \le c_2`, `\kappa^{-1} (1 + c_1 \log(1/\kappa))^{c_2}` is NOT integrable on `(0, 1)`. -/
theorem not_integrableOn_inv_mul_logAdjustedH_of_ge_neg_one {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : -1 ≤ c₂) :
    ¬ MeasureTheory.IntegrableOn (fun κ ↦ κ⁻¹ * logAdjustedH c₁ c₂ κ) (Set.Ioo 0 1) := by
  intro hint
  have haesm : AEStronglyMeasurable (fun κ ↦ κ⁻¹ * logAdjustedH c₁ (-1) κ)
      (volume.restrict (Set.Ioo 0 1)) := by
    have hcont : ContinuousOn (fun κ ↦ κ⁻¹ * logAdjustedH c₁ (-1) κ) (Set.Ioo 0 1) := by
      refine (continuousOn_id.inv₀ fun (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) ↦ hx.1.ne').mul ?_
      have hdiv : ContinuousOn (fun x : ℝ ↦ 1 / x) (Set.Ioo 0 1) :=
        continuousOn_const.div continuousOn_id fun (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) ↦
          hx.1.ne'
      have hbase : ContinuousOn (fun x : ℝ ↦ 1 + c₁ * Real.log (1 / x)) (Set.Ioo 0 1) :=
        continuousOn_const.add (continuousOn_const.mul (hdiv.log
          fun (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) ↦ div_ne_zero one_ne_zero hx.1.ne'))
      exact hbase.rpow_const fun (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) ↦ Or.inl (by
        have hlog : 0 ≤ Real.log (1 / x) := Real.log_nonneg ((one_le_div hx.1).mpr hx.2.le)
        exact (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc₁.le hlog)).ne')
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have hneg1 :
      MeasureTheory.IntegrableOn (fun κ ↦ κ⁻¹ * logAdjustedH c₁ (-1) κ) (Set.Ioo 0 1) := by
    refine hint.mono' haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with κ hκ
    have hbase_ge : 1 ≤ 1 + c₁ * Real.log (1 / κ) :=
      le_add_of_nonneg_right (mul_nonneg hc₁.le (Real.log_nonneg ((one_le_div hκ.1).mpr hκ.2.le)))
    have hrpow_le : logAdjustedH c₁ (-1) κ ≤ logAdjustedH c₁ c₂ κ :=
      Real.rpow_le_rpow_of_exponent_le hbase_ge hc₂
    have hnonneg : 0 ≤ κ⁻¹ * logAdjustedH c₁ (-1) κ :=
      mul_nonneg (inv_nonneg.mpr hκ.1.le) (logAdjustedH_pos hc₁ (-1) hκ.1 hκ.2.le).le
    rw [Real.norm_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_left hrpow_le (inv_nonneg.mpr hκ.1.le)
  exact not_integrableOn_inv_mul_logAdjustedH_neg_one hc₁ hneg1

private theorem three_halves_add_pos_of_le_lt {p : ℕ} {a : ℝ}
    (ha_low : -(p : ℝ) / 2 ≤ a) (ha_high : a < (p : ℝ) / 2 - 2) :
    0 < 3 * (p : ℝ) / 2 + a := by
  have hp2 : (2 : ℝ) < (p : ℝ) := by linarith
  linarith

/-- Corollary 4.1, Part 1 (`\ref{cor.minimax.example.1}`): minimaxity under the log-adjusted
prior `\eqref{prior.ex1}` when `0 < c_2 \le (p/2 + a + 2)/c_1` (`H` antitone). -/
theorem minimax_logAdjustedH_antitone {p : ℕ} {a b c₁ c₂ : ℝ}
    (hfin : MarginalFiniteCond p a (logAdjustedH c₁ c₂))
    (ha_low : -(p : ℝ) / 2 ≤ a) (ha_high : a < (p : ℝ) / 2 - 2) (ha_lt : a < 1)
    (hc₁ : 0 < c₁) (hc₂_pos : 0 < c₂) (hc₂_le : c₂ ≤ ((p : ℝ) / 2 + a + 2) / c₁)
    (hb_low : ((p : ℝ) + 2 * a + 2) / (3 * (p : ℝ) / 2 + a) ≤ b) (hb_lt : b < 1) :
    IsMinimaxGaussianMean p (bayesEstimator p a b (logAdjustedH c₁ c₂)) := by
  have hden : 0 < 3 * (p : ℝ) / 2 + a := three_halves_add_pos_of_le_lt ha_low ha_high
  have hnum : 0 < (p : ℝ) + 2 * a + 2 := by linarith
  have hb0 : 0 < b := lt_of_lt_of_le (div_pos hnum hden) hb_low
  have H := regularPriorAssumptions_logAdjustedH ha_lt hb0 hb_lt hc₁ c₂
  have hh1 := differentiableAt_logAdjustedH hc₁ c₂ ⟨zero_lt_one, le_rfl⟩
  have hH_anti := antitoneOn_logDerivRatio_logAdjustedH hc₁ hc₂_pos.le
  have hH1 : -((p : ℝ) / 2 + a + 2) ≤ logDerivRatio (logAdjustedH c₁ c₂) 1 := by
    rw [logDerivRatio_logAdjustedH_one hc₁ c₂]
    have hmul := (le_div_iff₀ hc₁).mp hc₂_le
    linarith
  exact minimax_of_antitone_logDerivRatio H hh1 hfin ha_low ha_high hH_anti hH1 hb_low

/-- Corollary 4.1, Part 1 for `-p/2 < a`, avoiding the `MarginalFiniteCond` hypothesis. -/
theorem minimax_logAdjustedH_antitone_of_gt {p : ℕ} {a b c₁ c₂ : ℝ}
    (ha_gt : -(p : ℝ) / 2 < a) (ha_high : a < (p : ℝ) / 2 - 2) (ha_lt : a < 1)
    (hc₁ : 0 < c₁) (hc₂_pos : 0 < c₂) (hc₂_le : c₂ ≤ ((p : ℝ) / 2 + a + 2) / c₁)
    (hb_low : ((p : ℝ) + 2 * a + 2) / (3 * (p : ℝ) / 2 + a) ≤ b) (hb_lt : b < 1) :
    IsMinimaxGaussianMean p (bayesEstimator p a b (logAdjustedH c₁ c₂)) :=
  minimax_logAdjustedH_antitone (marginalFiniteCond_of_neg_half_lt ha_gt _)
    ha_gt.le ha_high ha_lt hc₁ hc₂_pos hc₂_le hb_low hb_lt

/-- Corollary 4.1, Part 2 (`\ref{cor.minimax.example.2}`): minimaxity under the log-adjusted
prior `\eqref{prior.ex1}` when `c_2 < 0` and `(p + 2a + 2 - 2 c_1 c_2)/(3p/2 + a) \le b < 1`
(which automatically implies `-(p/2 - a - 2)/(2 c_1) < c_2`). -/
theorem minimax_logAdjustedH_monotone {p : ℕ} {a b c₁ c₂ : ℝ}
    (hfin : MarginalFiniteCond p a (logAdjustedH c₁ c₂))
    (ha_low : -(p : ℝ) / 2 ≤ a) (ha_high : a < (p : ℝ) / 2 - 2) (ha_lt : a < 1)
    (hc₁ : 0 < c₁) (hc₂_neg : c₂ < 0)
    (hb_low : ((p : ℝ) + 2 * a + 2 - 2 * c₁ * c₂) / (3 * (p : ℝ) / 2 + a) ≤ b)
    (hb_lt : b < 1) :
    IsMinimaxGaussianMean p (bayesEstimator p a b (logAdjustedH c₁ c₂)) := by
  have hden : 0 < 3 * (p : ℝ) / 2 + a := three_halves_add_pos_of_le_lt ha_low ha_high
  have hneg : 0 < -2 * c₁ * c₂ := by nlinarith
  have hnum : 0 < (p : ℝ) + 2 * a + 2 - 2 * c₁ * c₂ := by linarith
  have hb0 : 0 < b := lt_of_lt_of_le (div_pos hnum hden) hb_low
  have H := regularPriorAssumptions_logAdjustedH ha_lt hb0 hb_lt hc₁ c₂
  have hh1 := differentiableAt_logAdjustedH hc₁ c₂ ⟨zero_lt_one, le_rfl⟩
  have hH_mono := monotoneOn_logDerivRatio_logAdjustedH hc₁ hc₂_neg.le
  have hb_low' : ((p : ℝ) + 2 * a + 2 + 2 * logDerivRatio (logAdjustedH c₁ c₂) 1) /
      (3 * (p : ℝ) / 2 + a) ≤ b := by
    rw [logDerivRatio_logAdjustedH_one hc₁ c₂]
    convert hb_low using 2
    ring
  exact minimax_of_monotone_logDerivRatio H hh1 hfin ha_low ha_high hH_mono hb_low'

/-- Corollary 4.1, Part 2 discharging `MarginalFiniteCond` directly from either `-p/2 < a` or
the boundary propriety condition `a = -p/2 ∧ c_2 < -1`. -/
theorem minimax_logAdjustedH_monotone_of_gt_or_lt_neg_one {p : ℕ} {a b c₁ c₂ : ℝ}
    (ha_cond : -(p : ℝ) / 2 < a ∨ (a = -(p : ℝ) / 2 ∧ c₂ < -1))
    (ha_high : a < (p : ℝ) / 2 - 2) (ha_lt : a < 1)
    (hc₁ : 0 < c₁) (hc₂_neg : c₂ < 0)
    (hb_low : ((p : ℝ) + 2 * a + 2 - 2 * c₁ * c₂) / (3 * (p : ℝ) / 2 + a) ≤ b)
    (hb_lt : b < 1) :
    IsMinimaxGaussianMean p (bayesEstimator p a b (logAdjustedH c₁ c₂)) := by
  have ha_low : -(p : ℝ) / 2 ≤ a := by
    rcases ha_cond with hgt | ⟨heq, _⟩ <;> linarith
  have hfin : MarginalFiniteCond p a (logAdjustedH c₁ c₂) := by
    rcases ha_cond with hgt | ⟨heq, hc₂_lt⟩
    · exact marginalFiniteCond_of_neg_half_lt hgt _
    · exact Or.inr ⟨heq, integrableOn_inv_mul_logAdjustedH_of_lt_neg_one hc₁ hc₂_lt⟩
  exact minimax_logAdjustedH_monotone hfin ha_low ha_high ha_lt hc₁ hc₂_neg hb_low hb_lt

/-- Propriety of the boundary log-adjusted prior `\eqref{choice.ex1}` (`a = 0`, `c_1 = (p-4)/16`,
`c_2 = -2`) for every `p \ge 5` and `b \in (0, 1)`. -/
theorem priorKappa_integrableOn_logAdjustedBoundary {p : ℕ} (hp : 5 ≤ p)
    {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    MeasureTheory.IntegrableOn
      (priorKappa 0 b (logAdjustedH (((p : ℝ) - 4) / 16) (-2))) (Set.Ioo 0 1) := by
  have hp' : (5 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
  have hc₁ : 0 < ((p : ℝ) - 4) / 16 := by linarith
  have H := regularPriorAssumptions_logAdjustedH (a := 0) (b := b) zero_lt_one hb0 hb1 hc₁ (-2)
  exact priorKappa_integrableOn H (Or.inr ⟨rfl, integrableOn_inv_mul_logAdjustedH_neg_two hc₁⟩)

/-- Minimaxity of the Bayes estimator under the proper-boundary log-adjusted prior
`\eqref{choice.ex1}` (`a = 0`, `c_1 = (p-4)/16`, `c_2 = -2`, `(5p+4)/(6p) \le b < 1`) for every
`p \ge 5`. -/
theorem isMinimaxGaussianMean_logAdjustedBoundary {p : ℕ} (hp : 5 ≤ p)
    {b : ℝ} (hb_low : (5 * (p : ℝ) + 4) / (6 * (p : ℝ)) ≤ b) (hb_lt : b < 1) :
    IsMinimaxGaussianMean p
      (bayesEstimator p 0 b (logAdjustedH (((p : ℝ) - 4) / 16) (-2))) := by
  have hp' : (5 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
  have hc₁ : 0 < ((p : ℝ) - 4) / 16 := by linarith
  have hb_eq : ((p : ℝ) + 2 * (0 : ℝ) + 2 - 2 * (((p : ℝ) - 4) / 16) * (-2 : ℝ)) /
      (3 * (p : ℝ) / 2 + 0) = (5 * (p : ℝ) + 4) / (6 * (p : ℝ)) := by
    field_simp [(by linarith : (p : ℝ) ≠ 0)]
    ring
  rw [← hb_eq] at hb_low
  exact minimax_logAdjustedH_monotone_of_gt_or_lt_neg_one (Or.inl (by linarith))
    (by linarith) zero_lt_one hc₁ (by norm_num) hb_low hb_lt

/-! ### Section 4.3: Hypergeometric inverted-beta boundary and Corollary 4.2 -/

/-- For the hypergeometric inverted-beta modifier
`h(\kappa) = (1 + c_3 \kappa)^{c_4} \exp(d \kappa)` (`c_3 \ge 0`), `\kappa^{-1} h(\kappa)` is
never integrable on `(0, 1)`; thus `MarginalFiniteCond` holds if and only if `-p/2 < a`. -/
theorem not_integrableOn_inv_mul_hypergeometricH {c₃ : ℝ} (hc₃ : 0 ≤ c₃) (c₄ d : ℝ) :
    ¬ MeasureTheory.IntegrableOn (fun κ ↦ κ⁻¹ * hypergeometricH c₃ c₄ d κ) (Set.Ioo 0 1) := by
  intro hint
  let m : ℝ := min 1 ((1 + c₃) ^ c₄) * Real.exp (-|d|)
  have hc3_pos : 0 < 1 + c₃ := by linarith
  have hm_pos : 0 < m :=
    mul_pos (lt_min zero_lt_one (Real.rpow_pos_of_pos hc3_pos _)) (Real.exp_pos _)
  have haesm : AEStronglyMeasurable (fun κ : ℝ ↦ κ⁻¹) (volume.restrict (Set.Ioo 0 1)) :=
    (continuousOn_id.inv₀ fun (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) ↦
      hx.1.ne').aestronglyMeasurable measurableSet_Ioo
  have hinv_int : MeasureTheory.IntegrableOn (fun κ : ℝ ↦ κ⁻¹) (Set.Ioo 0 1) := by
    refine (hint.const_mul m⁻¹).mono' haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with κ hκ
    have hbase_ge : 1 ≤ 1 + c₃ * κ := le_add_of_nonneg_right (mul_nonneg hc₃ hκ.1.le)
    have hbase_le : 1 + c₃ * κ ≤ 1 + c₃ := by nlinarith [hκ.2]
    have hbase_pos : 0 < 1 + c₃ * κ := by linarith
    have hrpow_ge : min 1 ((1 + c₃) ^ c₄) ≤ (1 + c₃ * κ) ^ c₄ := by
      rcases le_or_gt 0 c₄ with hc₄ | hc₄
      · exact (min_le_left _ _).trans (Real.one_le_rpow hbase_ge hc₄)
      · exact (min_le_right _ _).trans
          (Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le hc₄.le)
    have hexp_ge : Real.exp (-|d|) ≤ Real.exp (d * κ) := by
      refine Real.exp_le_exp.mpr ?_
      have hd_abs : -|d| ≤ d := neg_abs_le d
      have hd_mul : -|d| ≤ -(|d| * κ) := by nlinarith [abs_nonneg d, hκ.2]
      have hd_mul2 : -(|d| * κ) ≤ d * κ := by nlinarith [hκ.1, hd_abs]
      linarith
    have hh_ge : m ≤ hypergeometricH c₃ c₄ d κ := by
      rw [hypergeometricH_apply]
      exact mul_le_mul hrpow_ge hexp_ge (Real.exp_pos _).le
        (Real.rpow_nonneg hbase_pos.le _)
    have hinv_nn : 0 ≤ κ⁻¹ := inv_nonneg.mpr hκ.1.le
    rw [Real.norm_of_nonneg hinv_nn]
    calc
      κ⁻¹ = m⁻¹ * (m * κ⁻¹) := by field_simp [hm_pos.ne']
      _ ≤ m⁻¹ * (κ⁻¹ * hypergeometricH c₃ c₄ d κ) := by
          rw [mul_comm m κ⁻¹]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh_ge hinv_nn)
            (inv_pos.mpr hm_pos).le
  have hrpow_int : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ t ^ ((0 : ℝ) - 1) * (1 - t) ^ ((1 : ℝ) - 1)) (Set.Ioo 0 1) := by
    refine hinv_int.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
    rw [zero_sub, Real.rpow_neg_one, sub_self, Real.rpow_zero, mul_one]
  have hlt := ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 0) (b := 1)).mp hrpow_int).1
  exact lt_irrefl (0 : ℝ) hlt

/-- Corollary 4.2, Part 1 (`\ref{2.cor.minimax.example.1}`, repaired bound): minimaxity under the
hypergeometric inverted-beta prior `\eqref{prior.ex2}` in the antitone regime with the corrected
lower bound `-(p/2 + a + 2) \le d + c_3 c_4 / (1 + c_3)`. -/
theorem minimax_hypergeometricH_antitone {p : ℕ} {a b c₃ c₄ d : ℝ}
    (hfin : MarginalFiniteCond p a (hypergeometricH c₃ c₄ d))
    (ha_low : -(p : ℝ) / 2 ≤ a) (ha_high : a < (p : ℝ) / 2 - 2) (ha_lt : a < 1)
    (hc₃ : 0 < c₃)
    (hcond : (0 ≤ d ∧ c₄ ≤ -(c₃ + 1) ^ 2 * d / c₃) ∨ (d < 0 ∧ c₄ ≤ -d / c₃))
    (hH1 : -((p : ℝ) / 2 + a + 2) ≤ d + c₃ * c₄ / (1 + c₃))
    (hb_low : ((p : ℝ) + 2 * a + 2) / (3 * (p : ℝ) / 2 + a) ≤ b) (hb_lt : b < 1) :
    IsMinimaxGaussianMean p (bayesEstimator p a b (hypergeometricH c₃ c₄ d)) := by
  have hden : 0 < 3 * (p : ℝ) / 2 + a := three_halves_add_pos_of_le_lt ha_low ha_high
  have hnum : 0 < (p : ℝ) + 2 * a + 2 := by linarith
  have hb0 : 0 < b := lt_of_lt_of_le (div_pos hnum hden) hb_low
  have H := regularPriorAssumptions_hypergeometricH ha_lt hb0 hb_lt hc₃ c₄ d
  have hh1 := differentiableAt_hypergeometricH hc₃ c₄ d zero_le_one
  have hH_anti := antitoneOn_logDerivRatio_hypergeometricH hc₃ hcond
  have hH1' : -((p : ℝ) / 2 + a + 2) ≤ logDerivRatio (hypergeometricH c₃ c₄ d) 1 := by
    rwa [logDerivRatio_hypergeometricH_one hc₃ c₄ d]
  exact minimax_of_antitone_logDerivRatio H hh1 hfin ha_low ha_high hH_anti hH1' hb_low

/-- Corollary 4.2, Part 1 for `-p/2 < a`, avoiding the `MarginalFiniteCond` hypothesis. -/
theorem minimax_hypergeometricH_antitone_of_gt {p : ℕ} {a b c₃ c₄ d : ℝ}
    (ha_gt : -(p : ℝ) / 2 < a) (ha_high : a < (p : ℝ) / 2 - 2) (ha_lt : a < 1)
    (hc₃ : 0 < c₃)
    (hcond : (0 ≤ d ∧ c₄ ≤ -(c₃ + 1) ^ 2 * d / c₃) ∨ (d < 0 ∧ c₄ ≤ -d / c₃))
    (hH1 : -((p : ℝ) / 2 + a + 2) ≤ d + c₃ * c₄ / (1 + c₃))
    (hb_low : ((p : ℝ) + 2 * a + 2) / (3 * (p : ℝ) / 2 + a) ≤ b) (hb_lt : b < 1) :
    IsMinimaxGaussianMean p (bayesEstimator p a b (hypergeometricH c₃ c₄ d)) :=
  minimax_hypergeometricH_antitone (marginalFiniteCond_of_neg_half_lt ha_gt _)
    ha_gt.le ha_high ha_lt hc₃ hcond hH1 hb_low hb_lt

/-- Recovery of the printed inequality `-(p/2 - a - 2) \le d + c_3 c_4 / (1 + c_3)` in
Corollary 4.2 Part 1 (`\ref{2.cor.minimax.example.1}`) whenever `-2 \le a`. -/
theorem minimax_hypergeometricH_antitone_of_ge_neg_two {p : ℕ} {a b c₃ c₄ d : ℝ}
    (ha_gt : -(p : ℝ) / 2 < a) (ha_ge : -2 ≤ a)
    (ha_high : a < (p : ℝ) / 2 - 2) (ha_lt : a < 1)
    (hc₃ : 0 < c₃)
    (hcond : (0 ≤ d ∧ c₄ ≤ -(c₃ + 1) ^ 2 * d / c₃) ∨ (d < 0 ∧ c₄ ≤ -d / c₃))
    (hH1 : -((p : ℝ) / 2 - a - 2) ≤ d + c₃ * c₄ / (1 + c₃))
    (hb_low : ((p : ℝ) + 2 * a + 2) / (3 * (p : ℝ) / 2 + a) ≤ b) (hb_lt : b < 1) :
    IsMinimaxGaussianMean p (bayesEstimator p a b (hypergeometricH c₃ c₄ d)) :=
  minimax_hypergeometricH_antitone_of_gt ha_gt ha_high ha_lt hc₃ hcond (by linarith) hb_low hb_lt

/-- Corollary 4.2, Part 2 (`\ref{2.cor.minimax.example.2}`): minimaxity under the hypergeometric
inverted-beta prior `\eqref{prior.ex2}` in the monotone regime, where `hb_low` and `b < 1`
automatically force `H(1) < (p/2 - a - 2)/2`. -/
theorem minimax_hypergeometricH_monotone {p : ℕ} {a b c₃ c₄ d : ℝ}
    (hfin : MarginalFiniteCond p a (hypergeometricH c₃ c₄ d))
    (ha_low : -(p : ℝ) / 2 ≤ a) (ha_high : a < (p : ℝ) / 2 - 2) (ha_lt : a < 1)
    (hc₃ : 0 < c₃)
    (hcond : (0 ≤ d ∧ -d / c₃ ≤ c₄) ∨ (d < 0 ∧ -(c₃ + 1) ^ 2 * d / c₃ < c₄))
    (hb_low : ((p : ℝ) + 2 * a + 2 + 2 * (d + c₃ * c₄ / (1 + c₃))) /
      (3 * (p : ℝ) / 2 + a) ≤ b)
    (hb_lt : b < 1) :
    IsMinimaxGaussianMean p (bayesEstimator p a b (hypergeometricH c₃ c₄ d)) := by
  have hden : 0 < 3 * (p : ℝ) / 2 + a := three_halves_add_pos_of_le_lt ha_low ha_high
  have hH_mono := monotoneOn_logDerivRatio_hypergeometricH hc₃ hcond
  have hH1_nonneg : 0 ≤ d + c₃ * c₄ / (1 + c₃) := by
    have h01 := hH_mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    rwa [logDerivRatio_zero, logDerivRatio_hypergeometricH_one hc₃ c₄ d] at h01
  have hnum : 0 < (p : ℝ) + 2 * a + 2 + 2 * (d + c₃ * c₄ / (1 + c₃)) := by linarith
  have hb0 : 0 < b := lt_of_lt_of_le (div_pos hnum hden) hb_low
  have H := regularPriorAssumptions_hypergeometricH ha_lt hb0 hb_lt hc₃ c₄ d
  have hh1 := differentiableAt_hypergeometricH hc₃ c₄ d zero_le_one
  have hb_low' : ((p : ℝ) + 2 * a + 2 + 2 * logDerivRatio (hypergeometricH c₃ c₄ d) 1) /
      (3 * (p : ℝ) / 2 + a) ≤ b := by
    rwa [logDerivRatio_hypergeometricH_one hc₃ c₄ d]
  exact minimax_of_monotone_logDerivRatio H hh1 hfin ha_low ha_high hH_mono hb_low'

/-- Corollary 4.2, Part 2 for `-p/2 < a`, avoiding the `MarginalFiniteCond` hypothesis. -/
theorem minimax_hypergeometricH_monotone_of_gt {p : ℕ} {a b c₃ c₄ d : ℝ}
    (ha_gt : -(p : ℝ) / 2 < a) (ha_high : a < (p : ℝ) / 2 - 2) (ha_lt : a < 1)
    (hc₃ : 0 < c₃)
    (hcond : (0 ≤ d ∧ -d / c₃ ≤ c₄) ∨ (d < 0 ∧ -(c₃ + 1) ^ 2 * d / c₃ < c₄))
    (hb_low : ((p : ℝ) + 2 * a + 2 + 2 * (d + c₃ * c₄ / (1 + c₃))) /
      (3 * (p : ℝ) / 2 + a) ≤ b)
    (hb_lt : b < 1) :
    IsMinimaxGaussianMean p (bayesEstimator p a b (hypergeometricH c₃ c₄ d)) :=
  minimax_hypergeometricH_monotone (marginalFiniteCond_of_neg_half_lt ha_gt _)
    ha_gt.le ha_high ha_lt hc₃ hcond hb_low hb_lt

/-! ### Section 5.1 & 5.3: MCMC integrability and shrinkage asymptotics -/

/-- Propriety of the independent Metropolis--Hastings proposal `\mathrm{Beta}(\max(a, 1/2), 1/2)`
on `(0, 1)`. -/
theorem betaProposalUnnorm_integrableOn (a : ℝ) :
    MeasureTheory.IntegrableOn (betaProposalUnnorm (max a (1 / 2)) (1 / 2)) (Set.Ioo 0 1) := by
  rw [betaProposalUnnorm_def]
  exact (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff
    (a := max a (1 / 2)) (b := 1 / 2)).mpr
    ⟨lt_of_lt_of_le (by norm_num) (le_max_right a (1 / 2)), by norm_num⟩

/-- Integrability of the unnormalized posterior density `\tilde{\pi}(\kappa)` given `y` on
`(0, 1)` under standing prior regularity and marginal finiteness. -/
theorem posteriorKappaUnnorm_integrableOn {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    (y : EuclideanSpace ℝ (Fin p)) :
    MeasureTheory.IntegrableOn (posteriorKappaUnnorm p a b h y) (Set.Ioo 0 1) := by
  have hα : 0 < (p : ℝ) / 2 + a ∨
      ((p : ℝ) / 2 + a = 0 ∧ MeasureTheory.IntegrableOn (fun κ ↦ κ⁻¹ * h κ) (Set.Ioo 0 1)) := by
    rcases hfin with hgt | ⟨heq, hint⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, hint⟩
  have hbase := integrableOn_rpow_sub_mul_h H hα
  have haesm : AEStronglyMeasurable (posteriorKappaUnnorm p a b h y)
      (volume.restrict (Set.Ioo 0 1)) := by
    have hcont : ContinuousOn (posteriorKappaUnnorm p a b h y) (Set.Ioo 0 1) := by
      rw [posteriorKappaUnnorm_def]
      refine (((continuousOn_id.rpow_const fun (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) ↦
          Or.inl hx.1.ne').mul
        ((continuousOn_const.sub continuousOn_id).rpow_const
          fun (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) ↦
            Or.inl (sub_ne_zero.mpr hx.2.ne'))).mul ?_).mul
        (H.contDiffOn.continuousOn.mono Set.Ioo_subset_Ioc_self)
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  refine hbase.mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with κ hκ
  have hκ_pos : 0 < κ := hκ.1
  have h1κ_pos : 0 < 1 - κ := sub_pos.mpr hκ.2
  have hh_pos : 0 < h κ := H.h_pos (Set.Ioo_subset_Ioc_self hκ)
  have hexp_le : Real.exp (-(‖y‖ ^ 2 / 2) * κ) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg ‖y‖, hκ_pos]
  rw [posteriorKappaUnnorm_apply]
  have hnonneg : 0 ≤ κ ^ (a + (p : ℝ) / 2 - 1) * (1 - κ) ^ (b - 1) *
      Real.exp (-(‖y‖ ^ 2 / 2) * κ) * h κ :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hκ_pos.le _)
      (Real.rpow_nonneg h1κ_pos.le _)) (Real.exp_pos _).le) hh_pos.le
  rw [Real.norm_of_nonneg hnonneg]
  have hrpow : κ ^ (a + (p : ℝ) / 2 - 1) = κ ^ ((p : ℝ) / 2 + a - 1) := by ring_nf
  rw [hrpow]
  calc
    κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * Real.exp (-(‖y‖ ^ 2 / 2) * κ) * h κ
      = Real.exp (-(‖y‖ ^ 2 / 2) * κ) *
          (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ) := by ring
    _ ≤ 1 * (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ) := by gcongr
    _ = κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ := one_mul _

/-- Section 5.3 shrinkage-factor asymptotics for the half-Cauchy variant `\eqref{prior1}`
(`p \ge 7`): `\phi(s) \to p + 2a_*` strictly from above at rate `\Omega(1/s)`, and `\phi` is
neither monotone non-decreasing nor monotone non-increasing on `(0, \infty)`. -/
theorem shrinkageFactor_halfCauchyVariant_asymptotics {p : ℕ} (hp : 7 ≤ p) :
    let a := halfCauchyVariantParam p
    Filter.Tendsto (shrinkageFactor p a a (fun _ ↦ 1)) Filter.atTop
      (nhds ((p : ℝ) + 2 * a)) ∧
    (∃ c > 0, ∀ᶠ s in Filter.atTop,
      c ≤ s * (shrinkageFactor p a a (fun _ ↦ 1) s - ((p : ℝ) + 2 * a))) ∧
    ¬ MonotoneOn (shrinkageFactor p a a (fun _ ↦ 1)) (Set.Ioi 0) ∧
    ¬ AntitoneOn (shrinkageFactor p a a (fun _ ↦ 1)) (Set.Ioi 0) := by
  dsimp only
  have hp' : (7 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
  have ha := halfCauchyVariantParam_mem_Ioo hp
  have H := regularPriorAssumptions_const_one ha.2 ha.1 ha.2
  have hfin : MarginalFiniteCond p (halfCauchyVariantParam p) (fun _ ↦ 1) :=
    marginalFiniteCond_of_neg_half_lt (by linarith) _
  have hmono : MonotoneOn (logDerivRatio (fun _ ↦ 1)) (Set.Icc 0 1) := by
    intro _ _ _ _ _
    simp
  exact ⟨tendsto_shrinkageFactor_atTop H hfin,
    not_monotone_shrinkageFactor_of_monotone_logDerivRatio H hfin hmono⟩

/-- Section 5.3 shrinkage-factor asymptotics for the proper-boundary log-adjusted prior
`\eqref{prior2}` (`p \ge 5`, `0 < b < 1`): `\phi(s) \to p` strictly from above at rate
`\Omega(1/s)`, and `\phi` is neither monotone non-decreasing nor monotone non-increasing on
`(0, \infty)`. -/
theorem shrinkageFactor_logAdjustedBoundary_asymptotics {p : ℕ} (hp : 5 ≤ p)
    {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    let h := logAdjustedH (((p : ℝ) - 4) / 16) (-2)
    Filter.Tendsto (shrinkageFactor p 0 b h) Filter.atTop (nhds (p : ℝ)) ∧
    (∃ c > 0, ∀ᶠ s in Filter.atTop,
      c ≤ s * (shrinkageFactor p 0 b h s - (p : ℝ))) ∧
    ¬ MonotoneOn (shrinkageFactor p 0 b h) (Set.Ioi 0) ∧
    ¬ AntitoneOn (shrinkageFactor p 0 b h) (Set.Ioi 0) := by
  dsimp only
  have hp' : (5 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
  have hc₁ : 0 < ((p : ℝ) - 4) / 16 := by linarith
  have H := regularPriorAssumptions_logAdjustedH (a := 0) (b := b) zero_lt_one hb0 hb1 hc₁ (-2)
  have hfin : MarginalFiniteCond p 0 (logAdjustedH (((p : ℝ) - 4) / 16) (-2)) :=
    marginalFiniteCond_of_neg_half_lt (by linarith) _
  have hmono := monotoneOn_logDerivRatio_logAdjustedH hc₁ (by norm_num : (-2 : ℝ) ≤ 0)
  simpa using And.intro (tendsto_shrinkageFactor_atTop H hfin)
    (not_monotone_shrinkageFactor_of_monotone_logDerivRatio H hfin hmono)

/-! ### Concrete `p = 10` non-vacuity witnesses -/

/-- Concrete `p = 10` non-vacuity witness for the half-Cauchy variant `\eqref{prior1}`:
propriety, minimaxity, shrinkage convergence to `10 + 2a_* \in (11.7309, 11.7310)` from above,
and non-monotonicity of `\phi`. -/
theorem prior1_ten_witness :
    let a := halfCauchyVariantParam 10
    MeasureTheory.IntegrableOn (priorKappa a a (fun _ ↦ 1)) (Set.Ioo 0 1) ∧
    IsMinimaxGaussianMean 10 (bayesEstimator 10 a a (fun _ ↦ 1)) ∧
    Filter.Tendsto (shrinkageFactor 10 a a (fun _ ↦ 1)) Filter.atTop
      (nhds ((10 : ℝ) + 2 * a)) ∧
    (∃ c > 0, ∀ᶠ s in Filter.atTop,
      c ≤ s * (shrinkageFactor 10 a a (fun _ ↦ 1) s - ((10 : ℝ) + 2 * a))) ∧
    ¬ MonotoneOn (shrinkageFactor 10 a a (fun _ ↦ 1)) (Set.Ioi 0) ∧
    ¬ AntitoneOn (shrinkageFactor 10 a a (fun _ ↦ 1)) (Set.Ioi 0) ∧
    ((11.7309 : ℝ) < 10 + 2 * a ∧ 10 + 2 * a < 11.7310) := by
  dsimp only
  have hp10 : (7 : ℕ) ≤ 10 := by decide
  have hbounds : (11.7309 : ℝ) < 10 + 2 * halfCauchyVariantParam 10 ∧
      10 + 2 * halfCauchyVariantParam 10 < 11.7310 := by
    rw [halfCauchyVariantParam_apply]
    have hlow : (29.4618 : ℝ) < Real.sqrt (9 * (10 : ℝ) ^ 2 - 8 * (10 : ℝ) + 48) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 29.4618)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hhigh : Real.sqrt (9 * (10 : ℝ) ^ 2 - 8 * (10 : ℝ) + 48) < 29.4620 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 29.4620)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    constructor <;> linarith
  exact ⟨priorKappa_integrableOn_halfCauchyVariant hp10,
    isMinimaxGaussianMean_halfCauchyVariant hp10,
    (shrinkageFactor_halfCauchyVariant_asymptotics hp10).1,
    (shrinkageFactor_halfCauchyVariant_asymptotics hp10).2.1,
    (shrinkageFactor_halfCauchyVariant_asymptotics hp10).2.2.1,
    (shrinkageFactor_halfCauchyVariant_asymptotics hp10).2.2.2,
    hbounds⟩

/-- Concrete `p = 10` non-vacuity witness for the log-adjusted boundary prior `\eqref{prior2}`
(`a = 0`, `b = 54/60 = 9/10`, `c_1 = 3/8`, `c_2 = -2`): propriety, minimaxity, shrinkage
convergence to `10` from above, and non-monotonicity of `\phi`. -/
theorem prior2_ten_witness :
    MeasureTheory.IntegrableOn (priorKappa 0 (9 / 10) (logAdjustedH (3 / 8) (-2)))
      (Set.Ioo 0 1) ∧
    IsMinimaxGaussianMean 10 (bayesEstimator 10 0 (9 / 10) (logAdjustedH (3 / 8) (-2))) ∧
    Filter.Tendsto (shrinkageFactor 10 0 (9 / 10) (logAdjustedH (3 / 8) (-2)))
      Filter.atTop (nhds 10) ∧
    (∃ c > 0, ∀ᶠ s in Filter.atTop,
      c ≤ s * (shrinkageFactor 10 0 (9 / 10) (logAdjustedH (3 / 8) (-2)) s - 10)) ∧
    ¬ MonotoneOn (shrinkageFactor 10 0 (9 / 10) (logAdjustedH (3 / 8) (-2))) (Set.Ioi 0) ∧
    ¬ AntitoneOn (shrinkageFactor 10 0 (9 / 10) (logAdjustedH (3 / 8) (-2))) (Set.Ioi 0) := by
  have hp10 : (5 : ℕ) ≤ 10 := by decide
  have hc₁ : ((3 / 8 : ℝ)) = (((10 : ℕ) : ℝ) - 4) / 16 := by norm_num
  have hb_low : (5 * ((10 : ℕ) : ℝ) + 4) / (6 * ((10 : ℕ) : ℝ)) ≤ (9 / 10 : ℝ) := by norm_num
  have hb0 : (0 : ℝ) < 9 / 10 := by norm_num
  have hb1 : (9 / 10 : ℝ) < 1 := by norm_num
  rw [hc₁]
  exact ⟨priorKappa_integrableOn_logAdjustedBoundary hp10 hb0 hb1,
    isMinimaxGaussianMean_logAdjustedBoundary hp10 hb_low hb1,
    by simpa using shrinkageFactor_logAdjustedBoundary_asymptotics hp10 hb0 hb1⟩

/-- Concrete `p = 10` non-vacuity witness for the antitone (`c_2 > 0`) log-adjusted prior
with `a = 1/2`, `b = 6/7`, `c_1 = 1`, `c_2 = 1`: propriety, minimaxity, and shrinkage convergence
to `11`. -/
theorem logAdjusted_pos_ten_witness :
    MeasureTheory.IntegrableOn (priorKappa (1 / 2) (6 / 7) (logAdjustedH 1 1)) (Set.Ioo 0 1) ∧
    IsMinimaxGaussianMean 10 (bayesEstimator 10 (1 / 2) (6 / 7) (logAdjustedH 1 1)) ∧
    Filter.Tendsto (shrinkageFactor 10 (1 / 2) (6 / 7) (logAdjustedH 1 1))
      Filter.atTop (nhds 11) := by
  have H := regularPriorAssumptions_logAdjustedH (a := 1 / 2) (b := 6 / 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1) 1
  have hfin : MarginalFiniteCond 10 (1 / 2) (logAdjustedH 1 1) :=
    marginalFiniteCond_of_neg_half_lt (by norm_num) _
  have hlim := tendsto_shrinkageFactor_atTop H hfin
  rw [show ((10 : ℕ) : ℝ) + 2 * (1 / 2 : ℝ) = 11 by norm_num] at hlim
  exact ⟨priorKappa_integrableOn H (Or.inl (by norm_num)),
    minimax_logAdjustedH_antitone_of_gt (p := 10) (a := 1 / 2) (b := 6 / 7) (c₁ := 1) (c₂ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    hlim⟩

/-- Concrete `p = 10` non-vacuity witness for the Polson--Scott hypergeometric inverted-beta
modifier (`c_3 = 1`, `c_4 = -1`, `d = 0`) with `a = 1/2`, `b = 6/7`: propriety, minimaxity, and
shrinkage convergence to `11`. -/
theorem hypergeometric_polsonScott_ten_witness :
    MeasureTheory.IntegrableOn (priorKappa (1 / 2) (6 / 7) (hypergeometricH 1 (-1) 0))
      (Set.Ioo 0 1) ∧
    IsMinimaxGaussianMean 10 (bayesEstimator 10 (1 / 2) (6 / 7) (hypergeometricH 1 (-1) 0)) ∧
    Filter.Tendsto (shrinkageFactor 10 (1 / 2) (6 / 7) (hypergeometricH 1 (-1) 0))
      Filter.atTop (nhds 11) := by
  have H := regularPriorAssumptions_hypergeometricH (a := 1 / 2) (b := 6 / 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1) (-1) 0
  have hfin : MarginalFiniteCond 10 (1 / 2) (hypergeometricH 1 (-1) 0) :=
    marginalFiniteCond_of_neg_half_lt (by norm_num) _
  have hlim := tendsto_shrinkageFactor_atTop H hfin
  rw [show ((10 : ℕ) : ℝ) + 2 * (1 / 2 : ℝ) = 11 by norm_num] at hlim
  exact ⟨priorKappa_integrableOn H (Or.inl (by norm_num)),
    minimax_hypergeometricH_antitone_of_gt (p := 10) (a := 1 / 2) (b := 6 / 7)
      (c₃ := 1) (c₄ := -1) (d := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl ⟨le_rfl, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num),
    hlim⟩

/-- Concrete `p = 10` non-vacuity witness for the monotone positive-`(c_4, d)` hypergeometric
inverted-beta modifier (`c_3 = 1`, `c_4 = 1`, `d = 1/2`) with `a = 1/2`, `b = 30/31`: propriety,
minimaxity, shrinkage convergence to `11` from above, and non-monotonicity of `\phi`. -/
theorem hypergeometric_monotone_ten_witness :
    MeasureTheory.IntegrableOn (priorKappa (1 / 2) (30 / 31) (hypergeometricH 1 1 (1 / 2)))
      (Set.Ioo 0 1) ∧
    IsMinimaxGaussianMean 10 (bayesEstimator 10 (1 / 2) (30 / 31) (hypergeometricH 1 1 (1 / 2))) ∧
    Filter.Tendsto (shrinkageFactor 10 (1 / 2) (30 / 31) (hypergeometricH 1 1 (1 / 2)))
      Filter.atTop (nhds 11) ∧
    (∃ c > 0, ∀ᶠ s in Filter.atTop,
      c ≤ s * (shrinkageFactor 10 (1 / 2) (30 / 31) (hypergeometricH 1 1 (1 / 2)) s - 11)) ∧
    ¬ MonotoneOn (shrinkageFactor 10 (1 / 2) (30 / 31) (hypergeometricH 1 1 (1 / 2)))
      (Set.Ioi 0) ∧
    ¬ AntitoneOn (shrinkageFactor 10 (1 / 2) (30 / 31) (hypergeometricH 1 1 (1 / 2)))
      (Set.Ioi 0) := by
  have H := regularPriorAssumptions_hypergeometricH (a := 1 / 2) (b := 30 / 31)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1) 1 (1 / 2)
  have hfin : MarginalFiniteCond 10 (1 / 2) (hypergeometricH 1 1 (1 / 2)) :=
    marginalFiniteCond_of_neg_half_lt (by norm_num) _
  have hmono := monotoneOn_logDerivRatio_hypergeometricH (c₃ := 1) (c₄ := 1) (d := 1 / 2)
    (by norm_num) (Or.inl ⟨by norm_num, by norm_num⟩)
  have hlim := tendsto_shrinkageFactor_atTop H hfin
  rw [show ((10 : ℕ) : ℝ) + 2 * (1 / 2 : ℝ) = 11 by norm_num] at hlim
  have hnonmono := not_monotone_shrinkageFactor_of_monotone_logDerivRatio H hfin hmono
  rw [show ((10 : ℕ) : ℝ) + 2 * (1 / 2 : ℝ) = 11 by norm_num] at hnonmono
  exact ⟨priorKappa_integrableOn H (Or.inl (by norm_num)),
    minimax_hypergeometricH_monotone_of_gt (p := 10) (a := 1 / 2) (b := 30 / 31)
      (c₃ := 1) (c₄ := 1) (d := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num),
    hlim, hnonmono⟩

end Papers.arxiv_2308_09339
