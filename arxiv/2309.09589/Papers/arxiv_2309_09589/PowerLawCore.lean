module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin F. Maier, "Maximum-likelihood fits
   of piece-wise Pareto distributions with finite and non-zero core", arXiv:2309.09589 (v1),
   https://arxiv.org/abs/2309.09589. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09589.PiecewisePareto
public import TauCeti.Probability.Quantile
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Power-Law Core (`pow-Pareto`) and Forced Power-Law Core ($\beta = \alpha$)

Formalizes Section 3.1 and Appendix C of Benjamin F. Maier,
*Maximum-likelihood fits of piece-wise Pareto distributions with finite and non-zero core*
(`arXiv:2309.09589v1`).

## Main declarations

* `powCore`, `powParetoPDFReal`, `powParetoMeasure`, `normalizationConst_powCore`,
  `isProbabilityMeasure_powParetoMeasure`: power-law core kernel, density, measure, and
  normalization (Eqs. (5)–(6)).
* `piecewiseParetoLogLikelihood_powCore`, `powParetoAlphaHat1`, `powParetoAlphaHat2`,
  `powParetoBetaHatPlus`, `powParetoBetaHatMinus`, `powPareto_joint_interior_mle`: general
  `pow-Pareto` log-likelihood, partial derivatives, MLE estimators, and stationarity
  (Eqs. (7)–(17)).
* `normalizationConst_forcedPowCore`, `hasDerivAt_forcedPowParetoLogLikelihood_alpha`,
  `hasDeriv2At_forcedPowParetoLogLikelihood_alpha`, `forcedPowPareto_joint_stationarity_iff`:
  forced `pow-Pareto` ($\beta = \alpha$) normalization, concavity, and stationarity
  (Eqs. (18)–(24)).
* `integral_id_powParetoMeasure`, `integral_sq_powParetoMeasure`, `powParetoCDF`,
  `powParetoInvCDF`, `quantile_powParetoMeasure`: moments, CDF, inverse CDF, and quantile
  (Appendix C, Eqs. (56)–(59)).

## Source correspondence & errata

* `main.tex` lines 191–347 (Section 3.1) and 930–962 (Appendix C).
* Eqs. (6), (18): normalization denominators print $y$ instead of $x_{\min}$.
* Eq. (7) (line 217): prints $-\alpha$ instead of $-\beta$ on the core term
  (`powPareto_logL_literal_typo_counterexample`).
* Eqs. (16)–(17) (lines 275–284): sign flip in Eq. (16) propagating into Eq. (17)
  (`powPareto_joint_mle_erratum_counterexample`).
* Appendix C Eq. (56) (line 934): erroneous first moment
  (`powPareto_mean_appendixC_counterexample`).
-/

public section

open scoped ENNReal NNReal BigOperators Topology
open MeasureTheory Real Set Filter

namespace Papers.arxiv_2309_09589

/-! ### General `pow-Pareto` distribution (`Section 3.1.1`, Eqs. (5)–(6)) -/

/-- Power-law core kernel $\gamma(x, x_{\min}, \beta) = (x / x_{\min})^\beta$ (Eq. (5)). -/
noncomputable def powCore (x xm β : ℝ) : ℝ := (x / xm) ^ β

lemma powCore_def (x xm β : ℝ) : powCore x xm β = (x / xm) ^ β := by rw [powCore]

/-- Real-valued `pow-Pareto` probability density function (Eq. (5)). -/
noncomputable def powParetoPDFReal (α xm β x : ℝ) : ℝ :=
  piecewiseParetoPDFReal powCore α xm β x

lemma powParetoPDFReal_def (α xm β x : ℝ) :
    powParetoPDFReal α xm β x = piecewiseParetoPDFReal powCore α xm β x := by
  rw [powParetoPDFReal]

/-- Canonical `Measure ℝ` for the `pow-Pareto` distribution (Eq. (5)). -/
noncomputable def powParetoMeasure (α xm β : ℝ) : Measure ℝ :=
  piecewiseParetoMeasure powCore α xm β

lemma powParetoMeasure_def (α xm β : ℝ) :
    powParetoMeasure α xm β = piecewiseParetoMeasure powCore α xm β := by
  rw [powParetoMeasure]

private lemma powCore_eq_mul_rpow {x xm β : ℝ} (hx : 0 ≤ x) (hxm : 0 < xm) :
    powCore x xm β = xm ^ (-β) * x ^ β := by
  rw [powCore_def, div_rpow hx (le_of_lt hxm), rpow_neg (le_of_lt hxm), div_eq_mul_inv, mul_comm]

private lemma powCore_nonneg {x xm β : ℝ} (hx : 0 ≤ x) (hxm : 0 < xm) : 0 ≤ powCore x xm β := by
  rw [powCore_def]; exact rpow_nonneg (div_nonneg hx (le_of_lt hxm)) β

private lemma measurable_powCore {xm β : ℝ} : Measurable (fun x ↦ powCore x xm β) := by
  rw [show (fun x ↦ powCore x xm β) = fun x ↦ (x / xm) ^ β from funext fun x ↦ powCore_def x xm β]
  exact (measurable_id.div_const xm).pow_const β

private lemma pow_mul_powCore_eqOn {k : ℕ} {xm β : ℝ} (hxm : 0 < xm) :
    EqOn (fun x ↦ x ^ k * powCore x xm β)
      (fun x ↦ xm ^ (-β) * x ^ (β + (k : ℝ))) (Ioc 0 xm) := fun x hx ↦ by
  dsimp only
  rw [powCore_eq_mul_rpow (le_of_lt hx.1) hxm, ← rpow_natCast x k,
    mul_left_comm, ← rpow_add hx.1, add_comm (k : ℝ) β]

private lemma intervalIntegrable_pow_mul_powCore {k : ℕ} {xm β : ℝ} (hβ : -1 < β) (hxm : 0 < xm) :
    IntervalIntegrable (fun x ↦ x ^ k * powCore x xm β) volume 0 xm := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hxm)]
  have hβk : -1 < β + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hint : IntegrableOn (fun x ↦ xm ^ (-β) * x ^ (β + (k : ℝ))) (Ioc 0 xm) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hxm)).mp
      (intervalIntegral.intervalIntegrable_rpow' hβk)).const_mul (xm ^ (-β))
  exact hint.congr_fun (pow_mul_powCore_eqOn hxm).symm measurableSet_Ioc

private lemma integral_pow_mul_powCore {k : ℕ} {xm β : ℝ} (hβ : -1 < β) (hxm : 0 < xm) :
    ∫ x in (0 : ℝ)..xm, x ^ k * powCore x xm β = xm ^ (k + 1) / (β + (k : ℝ) + 1) := by
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [intervalIntegral.integral_of_le (le_of_lt hxm),
    setIntegral_congr_fun measurableSet_Ioc (pow_mul_powCore_eqOn hxm),
    ← intervalIntegral.integral_of_le (le_of_lt hxm), intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), zero_rpow (by linarith), sub_zero]
  have hpow : xm ^ (-β) * xm ^ (β + (k : ℝ) + 1) = xm ^ (k + 1) := by
    rw [← rpow_add hxm, ← rpow_natCast xm (k + 1)]; push_cast; ring_nf
  rw [← mul_div_assoc, hpow]

private lemma intervalIntegrable_powCore {xm β : ℝ} (hβ : -1 < β) (hxm : 0 < xm) :
    IntervalIntegrable (fun x ↦ powCore x xm β) volume 0 xm := by
  simpa using intervalIntegrable_pow_mul_powCore (k := 0) hβ hxm

private lemma powCore_den_eq {α xm β : ℝ} (hα : 1 < α) (hβ : -1 < β) (hxm : 0 < xm) :
    xm / (α - 1) + ∫ x in (0 : ℝ)..xm, powCore x xm β =
      (xm * (α + β)) / ((α - 1) * (β + 1)) := by
  have hint : ∫ x in (0 : ℝ)..xm, powCore x xm β = xm / (β + 1) := by
    simpa using integral_pow_mul_powCore (k := 0) hβ hxm
  rw [hint]; field_simp [show α - 1 ≠ 0 by linarith, show β + 1 ≠ 0 by linarith]; ring

/-- Normalization constant $C = \frac{(\alpha - 1)(\beta + 1)}{x_{\min}(\alpha + \beta)}$ for
the `pow-Pareto` distribution (Eq. (6), repairing $y \mapsto x_{\min}$). -/
theorem normalizationConst_powCore {α xm β : ℝ} (hα : 1 < α) (hβ : -1 < β) (hxm : 0 < xm) :
    normalizationConst powCore α xm β = ((α - 1) * (β + 1)) / (xm * (α + β)) := by
  rw [normalizationConst_def, powCore_den_eq hα hβ hxm, inv_div]

/-- Strict positivity of `normalizationConst powCore α xm β`. -/
theorem normalizationConst_powCore_pos {α xm β : ℝ} (hα : 1 < α) (hβ : -1 < β) (hxm : 0 < xm) :
    0 < normalizationConst powCore α xm β := by
  rw [normalizationConst_powCore hα hβ hxm]
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos hxm (by linarith))

/-- `powParetoMeasure α xm β` is a probability measure for $\alpha > 1$, $\beta > -1$,
$x_{\min} > 0$. -/
theorem isProbabilityMeasure_powParetoMeasure {α xm β : ℝ}
    (hα : 1 < α) (hβ : -1 < β) (hxm : 0 < xm) :
    IsProbabilityMeasure (powParetoMeasure α xm β) := by
  rw [powParetoMeasure_def]
  refine isProbabilityMeasure_piecewiseParetoMeasure hα hxm (intervalIntegrable_powCore hβ hxm)
    (fun x hx ↦ powCore_nonneg hx.1 hxm) ?_
  rw [powCore_den_eq hα hβ hxm]
  exact div_pos (mul_pos hxm (by linarith)) (mul_pos (by linarith) (by linarith))

/-! ### General `pow-Pareto` log-likelihood and MLE estimators (`Eqs. (7)–(17)`) -/

section PowerLawMLE

variable {ι : Type*} [Fintype ι]

/-- Closed-form `pow-Pareto` log-likelihood (Eq. (7), repairing line 217 $-\alpha \mapsto -\beta$ on
the core average). -/
theorem piecewiseParetoLogLikelihood_powCore {α xm β : ℝ} {x : ι → ℝ}
    (hα : 1 < α) (hβ : -1 < β) (hxm : 0 < xm) (hxS : ∀ i ∈ coreSet x xm, 0 < x i) :
    piecewiseParetoLogLikelihood powCore α xm β x =
      (Fintype.card ι : ℝ) * Real.log (((α - 1) * (β + 1)) / (xm * (α + β))) -
        α * ((tailSet x xm).card : ℝ) *
          sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x -
        β * ((coreSet x xm).card : ℝ) *
          sampleMean (coreSet x xm) (fun t ↦ Real.log (xm / t)) x := by
  classical
  rw [piecewiseParetoLogLikelihood_def, normalizationConst_powCore hα hβ hxm]
  have hcore : ((coreSet x xm).card : ℝ) *
      sampleMean (coreSet x xm) (fun t ↦ Real.log (powCore t xm β)) x =
      -(β * ((coreSet x xm).card : ℝ) *
        sampleMean (coreSet x xm) (fun t ↦ Real.log (xm / t)) x) := by
    by_cases hS : (coreSet x xm).Nonempty
    · rw [card_mul_sampleMean hS, mul_assoc β, card_mul_sampleMean hS, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hxi : 0 < x i := hxS i hi
      rw [powCore_def, Real.log_rpow (div_pos hxi hxm), Real.log_div (ne_of_gt hxi) (ne_of_gt hxm),
        Real.log_div (ne_of_gt hxm) (ne_of_gt hxi)]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hS; simp [hS]
  rw [hcore]; ring

/-- Counterexample showing the literal line-217 formula (with $-\alpha$ on the core term) disagrees
with `Real.log (piecewiseParetoLikelihood powCore ...)` at $\alpha = 2, \beta = 1, x_{\min} = 1$. -/
theorem powPareto_logL_literal_typo_counterexample
    {x : ι → ℝ} (hΛ : (tailSet x 1).Nonempty) (hS : (coreSet x 1).Nonempty)
    (hxS : ∀ i ∈ coreSet x 1, 0 < x i)
    (hmean : sampleMean (coreSet x 1) (fun t ↦ Real.log (1 / t)) x ≠ 0) :
    let α : ℝ := 2; let β : ℝ := 1; let xm : ℝ := 1
    let literalEq7 : ℝ :=
      (Fintype.card ι : ℝ) * Real.log (((α - 1) * (β + 1)) / (xm * (α + β))) -
        α * ((tailSet x xm).card : ℝ) *
          sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x -
        α * ((coreSet x xm).card : ℝ) *
          sampleMean (coreSet x xm) (fun t ↦ Real.log (xm / t)) x
    Real.log (piecewiseParetoLikelihood powCore α xm β x) ≠ literalEq7 := by
  intro α β xm literalEq7
  have hC := normalizationConst_powCore_pos (α := α) (xm := xm) (β := β)
    (by norm_num) (by norm_num) (by norm_num)
  have hγ : ∀ i ∈ coreSet x xm, 0 < powCore (x i) xm β := fun i hi ↦ by
    rw [powCore_def]; exact rpow_pos_of_pos (div_pos (hxS i hi) (by norm_num)) β
  rw [log_piecewiseParetoLikelihood_eq (by norm_num) hC hΛ hS hγ,
    piecewiseParetoLogLikelihood_powCore (by norm_num) (by norm_num) (by norm_num) hxS]
  intro heq
  have hdiff : ((coreSet x 1).card : ℝ) *
      sampleMean (coreSet x 1) (fun t ↦ Real.log (1 / t)) x = 0 := by
    dsimp only [α, β, xm, literalEq7] at heq; linarith
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)) hmean) hdiff

end PowerLawMLE

private lemma hasDerivAt_log_linear_ratio {c xm p q t0 : ℝ}
    (hc : 0 < c) (hxm : 0 < xm) (hp : 0 < t0 + p) (hq : 0 < t0 + q) :
    HasDerivAt (fun t ↦ Real.log ((c * (t + p)) / (xm * (t + q))))
      (1 / (t0 + p) - 1 / (t0 + q)) t0 := by
  have htp : ∀ᶠ t in 𝓝 t0, 0 < t + p :=
    ((continuousAt_id.add continuousAt_const).tendsto).eventually (eventually_gt_nhds hp)
  have htq : ∀ᶠ t in 𝓝 t0, 0 < t + q :=
    ((continuousAt_id.add continuousAt_const).tendsto).eventually (eventually_gt_nhds hq)
  have hev : (fun t ↦ Real.log ((c * (t + p)) / (xm * (t + q)))) =ᶠ[𝓝 t0]
      (fun t ↦ Real.log (c / xm) + Real.log (t + p) - Real.log (t + q)) := by
    filter_upwards [htp, htq] with t htp' htq'
    rw [show (c * (t + p)) / (xm * (t + q)) = ((c / xm) * (t + p)) / (t + q) by
        field_simp [ne_of_gt hxm, ne_of_gt htq'],
      Real.log_div (ne_of_gt (mul_pos (div_pos hc hxm) htp')) (ne_of_gt htq'),
      Real.log_mul (ne_of_gt (div_pos hc hxm)) (ne_of_gt htp')]
  have h1 : HasDerivAt (fun t ↦ t + p) 1 t0 := (hasDerivAt_id t0).add_const p
  have h2 : HasDerivAt (fun t ↦ t + q) 1 t0 := (hasDerivAt_id t0).add_const q
  have hd := ((hasDerivAt_const t0 (Real.log (c / xm))).add (h1.log (ne_of_gt hp))).sub
    (h2.log (ne_of_gt hq))
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_; ring

/-- Partial derivative $\partial \ln \mathcal{L} / \partial \alpha$ for the general `pow-Pareto`
log-likelihood (Eq. (8)). -/
theorem hasDerivAt_powParetoLogLikelihood_alpha
    {n nΛ nS LΛ LS α xm β : ℝ} (hα : 1 < α) (hβ : -1 < β) (hxm : 0 < xm) :
    HasDerivAt
      (fun a ↦ n * Real.log (((a - 1) * (β + 1)) / (xm * (a + β))) - a * nΛ * LΛ - β * nS * LS)
      (((β + 1) * n) / ((α - 1) * (α + β)) - nΛ * LΛ) α := by
  have hr : HasDerivAt (fun a ↦ Real.log (((β + 1) * (a + (-1))) / (xm * (a + β))))
      (1 / (α + -1) - 1 / (α + β)) α :=
    hasDerivAt_log_linear_ratio (by linarith) hxm (by linarith) (by linarith)
  have hfn : (fun a ↦ Real.log (((β + 1) * (a + (-1))) / (xm * (a + β)))) =
      fun a ↦ Real.log (((a - 1) * (β + 1)) / (xm * (a + β))) := by
    ext a; simp only [sub_eq_add_neg, mul_comm (β + 1)]
  rw [hfn] at hr
  have hd := ((hr.const_mul n).sub (((hasDerivAt_id α).mul_const nΛ).mul_const LΛ)).sub_const
    (β * nS * LS)
  refine hd.congr_deriv ?_
  have h1 : α + -1 = α - 1 := by ring
  rw [h1]
  field_simp [show α - 1 ≠ 0 by linarith, show α + β ≠ 0 by linarith]; ring

/-- Fixed-$(\beta, x_{\min})$ maximum-likelihood estimator $\hat\alpha$ for the general
`pow-Pareto` distribution (Eq. (9)). -/
noncomputable def powParetoAlphaHat1 (n nΛ LΛ β : ℝ) : ℝ :=
  (1 / 2) * (1 - β + (1 + β) * Real.sqrt (1 + (4 * n) / ((β + 1) * nΛ * LΛ)))

lemma powParetoAlphaHat1_def (n nΛ LΛ β : ℝ) :
    powParetoAlphaHat1 n nΛ LΛ β =
      (1 / 2) * (1 - β + (1 + β) * Real.sqrt (1 + (4 * n) / ((β + 1) * nΛ * LΛ))) := by
  rw [powParetoAlphaHat1]

/-- Conjugate root $\hat\alpha_-$ of Eq. (8) for fixed $(\beta, x_{\min})$, satisfying
$\hat\alpha_- < 1$ (line 232). -/
noncomputable def powParetoAlphaHat1Minus (n nΛ LΛ β : ℝ) : ℝ :=
  (1 / 2) * (1 - β - (1 + β) * Real.sqrt (1 + (4 * n) / ((β + 1) * nΛ * LΛ)))

lemma powParetoAlphaHat1Minus_def (n nΛ LΛ β : ℝ) :
    powParetoAlphaHat1Minus n nΛ LΛ β =
      (1 / 2) * (1 - β - (1 + β) * Real.sqrt (1 + (4 * n) / ((β + 1) * nΛ * LΛ))) := by
  rw [powParetoAlphaHat1Minus]

private lemma one_add_beta_lt_mul_sqrt {n nΛ LΛ β : ℝ}
    (hn : 0 < n) (hnΛ : 0 < nΛ) (hLΛ : 0 < LΛ) (hβ : -1 < β) :
    (1 + β) * 1 < (1 + β) * Real.sqrt (1 + (4 * n) / ((β + 1) * nΛ * LΛ)) := by
  have hpos : 0 < (4 * n) / ((β + 1) * nΛ * LΛ) :=
    div_pos (by linarith) (mul_pos (mul_pos (by linarith) hnΛ) hLΛ)
  exact mul_lt_mul_of_pos_left (Real.lt_sqrt_of_sq_lt (by linarith)) (by linarith)

/-- The positive-branch estimator `powParetoAlphaHat1` strictly exceeds $1$. -/
theorem one_lt_powParetoAlphaHat1 {n nΛ LΛ β : ℝ}
    (hn : 0 < n) (hnΛ : 0 < nΛ) (hLΛ : 0 < LΛ) (hβ : -1 < β) :
    1 < powParetoAlphaHat1 n nΛ LΛ β := by
  rw [powParetoAlphaHat1_def]; linarith [one_add_beta_lt_mul_sqrt hn hnΛ hLΛ hβ]

/-- The conjugate root `powParetoAlphaHat1Minus` satisfies $\hat\alpha_- < 1$ (line 232). -/
theorem powParetoAlphaHat1Minus_lt_one {n nΛ LΛ β : ℝ}
    (hn : 0 < n) (hnΛ : 0 < nΛ) (hLΛ : 0 < LΛ) (hβ : -1 < β) :
    powParetoAlphaHat1Minus n nΛ LΛ β < 1 := by
  rw [powParetoAlphaHat1Minus_def]; linarith [one_add_beta_lt_mul_sqrt hn hnΛ hLΛ hβ]

/-- On $(1, \infty)$, $\alpha$ solves $\partial_\alpha \ln \mathcal{L} = 0$ if and only if
$\alpha = \text{powParetoAlphaHat1}(n, n_\Lambda, L_\Lambda, \beta)$ (Eq. (9)). -/
theorem powPareto_dLda_eq_zero_iff {n nΛ LΛ β α : ℝ}
    (hn : 0 < n) (hnΛ : 0 < nΛ) (hLΛ : 0 < LΛ) (hβ : -1 < β) (hα : 1 < α) :
    ((β + 1) * n) / ((α - 1) * (α + β)) - nΛ * LΛ = 0 ↔
      α = powParetoAlphaHat1 n nΛ LΛ β := by
  set D : ℝ := 1 + (4 * n) / ((β + 1) * nΛ * LΛ)
  have hD : 0 ≤ D := by
    have hpos : 0 < (4 * n) / ((β + 1) * nΛ * LΛ) :=
      div_pos (by linarith) (mul_pos (mul_pos (by linarith) hnΛ) hLΛ)
    dsimp only [D]; linarith
  have hden : (α - 1) * (α + β) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  have hminus := powParetoAlphaHat1Minus_lt_one hn hnΛ hLΛ hβ
  have hprod : (α - powParetoAlphaHat1 n nΛ LΛ β) * (α - powParetoAlphaHat1Minus n nΛ LΛ β) =
      (α - 1) * (α + β) - ((β + 1) * n) / (nΛ * LΛ) := by
    rw [powParetoAlphaHat1_def, powParetoAlphaHat1Minus_def]
    calc (α - 1 / 2 * (1 - β + (1 + β) * Real.sqrt D)) *
          (α - 1 / 2 * (1 - β - (1 + β) * Real.sqrt D))
        = (α - 1 / 2 * (1 - β)) ^ 2 - (1 / 4) * (1 + β) ^ 2 * Real.sqrt D ^ 2 := by ring
      _ = (α - 1 / 2 * (1 - β)) ^ 2 - (1 / 4) * (1 + β) ^ 2 * D := by rw [Real.sq_sqrt hD]
      _ = (α - 1) * (α + β) - ((β + 1) * n) / (nΛ * LΛ) := by
          dsimp only [D]; field_simp [show β + 1 ≠ 0 by linarith, ne_of_gt hnΛ, ne_of_gt hLΛ]
          ring
  constructor
  · intro heq; rw [sub_eq_zero, div_eq_iff hden] at heq
    have hq : (α - powParetoAlphaHat1 n nΛ LΛ β) * (α - powParetoAlphaHat1Minus n nΛ LΛ β) = 0 := by
      rw [hprod]; field_simp [ne_of_gt hnΛ, ne_of_gt hLΛ]; linarith
    rcases mul_eq_zero.mp hq with h1 | h2 <;> linarith
  · intro heq
    have hq : (α - 1) * (α + β) = ((β + 1) * n) / (nΛ * LΛ) :=
      sub_eq_zero.mp (by rw [← hprod, heq, sub_self, zero_mul])
    rw [sub_eq_zero, div_eq_iff hden, hq]; field_simp [ne_of_gt hnΛ, ne_of_gt hLΛ]

/-- Partial derivative $\partial \ln \mathcal{L} / \partial \beta$ for the general `pow-Pareto`
log-likelihood (Eq. (10)). -/
theorem hasDerivAt_powParetoLogLikelihood_beta
    {n nΛ nS LΛ LS α xm β : ℝ} (hα : 1 < α) (hβ : -1 < β) (hxm : 0 < xm) :
    HasDerivAt
      (fun b ↦ n * Real.log (((α - 1) * (b + 1)) / (xm * (α + b))) - α * nΛ * LΛ - b * nS * LS)
      (((α - 1) * n) / ((β + 1) * (α + β)) - nS * LS) β := by
  have hr : HasDerivAt (fun b ↦ Real.log (((α - 1) * (b + 1)) / (xm * (b + α))))
      (1 / (β + 1) - 1 / (β + α)) β :=
    hasDerivAt_log_linear_ratio (by linarith) hxm (by linarith) (by linarith)
  have hfn : (fun b ↦ Real.log (((α - 1) * (b + 1)) / (xm * (b + α)))) =
      fun b ↦ Real.log (((α - 1) * (b + 1)) / (xm * (α + b))) := by
    ext b; simp only [add_comm b α]
  rw [hfn] at hr
  have hd := ((hr.const_mul n).sub_const (α * nΛ * LΛ)).sub
    (((hasDerivAt_id β).mul_const nS).mul_const LS)
  refine hd.congr_deriv ?_
  rw [show β + α = α + β by ring]
  field_simp [show β + 1 ≠ 0 by linarith, show α + β ≠ 0 by linarith]; ring

/-- Second relation $\hat\alpha(\beta)$ from $\partial_\beta \ln \mathcal{L} = 0$ (Eq. (11)). -/
noncomputable def powParetoAlphaHat2 (n nS LS β : ℝ) : ℝ :=
  (n + β * (β + 1) * nS * LS) / (n - (β + 1) * nS * LS)

lemma powParetoAlphaHat2_def (n nS LS β : ℝ) :
    powParetoAlphaHat2 n nS LS β =
      (n + β * (β + 1) * nS * LS) / (n - (β + 1) * nS * LS) := by rw [powParetoAlphaHat2]

/-- Equivalence between $\partial_\beta \ln \mathcal{L} = 0$ and $\alpha =
\text{powParetoAlphaHat2}$ when $n - (\beta + 1) n_S L_S \ne 0$ (Eq. (11)). -/
theorem powPareto_dLdb_eq_zero_iff {n nS LS β α : ℝ}
    (hα : 1 < α) (hβ : -1 < β) (hden : n - (β + 1) * nS * LS ≠ 0) :
    ((α - 1) * n) / ((β + 1) * (α + β)) - nS * LS = 0 ↔
      α = powParetoAlphaHat2 n nS LS β := by
  rw [powParetoAlphaHat2_def]
  have hden1 : (β + 1) * (α + β) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  constructor
  · intro h; rw [sub_eq_zero, div_eq_iff hden1] at h; rw [eq_div_iff hden]; linarith
  · intro h; rw [eq_div_iff hden] at h; rw [sub_eq_zero, div_eq_iff hden1]; linarith

/-- Positive-branch simultaneous $(\alpha, \beta)$ estimator $\hat\beta_+$ (Eq. (12)). -/
noncomputable def powParetoBetaHatPlus (n nΛ nS LΛ LS : ℝ) : ℝ :=
  -1 + n / (nS * LS + Real.sqrt (nΛ * nS * LS * LΛ))

lemma powParetoBetaHatPlus_def (n nΛ nS LΛ LS : ℝ) :
    powParetoBetaHatPlus n nΛ nS LΛ LS =
      -1 + n / (nS * LS + Real.sqrt (nΛ * nS * LS * LΛ)) := by rw [powParetoBetaHatPlus]

/-- Negative-branch simultaneous $(\alpha, \beta)$ estimator $\hat\beta_-$ (Eq. (13)). -/
noncomputable def powParetoBetaHatMinus (n nΛ nS LΛ LS : ℝ) : ℝ :=
  -1 + n / (nS * LS - Real.sqrt (nΛ * nS * LS * LΛ))

lemma powParetoBetaHatMinus_def (n nΛ nS LΛ LS : ℝ) :
    powParetoBetaHatMinus n nΛ nS LΛ LS =
      -1 + n / (nS * LS - Real.sqrt (nΛ * nS * LS * LΛ)) := by rw [powParetoBetaHatMinus]

/-- The positive-branch estimator $\hat\beta_+$ lies in $(-1, \infty)$ for positive counts and
log-means. -/
theorem neg_one_lt_powParetoBetaHatPlus {n nΛ nS LΛ LS : ℝ}
    (hn : 0 < n) (hnΛ : 0 < nΛ) (hnS : 0 < nS) (hLΛ : 0 < LΛ) (hLS : 0 < LS) :
    -1 < powParetoBetaHatPlus n nΛ nS LΛ LS := by
  rw [powParetoBetaHatPlus_def]
  have hden := add_pos (mul_pos hnS hLS)
    (Real.sqrt_pos.mpr (mul_pos (mul_pos (mul_pos hnΛ hnS) hLS) hLΛ))
  linarith [div_pos hn hden]

/-- Joint interior stationarity of $(\hat\alpha, \hat\beta_+)$ solving Eqs. (8), (10), (11), and
(12). -/
theorem powPareto_simultaneous_stationarity {n nΛ nS LΛ LS : ℝ}
    (hnΛ : 0 < nΛ) (hnS : 0 < nS) (hLΛ : 0 < LΛ) (hLS : 0 < LS) (hn : n = nΛ + nS) :
    let βh := powParetoBetaHatPlus n nΛ nS LΛ LS
    let αh := powParetoAlphaHat1 n nΛ LΛ βh
    1 < αh ∧ -1 < βh ∧ αh = powParetoAlphaHat2 n nS LS βh ∧
      ((βh + 1) * n) / ((αh - 1) * (αh + βh)) - nΛ * LΛ = 0 ∧
      ((αh - 1) * n) / ((βh + 1) * (αh + βh)) - nS * LS = 0 := by
  intro βh αh
  have hnpos : 0 < n := by linarith
  have hβ := neg_one_lt_powParetoBetaHatPlus hnpos hnΛ hnS hLΛ hLS
  have hα := one_lt_powParetoAlphaHat1 hnpos hnΛ hLΛ hβ
  have hdLda := (powPareto_dLda_eq_zero_iff hnpos hnΛ hLΛ hβ hα).mpr rfl
  set u := nΛ * LΛ; set v := nS * LS; set r := Real.sqrt (u * v)
  have hu : 0 < u := mul_pos hnΛ hLΛ; have hv : 0 < v := mul_pos hnS hLS
  have hr : 0 < r := Real.sqrt_pos.mpr (mul_pos hu hv)
  have hr_sq : r ^ 2 = u * v := Real.sq_sqrt (le_of_lt (mul_pos hu hv))
  have hvr : v + r ≠ 0 := ne_of_gt (add_pos hv hr)
  have hr_ne := ne_of_gt hr; have hv_ne := ne_of_gt hv; have hn_ne := ne_of_gt hnpos
  have hβ1 : βh + 1 = n / (v + r) := by
    dsimp only [βh]
    rw [powParetoBetaHatPlus_def, show nΛ * nS * LS * LΛ = u * v by dsimp only [u, v]; ring]
    dsimp only [v, r]; ring
  set αcand := 1 + (v * n) / (r * (v + r))
  have hαcand_gt : 1 < αcand := by
    dsimp only [αcand]; linarith [div_pos (mul_pos hv hnpos) (mul_pos hr (add_pos hv hr))]
  have hαcand_sub : αcand - 1 = (v * n) / (r * (v + r)) := by dsimp only [αcand]; ring
  have hαcand_add : αcand + βh = n / r := by
    rw [show αcand + βh = (αcand - 1) + (βh + 1) by ring, hαcand_sub, hβ1]; field_simp [hr_ne, hvr]
  have hα_eq : αh = αcand := by
    refine ((powPareto_dLda_eq_zero_iff hnpos hnΛ hLΛ hβ hαcand_gt).mp ?_).symm
    rw [hβ1, hαcand_sub, hαcand_add, show nΛ * LΛ = u from rfl,
      show (n / (v + r) * n) / ((v * n) / (r * (v + r)) * (n / r)) = r ^ 2 / v by
        field_simp [hvr, hr_ne, hv_ne, hn_ne], hr_sq, mul_div_cancel_right₀ _ hv_ne, sub_self]
  have hdLdb : ((αh - 1) * n) / ((βh + 1) * (αh + βh)) - nS * LS = 0 := by
    rw [hα_eq, hαcand_sub, hβ1, hαcand_add, show nS * LS = v from rfl,
      show ((v * n) / (r * (v + r)) * n) / (n / (v + r) * (n / r)) = v by
        field_simp [hvr, hr_ne, hn_ne], sub_self]
  have hden2 : n - (βh + 1) * nS * LS ≠ 0 := by
    rw [mul_assoc, show nS * LS = v from rfl, hβ1,
      show n - n / (v + r) * v = (n * r) / (v + r) by field_simp [hvr]; ring]
    exact ne_of_gt (div_pos (mul_pos hnpos hr) (add_pos hv hr))
  exact ⟨hα, hβ, (powPareto_dLdb_eq_zero_iff hα hβ hden2).mp hdLdb, hdLda, hdLdb⟩

/-! ### Varying $x_{\min}$ on constant-$(\Lambda, S)$ intervals (`Eqs. (14)–(17)`) -/

section PowerLawVaryingXm

variable {ι : Type*} [Fintype ι]

/-- Derivative $\partial \ln \mathcal{L} / \partial x_{\min} = -\frac{n - \alpha n_\Lambda +
\beta n_S}{x_{\min}}$ on an interval $(a, b)$ where $(\Lambda, S)$ is constant (Eq. (14)). -/
theorem hasDerivAt_piecewiseParetoLogLikelihood_powCore_xm
    {x : ι → ℝ} {a b xm α β : ℝ} (hα : 1 < α) (hβ : -1 < β) (ha : 0 < a)
    (hcover : ∀ i, x i ≤ a ∨ b ≤ x i) (hxm_mem : xm ∈ Ioo a b)
    (hxS : ∀ i ∈ coreSet x xm, 0 < x i) :
    HasDerivAt (fun y ↦ piecewiseParetoLogLikelihood powCore α y β x)
      (-((Fintype.card ι : ℝ) - α * ((tailSet x xm).card : ℝ) +
        β * ((coreSet x xm).card : ℝ)) / xm) xm := by
  classical
  have hxm : 0 < xm := lt_trans ha hxm_mem.1
  let c0 := (Fintype.card ι : ℝ) * Real.log (((α - 1) * (β + 1)) / (α + β)) -
    α * ((tailSet x xm).card : ℝ) * sampleMean (tailSet x xm) Real.log x +
    β * ((coreSet x xm).card : ℝ) * sampleMean (coreSet x xm) Real.log x
  have hev : (fun y ↦ piecewiseParetoLogLikelihood powCore α y β x) =ᶠ[𝓝 xm]
      (fun y ↦ c0 - ((Fintype.card ι : ℝ) - α * ((tailSet x xm).card : ℝ) +
        β * ((coreSet x xm).card : ℝ)) * Real.log y) := by
    filter_upwards [Ioo_mem_nhds hxm_mem.1 hxm_mem.2] with y hy
    have hy0 : 0 < y := lt_trans ha hy.1
    have htail : tailSet x y = tailSet x xm :=
      (tailSet_eq_of_mem_Ico hcover (le_of_lt hy.1) hy.2).trans
        (tailSet_eq_of_mem_Ico hcover (le_of_lt hxm_mem.1) hxm_mem.2).symm
    have hcore : coreSet x y = coreSet x xm :=
      (coreSet_eq_of_mem_Ico hcover (le_of_lt hy.1) hy.2).trans
        (coreSet_eq_of_mem_Ico hcover (le_of_lt hxm_mem.1) hxm_mem.2).symm
    rw [piecewiseParetoLogLikelihood_powCore hα hβ hy0 fun i hi ↦ hxS i (hcore ▸ hi), htail, hcore]
    have htermΛ : ((tailSet x xm).card : ℝ) *
        sampleMean (tailSet x xm) (fun t ↦ Real.log (t / y)) x =
        ((tailSet x xm).card : ℝ) * (sampleMean (tailSet x xm) Real.log x - Real.log y) := by
      by_cases hΛ : (tailSet x xm).Nonempty
      · rw [← htail, sampleMean_log_div_eq_sub_log (by rwa [htail]) hy0, htail]
      · rw [Finset.not_nonempty_iff_eq_empty] at hΛ; simp [hΛ]
    have htermS : ((coreSet x xm).card : ℝ) *
        sampleMean (coreSet x xm) (fun t ↦ Real.log (y / t)) x =
        ((coreSet x xm).card : ℝ) * (Real.log y - sampleMean (coreSet x xm) Real.log x) := by
      by_cases hS : (coreSet x xm).Nonempty
      · rw [card_mul_sampleMean hS _ x, mul_sub, card_mul_sampleMean hS Real.log x,
          ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ Real.log_div (ne_of_gt hy0) (ne_of_gt (hxS i hi))
      · rw [Finset.not_nonempty_iff_eq_empty] at hS; simp [hS]
    have hp1 : 0 < ((α - 1) * (β + 1)) / (α + β) :=
      div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hconst : Real.log (((α - 1) * (β + 1)) / (y * (α + β))) =
        Real.log (((α - 1) * (β + 1)) / (α + β)) - Real.log y := by
      rw [show ((α - 1) * (β + 1)) / (y * (α + β)) = (((α - 1) * (β + 1)) / (α + β)) / y by
          field_simp [ne_of_gt hy0, show α + β ≠ 0 by linarith],
        Real.log_div (ne_of_gt hp1) (ne_of_gt hy0)]
    dsimp only [c0]; rw [hconst, mul_assoc α, htermΛ, mul_assoc β, htermS]; ring
  have hd := (hasDerivAt_const xm c0).sub ((Real.hasDerivAt_log (ne_of_gt hxm)).const_mul
    ((Fintype.card ι : ℝ) - α * ((tailSet x xm).card : ℝ) + β * ((coreSet x xm).card : ℝ)))
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_; ring

end PowerLawVaryingXm

/-- Equivalence for the varying-$x_{\min}$ stationarity equation $\partial_{x_{\min}} \ln
\mathcal{L} = 0$ (Eq. (15)). -/
theorem powPareto_dLdxm_eq_zero_iff {n nΛ nS xm α β : ℝ}
    (hxm : xm ≠ 0) (hnΛ : nΛ ≠ 0) (hn : n = nΛ + nS) :
    -(n - α * nΛ + β * nS) / xm = 0 ↔ α = (n * (β + 1) - β * nΛ) / nΛ := by
  rw [neg_div, neg_eq_zero, div_eq_iff hxm, zero_mul, eq_div_iff hnΛ, hn,
    show (nΛ + nS) * (β + 1) - β * nΛ = nΛ + nS + β * nS by ring]
  constructor <;> intro h <;> linarith

/-- Repaired Eq. (16): $\ln \hat x_{\min} = \langle \ln x \rangle_\Lambda -
\frac{n_\Lambda}{(\beta + 1)(n - n_\Lambda)}$ (the paper printed $+$ in place of $-$). -/
theorem powPareto_dLda_log_xm_iff {n nΛ nS meanLnXΛ logXm β : ℝ}
    (hβ : -1 < β) (hnΛ : nΛ ≠ 0) (hnS : nS ≠ 0) (hn : n = nΛ + nS) (hn_ne : n ≠ 0) :
    let α := (n * (β + 1) - β * nΛ) / nΛ
    ((β + 1) * n) / ((α - 1) * (α + β)) - nΛ * (meanLnXΛ - logXm) = 0 ↔
      logXm = meanLnXΛ - nΛ / ((β + 1) * (n - nΛ)) := by
  intro α
  have hnnΛ : n - nΛ = nS := by linarith
  have hterm : ((β + 1) * n) / ((α - 1) * (α + β)) = nΛ ^ 2 / ((β + 1) * (n - nΛ)) := by
    have h1 : α - 1 = ((β + 1) * nS) / nΛ := by dsimp only [α]; rw [hn]; field_simp [hnΛ]; ring
    have h2 : α + β = (n * (β + 1)) / nΛ := by dsimp only [α]; field_simp [hnΛ]; ring
    rw [h1, h2, hnnΛ]; field_simp [show β + 1 ≠ 0 by linarith, hnΛ, hnS, hn_ne]
  rw [hterm, hnnΛ, sub_eq_zero]
  constructor
  · intro heq; linarith [mul_left_cancel₀ hnΛ (by rw [← heq]; ring :
      nΛ * (nΛ / ((β + 1) * nS)) = nΛ * (meanLnXΛ - logXm))]
  · intro heq; rw [show meanLnXΛ - logXm = nΛ / ((β + 1) * nS) by linarith]; ring

section PowerLawJointMLE

variable {ι : Type*} [Fintype ι]

private lemma sampleMean_log_core_lt_tail {x : ι → ℝ} {xm : ℝ}
    (hxm : 0 < xm) (hΛ : (tailSet x xm).Nonempty) (hS : (coreSet x xm).Nonempty)
    (hxΛ : ∀ i ∈ tailSet x xm, xm < x i) (hxS : ∀ i ∈ coreSet x xm, 0 < x i ∧ x i ≤ xm) :
    sampleMean (coreSet x xm) Real.log x < sampleMean (tailSet x xm) Real.log x := by
  classical
  have hltΛ : Real.log xm < sampleMean (tailSet x xm) Real.log x := by
    rw [sampleMean_def, lt_div_iff₀ (Nat.cast_pos.mpr hΛ.card_pos), mul_comm,
      ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_lt_sum_of_nonempty hΛ fun i hi ↦ Real.log_lt_log hxm (hxΛ i hi)
  have hleS : sampleMean (coreSet x xm) Real.log x ≤ Real.log xm := by
    rw [sampleMean_def, div_le_iff₀ (Nat.cast_pos.mpr hS.card_pos), mul_comm,
      ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi ↦ Real.log_le_log (hxS i hi).1 (hxS i hi).2
  exact lt_of_le_of_lt hleS hltΛ

/-- Joint interior stationarity of $(\hat\alpha, \ln \hat x_{\min}, \hat\beta)$ on a
constant-$(\Lambda, S)$ interval (repairing Eqs. (16)–(17)). -/
theorem powPareto_joint_interior_mle {x : ι → ℝ} {xm : ℝ}
    (hxm : 0 < xm) (hΛ : (tailSet x xm).Nonempty) (hS : (coreSet x xm).Nonempty)
    (hxΛ : ∀ i ∈ tailSet x xm, xm < x i) (hxS : ∀ i ∈ coreSet x xm, 0 < x i ∧ x i ≤ xm) :
    let n : ℝ := (Fintype.card ι : ℝ)
    let nΛ : ℝ := ((tailSet x xm).card : ℝ)
    let nS : ℝ := ((coreSet x xm).card : ℝ)
    let meanLnXΛ : ℝ := sampleMean (tailSet x xm) Real.log x
    let meanLnXS : ℝ := sampleMean (coreSet x xm) Real.log x
    let Δ := meanLnXΛ - meanLnXS
    let βh := -1 + n / (nS * Δ)
    let αh := (n * (βh + 1) - βh * nΛ) / nΛ
    let logXmh := meanLnXΛ - nΛ / ((βh + 1) * (n - nΛ))
    meanLnXS < meanLnXΛ ∧ 1 < αh ∧ -1 < βh ∧ -(n - αh * nΛ + βh * nS) / xm = 0 ∧
      ((βh + 1) * n) / ((αh - 1) * (αh + βh)) - nΛ * (meanLnXΛ - logXmh) = 0 ∧
      ((αh - 1) * n) / ((βh + 1) * (αh + βh)) - nS * (logXmh - meanLnXS) = 0 := by
  classical
  intro n nΛ nS meanLnXΛ meanLnXS Δ βh αh logXmh
  have hnΛ : 0 < nΛ := Nat.cast_pos.mpr hΛ.card_pos
  have hnS : 0 < nS := Nat.cast_pos.mpr hS.card_pos
  have hn : n = nΛ + nS := by
    dsimp only [n, nΛ, nS]
    exact_mod_cast (card_coreSet_add_card_tailSet x xm).symm.trans (add_comm _ _)
  have hmean := sampleMean_log_core_lt_tail hxm hΛ hS hxΛ hxS
  have hnpos : 0 < n := by linarith
  have hΔ : 0 < Δ := sub_pos.mpr hmean
  have hβ : -1 < βh := by have := div_pos hnpos (mul_pos hnS hΔ); dsimp only [βh]; linarith
  have hβ1 : βh + 1 = n / (nS * Δ) := by dsimp only [βh]; ring
  have hα_sub : αh - 1 = n / (nΛ * Δ) := by
    dsimp only [αh, βh]; rw [hn]; field_simp [ne_of_gt hnΛ, ne_of_gt hnS, ne_of_gt hΔ]; ring
  have hα : 1 < αh := by have := div_pos hnpos (mul_pos hnΛ hΔ); linarith
  have hα_add : αh + βh = n ^ 2 / (nΛ * nS * Δ) := by
    rw [show αh + βh = (αh - 1) + (βh + 1) by ring, hα_sub, hβ1, hn]
    field_simp [ne_of_gt hnΛ, ne_of_gt hnS, ne_of_gt hΔ]; ring
  have hlog_diff : logXmh - meanLnXS = (nS * Δ) / n := by
    dsimp only [logXmh]; rw [show n - nΛ = nS by linarith, hβ1,
      show meanLnXΛ - nΛ / (n / (nS * Δ) * nS) - meanLnXS =
        Δ - nΛ / (n / (nS * Δ) * nS) by dsimp only [Δ]; ring, hn]
    field_simp [ne_of_gt hnΛ, ne_of_gt hnS, ne_of_gt hΔ, show nΛ + nS ≠ 0 by linarith]; ring
  have hd_β : ((αh - 1) * n) / ((βh + 1) * (αh + βh)) - nS * (logXmh - meanLnXS) = 0 := by
    rw [hα_sub, hβ1, hα_add, hlog_diff]
    field_simp [ne_of_gt hnΛ, ne_of_gt hnS, ne_of_gt hΔ, ne_of_gt hnpos]; ring
  exact ⟨hmean, hα, hβ, (powPareto_dLdxm_eq_zero_iff (ne_of_gt hxm) (ne_of_gt hnΛ) hn).mpr rfl,
    (powPareto_dLda_log_xm_iff hβ (ne_of_gt hnΛ) (ne_of_gt hnS) hn (ne_of_gt hnpos)).mpr rfl, hd_β⟩

/-- Algebraic sign check stated on line 284 of `main.tex` for the paper's Eq. (17) expression. -/
theorem powPareto_eq17_beta_gt_neg_one_iff {x : ι → ℝ} {xm : ℝ}
    (hxm : 0 < xm) (hΛ : (tailSet x xm).Nonempty) (hS : (coreSet x xm).Nonempty)
    (hxΛ : ∀ i ∈ tailSet x xm, xm < x i) (hxS : ∀ i ∈ coreSet x xm, 0 < x i ∧ x i ≤ xm) :
    -1 < -1 + (((tailSet x xm).card : ℝ) - ((coreSet x xm).card : ℝ)) /
        (((coreSet x xm).card : ℝ) *
          (sampleMean (coreSet x xm) Real.log x - sampleMean (tailSet x xm) Real.log x)) ↔
      ((tailSet x xm).card : ℝ) < ((coreSet x xm).card : ℝ) := by
  classical
  have hden := mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hS.card_pos)
    (sub_neg.mpr (sampleMean_log_core_lt_tail hxm hΛ hS hxΛ hxS))
  rw [lt_add_iff_pos_right, div_pos_iff]
  exact ⟨fun h ↦ by rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith,
    fun h ↦ Or.inr ⟨by linarith, hden⟩⟩

end PowerLawJointMLE

/-- Counterexample demonstrating the sign error in Eqs. (16)–(17) (lines 275–284): at
$n_\Lambda = 1, n_S = 2, n = 3, \langle \ln x \rangle_\Lambda = 1, \langle \ln x \rangle_S = 0$,
the paper's Eqs. (15)–(17) violate $\partial_\alpha \ln \mathcal{L} = 0$ ($2 \ne 0$). -/
theorem powPareto_joint_mle_erratum_counterexample :
    let nΛ : ℝ := 1; let nS : ℝ := 2; let n : ℝ := 3
    let meanLnXΛ : ℝ := 1; let meanLnXS : ℝ := 0
    let βpaper := -1 + (nΛ - nS) / (nS * (meanLnXS - meanLnXΛ))
    let αpaper := (n * (βpaper + 1) - βpaper * nΛ) / nΛ
    let logXmPaper := nΛ / ((βpaper + 1) * (n - nΛ)) + meanLnXΛ
    ((βpaper + 1) * n) / ((αpaper - 1) * (αpaper + βpaper)) - nΛ * (meanLnXΛ - logXmPaper) ≠ 0 := by
  dsimp only; norm_num

/-! ### Forced `pow-Pareto` ($\beta = \alpha$, `Section 3.1.2`, Eqs. (18)–(24)) -/

/-- Normalization constant $C = \frac{\alpha^2 - 1}{2 x_{\min} \alpha}$ for the forced
`pow-Pareto` distribution (Eq. (18), repairing $y \mapsto x_{\min}$). -/
theorem normalizationConst_forcedPowCore {α xm : ℝ} (hα : 1 < α) (hxm : 0 < xm) :
    normalizationConst powCore α xm α = (α ^ 2 - 1) / (2 * xm * α) := by
  rw [normalizationConst_powCore hα (by linarith) hxm]; ring

section ForcedPowerLawMLE

variable {ι : Type*} [Fintype ι]

/-- Closed-form log-likelihood for the forced `pow-Pareto` distribution (Eq. (19)). -/
theorem piecewiseParetoLogLikelihood_forcedPowCore {α xm : ℝ} {x : ι → ℝ}
    (hα : 1 < α) (hxm : 0 < xm) (hxS : ∀ i ∈ coreSet x xm, 0 < x i) :
    piecewiseParetoLogLikelihood powCore α xm α x =
      (Fintype.card ι : ℝ) * Real.log ((α ^ 2 - 1) / (2 * xm * α)) -
        α * ((tailSet x xm).card : ℝ) *
          sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x -
        α * ((coreSet x xm).card : ℝ) *
          sampleMean (coreSet x xm) (fun t ↦ Real.log (xm / t)) x := by
  rw [piecewiseParetoLogLikelihood_powCore hα (by linarith) hxm hxS,
    show ((α - 1) * (α + 1)) / (xm * (α + α)) = (α ^ 2 - 1) / (2 * xm * α) by ring]

/-- Derivative $\partial \ln \mathcal{L} / \partial x_{\min} = -\frac{n - \alpha n_\Lambda +
\alpha n_S}{x_{\min}}$ on an interval $(a, b)$ where $(\Lambda, S)$ is constant (Eq. (22)). -/
theorem hasDerivAt_piecewiseParetoLogLikelihood_forcedPowCore_xm
    {x : ι → ℝ} {a b xm α : ℝ} (hα : 1 < α) (ha : 0 < a)
    (hcover : ∀ i, x i ≤ a ∨ b ≤ x i) (hxm_mem : xm ∈ Ioo a b)
    (hxS : ∀ i ∈ coreSet x xm, 0 < x i) :
    HasDerivAt (fun y ↦ piecewiseParetoLogLikelihood powCore α y α x)
      (-((Fintype.card ι : ℝ) - α * ((tailSet x xm).card : ℝ) +
        α * ((coreSet x xm).card : ℝ)) / xm) xm :=
  hasDerivAt_piecewiseParetoLogLikelihood_powCore_xm hα (by linarith) ha hcover hxm_mem hxS

end ForcedPowerLawMLE

/-- First derivative $\partial \ln \mathcal{L} / \partial \alpha$ for forced `pow-Pareto`
(Eq. (20)). -/
theorem hasDerivAt_forcedPowParetoLogLikelihood_alpha
    {n nΛ nS LΛ LS α xm : ℝ} (hα : 1 < α) (hxm : 0 < xm) :
    HasDerivAt
      (fun a ↦ n * Real.log ((a ^ 2 - 1) / (2 * xm * a)) - a * nΛ * LΛ - a * nS * LS)
      (((α ^ 2 + 1) * n) / (α ^ 3 - α) - nΛ * LΛ - nS * LS) α := by
  have hev : (fun a ↦ n * Real.log ((a ^ 2 - 1) / (2 * xm * a)) - a * nΛ * LΛ - a * nS * LS)
      =ᶠ[𝓝 α]
      (fun a ↦ n * (Real.log (1 / (2 * xm)) + Real.log (a - 1) +
        Real.log (a + 1) - Real.log a) - a * nΛ * LΛ - a * nS * LS) := by
    filter_upwards [eventually_gt_nhds hα] with a ha
    have h0 : 0 < 1 / (2 * xm) := div_pos zero_lt_one (by linarith)
    rw [show (a ^ 2 - 1) / (2 * xm * a) = ((1 / (2 * xm)) * (a - 1) * (a + 1)) / a by
        field_simp [ne_of_gt hxm, show a ≠ 0 by linarith]; ring,
      Real.log_div (ne_of_gt (mul_pos (mul_pos h0 (by linarith)) (by linarith))) (by linarith),
      Real.log_mul (ne_of_gt (mul_pos h0 (by linarith))) (by linarith),
      Real.log_mul (ne_of_gt h0) (by linarith)]
  have h1 : HasDerivAt (fun a ↦ a - 1) 1 α := (hasDerivAt_id α).sub_const 1
  have h2 : HasDerivAt (fun a ↦ a + 1) 1 α := (hasDerivAt_id α).add_const 1
  have hd := ((((((hasDerivAt_const α (Real.log (1 / (2 * xm)))).add
    (h1.log (by linarith))).add (h2.log (by linarith))).sub
      (Real.hasDerivAt_log (by linarith))).const_mul n).sub
        (((hasDerivAt_id α).mul_const nΛ).mul_const LΛ)).sub
          (((hasDerivAt_id α).mul_const nS).mul_const LS)
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  have hα2 : α ^ 2 - 1 ≠ 0 := by nlinarith
  have hα3 : α ^ 3 - α ≠ 0 := by rw [show α ^ 3 - α = α * (α ^ 2 - 1) by ring]; nlinarith
  field_simp [show α ≠ 0 by linarith, show α - 1 ≠ 0 by linarith,
    show α + 1 ≠ 0 by linarith, hα2, hα3]; ring

/-- Second derivative $\partial^2 \ln \mathcal{L} / \partial \alpha^2$ for forced `pow-Pareto`
(Eq. (21)). -/
theorem hasDeriv2At_forcedPowParetoLogLikelihood_alpha {n nΛ nS LΛ LS α : ℝ} (hα : 1 < α) :
    HasDerivAt
      (fun a ↦ ((a ^ 2 + 1) * n) / (a ^ 3 - a) - nΛ * LΛ - nS * LS)
      (-((α ^ 4 + 4 * α ^ 2 - 1) * n) / (α ^ 2 * (α ^ 2 - 1) ^ 2)) α := by
  have hnum := ((hasDerivAt_pow 2 α).add_const 1).mul_const n
  have hden_d := (hasDerivAt_pow 3 α).sub (hasDerivAt_id α)
  have hα3 : α ^ 3 - α ≠ 0 := by rw [show α ^ 3 - α = α * (α ^ 2 - 1) by ring]; nlinarith
  have hden2 : α ^ 2 * (α ^ 2 - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (by linarith)) (pow_ne_zero 2 (by nlinarith))
  refine (((hnum.div hden_d hα3).sub_const (nΛ * LΛ)).sub_const (nS * LS)).congr_deriv ?_
  norm_num; field_simp [hα3, hden2]; ring

/-- Strict concavity of the forced `pow-Pareto` log-likelihood: $\partial^2 \ln \mathcal{L} /
\partial \alpha^2 < 0$ for $\alpha > 1$ and $n > 0$. -/
theorem forcedPowParetoLogLikelihood_second_deriv_neg {n α : ℝ} (hα : 1 < α) (hn : 0 < n) :
    -((α ^ 4 + 4 * α ^ 2 - 1) * n) / (α ^ 2 * (α ^ 2 - 1) ^ 2) < 0 := by
  have hα2 : 1 < α ^ 2 := by nlinarith
  have hα4 : 1 < α ^ 4 := by nlinarith
  rw [neg_div, neg_lt_zero]
  exact div_pos (mul_pos (by linarith) hn) (mul_pos (by nlinarith) (sq_pos_of_pos (by linarith)))

/-- Interior stationarity equations for forced `pow-Pareto` ($\beta = \alpha$, Eqs. (23)–(24)). -/
theorem forcedPowPareto_joint_stationarity_iff
    {n nΛ nS meanLnXΛ meanLnXS xm α : ℝ}
    (hnΛ : 0 < nΛ) (hnS : 0 < nS) (hord : nS < nΛ) (hn : n = nΛ + nS) (hxm : 0 < xm) :
    (-(n - α * nΛ + α * nS) / xm = 0 ∧
        ((α ^ 2 + 1) * n) / (α ^ 3 - α) - nΛ * (meanLnXΛ - Real.log xm) -
          nS * (Real.log xm - meanLnXS) = 0) ↔
      (α = n / (nΛ - nS) ∧
        Real.log xm = 1 - n ^ 2 / (2 * nΛ * nS) +
          (nS * meanLnXS - nΛ * meanLnXΛ) / (nS - nΛ)) := by
  have hdiff1 : nΛ - nS ≠ 0 := by linarith
  have hdiff2 : nS - nΛ ≠ 0 := by linarith
  have hxm_ne := ne_of_gt hxm; have hnΛ_ne := ne_of_gt hnΛ; have hnS_ne := ne_of_gt hnS
  have hn_ne : n ≠ 0 := by linarith
  have hα_iff : -(n - α * nΛ + α * nS) / xm = 0 ↔ α = n / (nΛ - nS) := by
    rw [neg_div, neg_eq_zero, div_eq_iff hxm_ne, zero_mul, eq_div_iff hdiff1,
      show α * (nΛ - nS) = α * nΛ - α * nS by ring]
    constructor <;> intro h <;> linarith
  have hnum_eq : ((n / (nΛ - nS)) ^ 2 + 1) * n =
      (2 * (nΛ ^ 2 + nS ^ 2) * n) / (nΛ - nS) ^ 2 := by rw [hn]; field_simp [hdiff1]; ring
  have hden_eq : (n / (nΛ - nS)) ^ 3 - n / (nΛ - nS) =
      (4 * nΛ * nS * n) / (nΛ - nS) ^ 3 := by rw [hn]; field_simp [hdiff1]; ring
  have hterm : (((n / (nΛ - nS)) ^ 2 + 1) * n) / ((n / (nΛ - nS)) ^ 3 - n / (nΛ - nS)) =
      ((nΛ ^ 2 + nS ^ 2) * (nΛ - nS)) / (2 * nΛ * nS) := by
    rw [hnum_eq, hden_eq]; field_simp [hdiff1, hnΛ_ne, hnS_ne, hn_ne]; ring
  have hquad : 1 - n ^ 2 / (2 * nΛ * nS) = -((nΛ ^ 2 + nS ^ 2) / (2 * nΛ * nS)) := by
    rw [hn]; field_simp [hnΛ_ne, hnS_ne]; ring
  constructor
  · rintro ⟨h1, h2⟩
    have hα := hα_iff.mp h1; refine ⟨hα, ?_⟩; rw [hα, hterm] at h2
    have hlin : Real.log xm * (nS - nΛ) = (nS * meanLnXS - nΛ * meanLnXΛ) +
        ((nΛ ^ 2 + nS ^ 2) * (nΛ - nS)) / (2 * nΛ * nS) := by linear_combination -h2
    rw [(eq_div_iff hdiff2).mpr hlin, hquad, add_div, add_comm]
    congr 1; rw [show nS - nΛ = -(nΛ - nS) by ring]; field_simp [hdiff1, hnΛ_ne, hnS_ne]
  · rintro ⟨hα, hlog⟩
    refine ⟨hα_iff.mpr hα, ?_⟩
    rw [hα, hterm, hlog, hquad, show nS - nΛ = -(nΛ - nS) by ring]
    field_simp [hdiff1, hnΛ_ne, hnS_ne]; ring

/-! ### Appendix C: Moments, CDF, inverse CDF, and quantile of `pow-Pareto` (`Eqs. (56)–(59)`) -/

private lemma powPareto_pow_moment {k : ℕ} {α xm β : ℝ}
    (hk : (k : ℝ) + 1 < α) (hβ : -1 < β) (hxm : 0 < xm) :
    Integrable (fun x : ℝ ↦ x ^ k) (powParetoMeasure α xm β) ∧
      ∫ x, x ^ k ∂(powParetoMeasure α xm β) =
        xm ^ k * (((α - 1) * (β + 1)) / ((α - (k : ℝ) - 1) * (β + (k : ℝ) + 1))) := by
  have hα : 1 < α := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hC := le_of_lt (normalizationConst_powCore_pos hα hβ hxm)
  have hres := integral_pow_piecewiseParetoMeasure hk hxm hC measurable_powCore
    (fun x hx ↦ powCore_nonneg hx.1 hxm) (intervalIntegrable_pow_mul_powCore hβ hxm)
  rw [powParetoMeasure_def]; refine ⟨hres.1, hres.2.trans ?_⟩
  rw [integral_pow_mul_powCore hβ hxm, normalizationConst_powCore hα hβ hxm]
  field_simp [show α - (k : ℝ) - 1 ≠ 0 by linarith,
    show β + (k : ℝ) + 1 ≠ 0 by linarith [Nat.cast_nonneg (α := ℝ) k],
    show α + β ≠ 0 by linarith, ne_of_gt hxm]; ring

/-- Integrability of $x \mapsto x$ under `powParetoMeasure α xm β` ($\alpha > 2$). -/
theorem integrable_id_powParetoMeasure {α xm β : ℝ} (hα : 2 < α) (hβ : -1 < β) (hxm : 0 < xm) :
    Integrable (fun x : ℝ ↦ x) (powParetoMeasure α xm β) := by
  simpa using (powPareto_pow_moment (k := 1) (by norm_num; exact hα) hβ hxm).1

/-- First moment of `powParetoMeasure α xm β` for $\alpha > 2$ (repairing Appendix C Eq. (56)). -/
theorem integral_id_powParetoMeasure {α xm β : ℝ} (hα : 2 < α) (hβ : -1 < β) (hxm : 0 < xm) :
    ∫ x, x ∂(powParetoMeasure α xm β) =
      xm * (((α - 1) * (β + 1)) / ((α - 2) * (β + 2))) := by
  simpa only [pow_one] using
    (powPareto_pow_moment (k := 1) (by norm_num; exact hα) hβ hxm).2.trans (by push_cast; ring)

/-- Counterexample refuting the Appendix C first-moment formula (line 934) at $\alpha = 3, \beta =
1, x_{\min} = 1$. -/
theorem powPareto_mean_appendixC_counterexample :
    (∫ x, x ∂(powParetoMeasure 3 1 1)) = 4 / 3 ∧
      (1 : ℝ) * (2 * ((3 : ℝ) - 1) * 3 * (1 + 1)) / (((3 : ℝ) ^ 2 - 4) * (3 + 1)) ≠ 4 / 3 := by
  refine ⟨?_, by norm_num⟩
  rw [integral_id_powParetoMeasure (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Integrability of $x \mapsto x^2$ under `powParetoMeasure α xm β` ($\alpha > 3$). -/
theorem integrable_sq_powParetoMeasure {α xm β : ℝ} (hα : 3 < α) (hβ : -1 < β) (hxm : 0 < xm) :
    Integrable (fun x : ℝ ↦ x ^ 2) (powParetoMeasure α xm β) :=
  (powPareto_pow_moment (k := 2) (by norm_num; exact hα) hβ hxm).1

/-- Second moment of `powParetoMeasure α xm β` for $\alpha > 3$ (Appendix C Eq. (57)). -/
theorem integral_sq_powParetoMeasure {α xm β : ℝ} (hα : 3 < α) (hβ : -1 < β) (hxm : 0 < xm) :
    ∫ x, x ^ 2 ∂(powParetoMeasure α xm β) =
      xm ^ 2 * (((α - 1) * (β + 1)) / ((α - 3) * (β + 3))) :=
  (powPareto_pow_moment (k := 2) (by norm_num; exact hα) hβ hxm).2.trans (by push_cast; ring)

/-- Cumulative distribution function $F(x)$ of `pow-Pareto` (Appendix C Eq. (58)). -/
noncomputable def powParetoCDF (α xm β x : ℝ) : ℝ :=
  if x < 0 then 0
  else if x ≤ xm then ((α - 1) / (α + β)) * (x / xm) ^ (β + 1)
  else 1 - ((β + 1) / (α + β)) * (xm / x) ^ (α - 1)

lemma powParetoCDF_def (α xm β x : ℝ) :
    powParetoCDF α xm β x =
      if x < 0 then 0
      else if x ≤ xm then ((α - 1) / (α + β)) * (x / xm) ^ (β + 1)
      else 1 - ((β + 1) / (α + β)) * (xm / x) ^ (α - 1) := by rw [powParetoCDF]

@[simp]
lemma powParetoCDF_of_neg {α xm β x : ℝ} (hx : x < 0) : powParetoCDF α xm β x = 0 := by
  simp [powParetoCDF_def, hx]

@[simp]
lemma powParetoCDF_of_mem_Icc {α xm β x : ℝ} (hx0 : 0 ≤ x) (hxm : x ≤ xm) :
    powParetoCDF α xm β x = ((α - 1) / (α + β)) * (x / xm) ^ (β + 1) := by
  simp [powParetoCDF_def, not_lt.mpr hx0, hxm]

@[simp]
lemma powParetoCDF_of_gt {α xm β x : ℝ} (hxm : 0 < xm) (hx : xm < x) :
    powParetoCDF α xm β x = 1 - ((β + 1) / (α + β)) * (xm / x) ^ (α - 1) := by
  simp [powParetoCDF_def, not_lt.mpr (le_of_lt (lt_trans hxm hx)), not_le.mpr hx]

/-- Exact evaluation `ProbabilityTheory.cdf (powParetoMeasure α xm β) x = powParetoCDF α xm β x`
(Eq. (58)). -/
theorem cdf_powParetoMeasure {α xm β : ℝ}
    (hα : 1 < α) (hβ : -1 < β) (hxm : 0 < xm) (x : ℝ) :
    ProbabilityTheory.cdf (powParetoMeasure α xm β) x = powParetoCDF α xm β x := by
  have hprob : IsProbabilityMeasure (piecewiseParetoMeasure powCore α xm β) := by
    simpa [powParetoMeasure_def] using isProbabilityMeasure_powParetoMeasure hα hβ hxm
  have hC := le_of_lt (normalizationConst_powCore_pos hα hβ hxm)
  rw [powParetoMeasure_def]
  by_cases hx0 : x < 0
  · rw [cdf_piecewiseParetoMeasure_of_neg hprob hx0, powParetoCDF_of_neg hx0]
  · have hx0' : 0 ≤ x := not_lt.mp hx0
    by_cases hxm' : x ≤ xm
    · rw [cdf_piecewiseParetoMeasure_of_mem_Icc hprob hx0' hxm' hC
        (intervalIntegrable_powCore hβ hxm) (fun t ht ↦ powCore_nonneg ht.1 hxm),
        powParetoCDF_of_mem_Icc hx0' hxm', normalizationConst_powCore hα hβ hxm]
      have hint_x : ∫ t in (0 : ℝ)..x, powCore t xm β = xm * (x / xm) ^ (β + 1) / (β + 1) := by
        rw [intervalIntegral.integral_of_le hx0', setIntegral_congr_fun measurableSet_Ioc
            (fun t ht ↦ powCore_eq_mul_rpow (le_of_lt ht.1) hxm),
          ← intervalIntegral.integral_of_le hx0', intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl hβ), zero_rpow (by linarith), sub_zero,
          div_rpow hx0' (le_of_lt hxm), rpow_add hxm, rpow_one, rpow_neg (le_of_lt hxm)]
        field_simp [ne_of_gt hxm, show β + 1 ≠ 0 by linarith, ne_of_gt (rpow_pos_of_pos hxm β)]
      rw [hint_x]; field_simp [show β + 1 ≠ 0 by linarith, show α + β ≠ 0 by linarith, ne_of_gt hxm]
    · rw [cdf_piecewiseParetoMeasure_of_gt hprob hα hxm (not_le.mp hxm') hC,
        powParetoCDF_of_gt hxm (not_le.mp hxm'), normalizationConst_powCore hα hβ hxm]
      field_simp [show α - 1 ≠ 0 by linarith, show α + β ≠ 0 by linarith, ne_of_gt hxm]

/-- Inverse cumulative distribution function $F^{-1}(q)$ of `pow-Pareto` (Appendix C Eq. (59)). -/
noncomputable def powParetoInvCDF (α xm β q : ℝ) : ℝ :=
  if q ≤ (α - 1) / (α + β) then xm * (q * ((α + β) / (α - 1))) ^ (1 / (β + 1))
  else xm * ((β + 1) / ((1 - q) * (α + β))) ^ (1 / (α - 1))

lemma powParetoInvCDF_def (α xm β q : ℝ) :
    powParetoInvCDF α xm β q =
      if q ≤ (α - 1) / (α + β) then xm * (q * ((α + β) / (α - 1))) ^ (1 / (β + 1))
      else xm * ((β + 1) / ((1 - q) * (α + β))) ^ (1 / (α - 1)) := by rw [powParetoInvCDF]

/-- Right-inverse property `powParetoCDF α xm β (powParetoInvCDF α xm β q) = q` on $(0, 1)$
(Eq. (59)). -/
theorem powParetoCDF_powParetoInvCDF {α xm β q : ℝ}
    (hα : 1 < α) (hβ : -1 < β) (hxm : 0 < xm) (hq : q ∈ Ioo 0 1) :
    powParetoCDF α xm β (powParetoInvCDF α xm β q) = q := by
  have hα1 : 0 < α - 1 := by linarith
  have hβ1 : 0 < β + 1 := by linarith
  have hαβ : 0 < α + β := by linarith
  rw [powParetoInvCDF_def]
  split_ifs with hq_le
  · set u := q * ((α + β) / (α - 1))
    have hu0 : 0 ≤ u := mul_nonneg (le_of_lt hq.1) (div_nonneg (le_of_lt hαβ) (le_of_lt hα1))
    have hu1 : u ≤ 1 := by
      dsimp only [u]; rw [← mul_div_assoc, div_le_one hα1]
      have := mul_le_mul_of_nonneg_right hq_le (le_of_lt hαβ)
      rwa [div_mul_cancel₀ _ (ne_of_gt hαβ)] at this
    rw [powParetoCDF_of_mem_Icc (mul_nonneg (le_of_lt hxm) (rpow_nonneg hu0 _))
        (mul_le_of_le_one_right (le_of_lt hxm) (rpow_le_one hu0 hu1 (by positivity))),
      mul_div_cancel_left₀ _ (ne_of_gt hxm), ← rpow_mul hu0, one_div_mul_cancel (ne_of_gt hβ1),
      rpow_one]
    dsimp only [u]; field_simp [ne_of_gt hα1, ne_of_gt hαβ]
  · have hq_gt : (α - 1) / (α + β) < q := not_le.mp hq_le
    set v := (β + 1) / ((1 - q) * (α + β))
    have hv1 : 1 < v := by
      dsimp only [v]; rw [one_lt_div (mul_pos (by linarith [hq.2]) hαβ)]
      have := mul_lt_mul_of_pos_right hq_gt hαβ
      rw [div_mul_cancel₀ _ (ne_of_gt hαβ)] at this; linarith
    have hv0 : 0 ≤ v := le_of_lt (lt_trans zero_lt_one hv1)
    rw [powParetoCDF_of_gt hxm (lt_mul_of_one_lt_right hxm (one_lt_rpow hv1 (by positivity))),
      div_mul_cancel_left₀ (ne_of_gt hxm) _, inv_rpow (rpow_nonneg hv0 _) (α - 1),
      ← rpow_mul hv0, one_div_mul_cancel (ne_of_gt hα1), rpow_one]
    dsimp only [v]; field_simp [ne_of_gt hβ1, ne_of_gt hαβ, show 1 - q ≠ 0 by linarith [hq.2]]; ring

/-- Left-inverse property `powParetoInvCDF α xm β (powParetoCDF α xm β x) = x` for $x > 0$
(Eq. (59)). -/
theorem powParetoInvCDF_powParetoCDF {α xm β x : ℝ}
    (hα : 1 < α) (hβ : -1 < β) (hxm : 0 < xm) (hx : 0 < x) :
    powParetoInvCDF α xm β (powParetoCDF α xm β x) = x := by
  have hα1 : 0 < α - 1 := by linarith
  have hβ1 : 0 < β + 1 := by linarith
  have hαβ : 0 < α + β := by linarith
  by_cases hx_le : x ≤ xm
  · rw [powParetoCDF_of_mem_Icc (le_of_lt hx) hx_le, powParetoInvCDF_def]
    have hle : ((α - 1) / (α + β)) * (x / xm) ^ (β + 1) ≤ (α - 1) / (α + β) :=
      mul_le_of_le_one_right (div_nonneg (le_of_lt hα1) (le_of_lt hαβ))
        (rpow_le_one (div_nonneg (le_of_lt hx) (le_of_lt hxm))
          ((div_le_one hxm).mpr hx_le) (le_of_lt hβ1))
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hle hnot),
      show (((α - 1) / (α + β)) * (x / xm) ^ (β + 1)) * ((α + β) / (α - 1)) =
        (x / xm) ^ (β + 1) by field_simp [ne_of_gt hα1, ne_of_gt hαβ],
      ← rpow_mul (div_nonneg (le_of_lt hx) (le_of_lt hxm)), mul_one_div_cancel (ne_of_gt hβ1),
      rpow_one, mul_div_cancel₀ _ (ne_of_gt hxm)]
  · have hx_gt : xm < x := not_le.mp hx_le
    rw [powParetoCDF_of_gt hxm hx_gt, powParetoInvCDF_def]
    have hlt := mul_lt_of_lt_one_right (div_pos hβ1 hαβ) (rpow_lt_one
      (div_nonneg (le_of_lt hxm) (le_of_lt hx)) ((div_lt_one hx).mpr hx_gt) hα1)
    have hgt : (α - 1) / (α + β) < 1 - ((β + 1) / (α + β)) * (xm / x) ^ (α - 1) := by
      have : 1 - (β + 1) / (α + β) = (α - 1) / (α + β) := by field_simp [ne_of_gt hαβ]; ring
      linarith
    have hinv : ((xm / x) ^ (α - 1))⁻¹ = (x / xm) ^ (α - 1) := by
      rw [← inv_rpow (div_nonneg (le_of_lt hxm) (le_of_lt hx)), inv_div]
    rw [ite_eq_right_iff.mpr (fun hle' ↦ absurd hle' (not_le.mpr hgt)),
      show (β + 1) / ((1 - (1 - ((β + 1) / (α + β)) * (xm / x) ^ (α - 1))) * (α + β)) =
        (x / xm) ^ (α - 1) by
        rw [show 1 - (1 - ((β + 1) / (α + β)) * (xm / x) ^ (α - 1)) =
          ((β + 1) / (α + β)) * (xm / x) ^ (α - 1) by ring, ← hinv]
        field_simp [ne_of_gt hβ1, ne_of_gt hαβ,
          ne_of_gt (rpow_pos_of_pos (div_pos hxm hx) (α - 1))],
      ← rpow_mul (div_nonneg (le_of_lt hx) (le_of_lt hxm)), mul_one_div_cancel (ne_of_gt hα1),
      rpow_one, mul_div_cancel₀ _ (ne_of_gt hxm)]

private lemma strictMonoOn_powParetoCDF_Ioi {α xm β : ℝ}
    (hα : 1 < α) (hβ : -1 < β) (hxm : 0 < xm) :
    StrictMonoOn (powParetoCDF α xm β) (Ioi 0) := by
  have hα1 : 0 < α - 1 := by linarith
  have hβ1 : 0 < β + 1 := by linarith
  have hαβ : 0 < α + β := by linarith
  intro x hx y hy hxy
  simp only [mem_Ioi] at hx hy
  by_cases hxm_x : x ≤ xm
  · by_cases hxm_y : y ≤ xm
    · rw [powParetoCDF_of_mem_Icc (le_of_lt hx) hxm_x, powParetoCDF_of_mem_Icc (le_of_lt hy) hxm_y]
      exact mul_lt_mul_of_pos_left (rpow_lt_rpow (div_nonneg (le_of_lt hx) (le_of_lt hxm))
        (div_lt_div_of_pos_right hxy hxm) hβ1) (div_pos hα1 hαβ)
    · have hxm_y' : xm < y := not_le.mp hxm_y
      rw [powParetoCDF_of_mem_Icc (le_of_lt hx) hxm_x, powParetoCDF_of_gt hxm hxm_y']
      have h1 := mul_le_of_le_one_right (div_nonneg (le_of_lt hα1) (le_of_lt hαβ))
        (rpow_le_one (div_nonneg (le_of_lt hx) (le_of_lt hxm)) ((div_le_one hxm).mpr hxm_x)
          (le_of_lt hβ1))
      have h2 := mul_lt_of_lt_one_right (div_pos hβ1 hαβ) (rpow_lt_one
        (div_nonneg (le_of_lt hxm) (le_of_lt hy)) ((div_lt_one hy).mpr hxm_y') hα1)
      have heq : 1 - (β + 1) / (α + β) = (α - 1) / (α + β) := by field_simp [ne_of_gt hαβ]; ring
      linarith
  · have hxm_x' : xm < x := not_le.mp hxm_x
    rw [powParetoCDF_of_gt hxm hxm_x', powParetoCDF_of_gt hxm (lt_trans hxm_x' hxy),
      sub_lt_sub_iff_left]
    exact mul_lt_mul_of_pos_left (rpow_lt_rpow (div_nonneg (le_of_lt hxm) (le_of_lt hy))
      (div_lt_div_of_pos_left hxm hx hxy) hα1) (div_pos hβ1 hαβ)

/-- Exact quantile identity `(powParetoMeasure α xm β).quantile q = powParetoInvCDF α xm β q` on
$(0, 1)$ (Eq. (59)). -/
theorem quantile_powParetoMeasure {α xm β q : ℝ}
    (hα : 1 < α) (hβ : -1 < β) (hxm : 0 < xm) (hq : q ∈ Ioo 0 1) :
    (powParetoMeasure α xm β).quantile q = powParetoInvCDF α xm β q := by
  have hcdf_eq : ProbabilityTheory.cdf (powParetoMeasure α xm β) = powParetoCDF α xm β :=
    funext (cdf_powParetoMeasure hα hβ hxm)
  refine MeasureTheory.Measure.quantile_eq_of_cdf_eq _ ?_
    (by rw [hcdf_eq]; exact powParetoCDF_powParetoInvCDF hα hβ hxm hq) hq
  rw [hcdf_eq]
  refine (strictMonoOn_powParetoCDF_Ioi hα hβ hxm).mono fun x hx ↦ ?_
  simp only [mem_preimage, mem_Ioo] at hx
  by_contra hle
  rcases lt_or_eq_of_le (not_lt.mp hle) with hx0 | rfl
  · rw [powParetoCDF_of_neg hx0] at hx; linarith [hx.1]
  · rw [powParetoCDF_of_mem_Icc le_rfl (le_of_lt hxm), zero_div,
      zero_rpow (by linarith : β + 1 ≠ 0), mul_zero] at hx; linarith [hx.1]

end Papers.arxiv_2309_09589
