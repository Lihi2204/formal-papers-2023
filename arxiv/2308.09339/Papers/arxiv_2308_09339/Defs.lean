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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Definitions and Prior Regularity for Half-Cauchy Type Priors

Core definitions, regularity assumptions, marginal densities, Bayes shrinkage estimators,
quadratic risk minimaxity, and logarithmic-derivative functionals for the normal location
hierarchical model studied in Maruyama and Matsuda (`arXiv:2308.09339v1`).

## Main declarations

- `Papers.arxiv_2308_09339.priorKappa`: shrinkage-weight prior density `\pi(\kappa)`.
- `Papers.arxiv_2308_09339.halfCauchyPriorKappa`: standard half-Cauchy shrinkage prior
  `\kappa^{-1/2}(1-\kappa)^{-1/2}`.
- `Papers.arxiv_2308_09339.RegularPriorAssumptions`: standing regularity conditions on
  `(a, b, h)` around `\kappa = 0` and `\kappa = 1`.
- `Papers.arxiv_2308_09339.MarginalFiniteCond`: finiteness condition for the marginal density
  `m(y)`.
- `Papers.arxiv_2308_09339.priorBeta`, `Papers.arxiv_2308_09339.marginalDensity`,
  `Papers.arxiv_2308_09339.radialMarginal`, `Papers.arxiv_2308_09339.radialMarginalDeriv`,
  `Papers.arxiv_2308_09339.radialMarginalSecondDeriv`: induced prior on `\beta` and radial
  derivatives of the marginal density `m(y) = m_*(\|y\|^2)`.
- `Papers.arxiv_2308_09339.shrinkageFactor`, `Papers.arxiv_2308_09339.bayesEstimator`:
  shrinkage factor `\phi(\|y\|^2)` and (generalized) Bayes estimator `\hat{\beta}(y)`.
- `Papers.arxiv_2308_09339.quadraticRisk`, `Papers.arxiv_2308_09339.IsMinimaxGaussianMean`:
  frequentist quadratic risk and minimaxity under `N_p(\beta, I_p)`.
- `Papers.arxiv_2308_09339.logDerivRatio`, `Papers.arxiv_2308_09339.runningInfH`,
  `Papers.arxiv_2308_09339.excessH`: functionals `H(\kappa) = \kappa h'(\kappa)/h(\kappa)`,
  `H_1(\kappa)`, and `H_2(\kappa)`.
- `Papers.arxiv_2308_09339.logAdjustedH`, `Papers.arxiv_2308_09339.hypergeometricH`:
  log-adjusted and hypergeometric inverted-beta modifier functions `h(\kappa)`.

## Source correspondence

- `arxiv_half_cauchy.tex` (`arXiv:2308.09339v1`): Section 1 (Eqs. (1.4), (1.7), Assumptions
  A.1–A.2), Section 2 (induced prior `\pi(\beta)`, Lemma 2.1 Part 2 Eq. (2.1), Tweedie's formula
  Eq. (2.3)), Section 3 (Eq. (3.1) for `H, H_1, H_2` and shrinkage factor `\phi`), and Sections
  4.2–4.3 (log-adjusted and hypergeometric inverted-beta modifiers `h(\kappa)`).
-/

public section

namespace Papers.arxiv_2308_09339

/-! ### Shrinkage-coefficient priors and modifier functions -/

/-- General (possibly improper) shrinkage-weight prior density
`\pi(\kappa) = \kappa^{a-1}(1-\kappa)^{b-1}h(\kappa)` on `\kappa \in (0, 1)`. -/
@[expose] noncomputable def priorKappa (a b : ℝ) (h : ℝ → ℝ) (κ : ℝ) : ℝ :=
  κ ^ (a - 1) * (1 - κ) ^ (b - 1) * h κ

theorem priorKappa_def (a b : ℝ) (h : ℝ → ℝ) :
    priorKappa a b h = fun κ ↦ κ ^ (a - 1) * (1 - κ) ^ (b - 1) * h κ :=
  rfl

@[simp]
theorem priorKappa_apply (a b : ℝ) (h : ℝ → ℝ) (κ : ℝ) :
    priorKappa a b h κ = κ ^ (a - 1) * (1 - κ) ^ (b - 1) * h κ :=
  rfl

theorem priorKappa_pos {a b : ℝ} {h : ℝ → ℝ} {κ : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hh : 0 < h κ) :
    0 < priorKappa a b h κ := by
  rw [priorKappa_apply]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hκ0 _)
    (Real.rpow_pos_of_pos (sub_pos.mpr hκ1) _)) hh

theorem priorKappa_nonneg {a b : ℝ} {h : ℝ → ℝ} {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hh : 0 ≤ h κ) :
    0 ≤ priorKappa a b h κ := by
  rw [priorKappa_apply]
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hκ0 _)
    (Real.rpow_nonneg (sub_nonneg.mpr hκ1) _)) hh

/-- The half-Cauchy shrinkage prior `\pi(\kappa) = \kappa^{-1/2}(1-\kappa)^{-1/2}`,
corresponding to `a = b = 1/2` and `h(\kappa) \equiv 1`. -/
@[expose] noncomputable def halfCauchyPriorKappa (κ : ℝ) : ℝ :=
  priorKappa (1 / 2) (1 / 2) (fun _ ↦ 1) κ

theorem halfCauchyPriorKappa_def :
    halfCauchyPriorKappa = priorKappa (1 / 2) (1 / 2) (fun _ ↦ 1) :=
  rfl

theorem halfCauchyPriorKappa_eq_priorKappa (κ : ℝ) :
    halfCauchyPriorKappa κ = priorKappa (1 / 2) (1 / 2) (fun _ ↦ 1) κ :=
  rfl

@[simp]
theorem halfCauchyPriorKappa_apply (κ : ℝ) :
    halfCauchyPriorKappa κ = κ ^ (-(1 / 2 : ℝ)) * (1 - κ) ^ (-(1 / 2 : ℝ)) := by
  rw [halfCauchyPriorKappa_eq_priorKappa, priorKappa_apply]
  norm_num

theorem halfCauchyPriorKappa_pos {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    0 < halfCauchyPriorKappa κ :=
  priorKappa_pos hκ0 hκ1 zero_lt_one

/-- Log-adjusted prior modifier `h(\kappa) = (1 + c_1 \log(1/\kappa))^{c_2}` for `c_1 > 0`. -/
@[expose] noncomputable def logAdjustedH (c₁ c₂ : ℝ) (κ : ℝ) : ℝ :=
  (1 + c₁ * Real.log (1 / κ)) ^ c₂

theorem logAdjustedH_def (c₁ c₂ : ℝ) :
    logAdjustedH c₁ c₂ = fun κ ↦ (1 + c₁ * Real.log (1 / κ)) ^ c₂ :=
  rfl

@[simp]
theorem logAdjustedH_apply (c₁ c₂ κ : ℝ) :
    logAdjustedH c₁ c₂ κ = (1 + c₁ * Real.log (1 / κ)) ^ c₂ :=
  rfl

theorem logAdjustedH_one (c₁ c₂ : ℝ) : logAdjustedH c₁ c₂ 1 = 1 := by
  simp

theorem logAdjustedH_pos {c₁ : ℝ} (hc₁ : 0 < c₁) (c₂ : ℝ) {κ : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    0 < logAdjustedH c₁ c₂ κ := by
  rw [logAdjustedH_apply]
  refine Real.rpow_pos_of_pos ?_ _
  have hlog : 0 ≤ Real.log (1 / κ) := Real.log_nonneg ((one_le_div hκ0).mpr hκ1)
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc₁.le hlog)

/-- Hypergeometric inverted-beta prior modifier `h(\kappa) = (1 + c_3 \kappa)^{c_4} \exp(d \kappa)`
for `c_3 > 0`. -/
@[expose] noncomputable def hypergeometricH (c₃ c₄ d : ℝ) (κ : ℝ) : ℝ :=
  (1 + c₃ * κ) ^ c₄ * Real.exp (d * κ)

theorem hypergeometricH_def (c₃ c₄ d : ℝ) :
    hypergeometricH c₃ c₄ d = fun κ ↦ (1 + c₃ * κ) ^ c₄ * Real.exp (d * κ) :=
  rfl

@[simp]
theorem hypergeometricH_apply (c₃ c₄ d κ : ℝ) :
    hypergeometricH c₃ c₄ d κ = (1 + c₃ * κ) ^ c₄ * Real.exp (d * κ) :=
  rfl

theorem hypergeometricH_zero (c₃ c₄ d : ℝ) : hypergeometricH c₃ c₄ d 0 = 1 := by
  simp

theorem hypergeometricH_pos {c₃ : ℝ} (hc₃ : 0 ≤ c₃) (c₄ d : ℝ) {κ : ℝ} (hκ0 : 0 ≤ κ) :
    0 < hypergeometricH c₃ c₄ d κ := by
  rw [hypergeometricH_apply]
  refine mul_pos (Real.rpow_pos_of_pos ?_ _) (Real.exp_pos _)
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc₃ hκ0)

/-! ### Standing regularity and marginal-finiteness conditions -/

/-- Standing regularity assumptions on `(a, b, h)` around `\kappa = 0` and `\kappa = 1`:
`a < 1`, `0 < b < 1`, `0 < h 1`, positivity and continuous differentiability of `h` on
`(0, 1]`, and `\lim_{\kappa \to 0^+} \kappa h'(\kappa)/h(\kappa) = 0`. -/
@[expose] def RegularPriorAssumptions (a b : ℝ) (h : ℝ → ℝ) : Prop :=
  a < 1 ∧ 0 < b ∧ b < 1 ∧ 0 < h 1 ∧
    (∀ κ ∈ Set.Ioc (0 : ℝ) 1, 0 < h κ) ∧
    ContDiffOn ℝ 1 h (Set.Ioc (0 : ℝ) 1) ∧
    Filter.Tendsto (fun κ ↦ κ * deriv h κ / h κ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

@[simp]
theorem regularPriorAssumptions_iff (a b : ℝ) (h : ℝ → ℝ) :
    RegularPriorAssumptions a b h ↔
      a < 1 ∧ 0 < b ∧ b < 1 ∧ 0 < h 1 ∧
        (∀ κ ∈ Set.Ioc (0 : ℝ) 1, 0 < h κ) ∧
        ContDiffOn ℝ 1 h (Set.Ioc (0 : ℝ) 1) ∧
        Filter.Tendsto (fun κ ↦ κ * deriv h κ / h κ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  Iff.rfl

theorem RegularPriorAssumptions.a_lt_one {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) : a < 1 :=
  H.1

theorem RegularPriorAssumptions.b_pos {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) : 0 < b :=
  H.2.1

theorem RegularPriorAssumptions.b_lt_one {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) : b < 1 :=
  H.2.2.1

theorem RegularPriorAssumptions.h_one_pos {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) : 0 < h 1 :=
  H.2.2.2.1

theorem RegularPriorAssumptions.h_pos {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) {κ : ℝ} (hκ : κ ∈ Set.Ioc (0 : ℝ) 1) : 0 < h κ :=
  H.2.2.2.2.1 κ hκ

theorem RegularPriorAssumptions.contDiffOn {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) : ContDiffOn ℝ 1 h (Set.Ioc (0 : ℝ) 1) :=
  H.2.2.2.2.2.1

theorem RegularPriorAssumptions.tendsto_logDerivRatio {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) :
    Filter.Tendsto (fun κ ↦ κ * deriv h κ / h κ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  H.2.2.2.2.2.2

theorem regularPriorAssumptions_const_one {a b : ℝ} (ha : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    RegularPriorAssumptions a b (fun _ ↦ 1) := by
  refine ⟨ha, hb0, hb1, zero_lt_one, fun _ _ ↦ zero_lt_one, contDiffOn_const, ?_⟩
  simp

theorem regularPriorAssumptions_halfCauchy :
    RegularPriorAssumptions (1 / 2) (1 / 2) (fun _ ↦ 1) :=
  regularPriorAssumptions_const_one (by norm_num) (by norm_num) (by norm_num)

theorem regularPriorAssumptions_logAdjustedH {a b c₁ : ℝ}
    (ha : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (hc₁ : 0 < c₁) (c₂ : ℝ) :
    RegularPriorAssumptions a b (logAdjustedH c₁ c₂) := by
  refine ⟨ha, hb0, hb1, by simp, fun κ hκ ↦ logAdjustedH_pos hc₁ c₂ hκ.1 hκ.2, ?_, ?_⟩
  · let dom : Set ℝ := Set.Ioi (0 : ℝ) ∩ {κ : ℝ | 0 < 1 + c₁ * Real.log (1 / κ)}
    have hsub : Set.Ioc (0 : ℝ) 1 ⊆ dom := by
      intro κ hκ
      refine ⟨hκ.1, ?_⟩
      have hlog : 0 ≤ Real.log (1 / κ) := Real.log_nonneg ((one_le_div hκ.1).mpr hκ.2)
      exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc₁.le hlog)
    have hinv_cd : ContDiffOn ℝ 1 (fun κ : ℝ ↦ 1 / κ) (Set.Ioi 0) :=
      contDiffOn_const.div contDiffOn_id fun x hx ↦ ne_of_gt hx
    have h1 : ContDiffOn ℝ 1 (fun κ : ℝ ↦ 1 + c₁ * Real.log (1 / κ)) (Set.Ioi 0) :=
      contDiffOn_const.add (contDiffOn_const.mul
        (hinv_cd.log fun x hx ↦ div_ne_zero one_ne_zero (ne_of_gt hx)))
    have h2 : ContDiffOn ℝ 1 (logAdjustedH c₁ c₂) dom := by
      rw [logAdjustedH_def]
      exact (h1.mono Set.inter_subset_left).rpow_const_of_ne fun x hx ↦ ne_of_gt hx.2
    exact h2.mono hsub
  · have hev : ∀ᶠ κ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        κ * deriv (logAdjustedH c₁ c₂) κ / logAdjustedH c₁ c₂ κ =
          -(c₁ * c₂) / (1 + c₁ * Real.log (1 / κ)) := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with κ hκ
      have hbase_pos : 0 < 1 + c₁ * Real.log (1 / κ) := by
        have hlog : 0 ≤ Real.log (1 / κ) := Real.log_nonneg ((one_le_div hκ.1).mpr hκ.2.le)
        exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc₁.le hlog)
      have hdiv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-(κ ^ 2)⁻¹) κ := by
        simpa [one_div] using hasDerivAt_inv hκ.1.ne'
      have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 / x)) (-(κ ^ 2)⁻¹ / (1 / κ)) κ :=
        hdiv.log (div_ne_zero one_ne_zero hκ.1.ne')
      have hinner : HasDerivAt (fun x : ℝ ↦ 1 + c₁ * Real.log (1 / x))
          (c₁ * (-(κ ^ 2)⁻¹ / (1 / κ))) κ :=
        (hlog.const_mul c₁).const_add 1
      have hpow : HasDerivAt (logAdjustedH c₁ c₂)
          (c₁ * (-(κ ^ 2)⁻¹ / (1 / κ)) * c₂ *
            (1 + c₁ * Real.log (1 / κ)) ^ (c₂ - 1)) κ := by
        rw [logAdjustedH_def]
        exact hinner.rpow_const (Or.inl hbase_pos.ne')
      rw [hpow.deriv, logAdjustedH_apply]
      have hpow_ne : (1 + c₁ * Real.log (1 / κ)) ^ c₂ ≠ 0 :=
        (Real.rpow_pos_of_pos hbase_pos _).ne'
      have hsplit : (1 + c₁ * Real.log (1 / κ)) ^ (c₂ - 1) =
          (1 + c₁ * Real.log (1 / κ)) ^ c₂ * (1 + c₁ * Real.log (1 / κ))⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add hbase_pos, Real.rpow_neg_one]
      rw [hsplit]
      field_simp [hκ.1.ne', hbase_pos.ne', hpow_ne]
    rw [Filter.tendsto_congr' hev]
    have hinv : Filter.Tendsto (fun κ : ℝ ↦ 1 / κ) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    have hlog_top : Filter.Tendsto (fun κ : ℝ ↦ Real.log (1 / κ))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      Real.tendsto_log_atTop.comp hinv
    have hden_top : Filter.Tendsto (fun κ : ℝ ↦ (1 : ℝ) + c₁ * Real.log (1 / κ))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      Filter.tendsto_atTop_add_const_left (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (1 : ℝ)
        (hlog_top.const_mul_atTop hc₁)
    exact tendsto_const_nhds.div_atTop hden_top

theorem regularPriorAssumptions_hypergeometricH {a b c₃ : ℝ}
    (ha : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (hc₃ : 0 < c₃) (c₄ d : ℝ) :
    RegularPriorAssumptions a b (hypergeometricH c₃ c₄ d) := by
  refine ⟨ha, hb0, hb1, hypergeometricH_pos hc₃.le c₄ d zero_le_one,
    fun κ hκ ↦ hypergeometricH_pos hc₃.le c₄ d hκ.1.le, ?_, ?_⟩
  · have hsub : Set.Ioc (0 : ℝ) 1 ⊆ {κ : ℝ | 0 < 1 + c₃ * κ} := by
      intro κ hκ
      exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc₃.le hκ.1.le)
    have h1 : ContDiffOn ℝ 1 (hypergeometricH c₃ c₄ d) {κ : ℝ | 0 < 1 + c₃ * κ} := by
      rw [hypergeometricH_def]
      refine ((contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)).rpow_const_of_ne
        fun x hx ↦ ne_of_gt hx).mul (contDiffOn_const.mul contDiffOn_id).exp
    exact h1.mono hsub
  · have hev : ∀ᶠ κ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        κ * deriv (hypergeometricH c₃ c₄ d) κ / hypergeometricH c₃ c₄ d κ =
          d * κ + c₄ * (c₃ * κ / (1 + c₃ * κ)) := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with κ hκ
      have hbase_pos : 0 < 1 + c₃ * κ :=
        add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc₃.le hκ.1.le)
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 + c₃ * x) c₃ κ := by
        simpa using ((hasDerivAt_id κ).const_mul c₃).const_add 1
      have hpow : HasDerivAt (fun x : ℝ ↦ (1 + c₃ * x) ^ c₄)
          (c₃ * c₄ * (1 + c₃ * κ) ^ (c₄ - 1)) κ :=
        hlin.rpow_const (Or.inl hbase_pos.ne')
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (d * x))
          (Real.exp (d * κ) * d) κ := by
        simpa using ((hasDerivAt_id κ).const_mul d).exp
      have hprod : HasDerivAt (hypergeometricH c₃ c₄ d)
          (c₃ * c₄ * (1 + c₃ * κ) ^ (c₄ - 1) * Real.exp (d * κ) +
            (1 + c₃ * κ) ^ c₄ * (Real.exp (d * κ) * d)) κ := by
        rw [hypergeometricH_def]
        exact hpow.mul hexp
      rw [hprod.deriv, hypergeometricH_apply]
      have hpow_ne : (1 + c₃ * κ) ^ c₄ ≠ 0 := (Real.rpow_pos_of_pos hbase_pos _).ne'
      have hexp_ne : Real.exp (d * κ) ≠ 0 := (Real.exp_pos _).ne'
      have hsplit : (1 + c₃ * κ) ^ (c₄ - 1) =
          (1 + c₃ * κ) ^ c₄ * (1 + c₃ * κ)⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add hbase_pos, Real.rpow_neg_one]
      rw [hsplit]
      have hpow_ne' : (1 + κ * c₃) ^ c₄ ≠ 0 := by simpa [mul_comm] using hpow_ne
      field_simp [hbase_pos.ne', hpow_ne, hpow_ne', hexp_ne]
      ring
    rw [Filter.tendsto_congr' hev]
    have hcont : ContinuousAt (fun κ : ℝ ↦ d * κ + c₄ * (c₃ * κ / (1 + c₃ * κ))) 0 := by
      refine (continuousAt_const.mul continuousAt_id).add (continuousAt_const.mul ?_)
      exact (continuousAt_const.mul continuousAt_id).div
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by norm_num)
    have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using hlim

/-- Condition ensuring that the marginal density `m(y)` is finite for all `y \in \mathbb{R}^p`:
either `a > -p/2`, or `a = -p/2` and `\int_0^1 \kappa^{-1} h(\kappa)\,\mathrm{d}\kappa < \infty`. -/
@[expose] def MarginalFiniteCond (p : ℕ) (a : ℝ) (h : ℝ → ℝ) : Prop :=
  -(p : ℝ) / 2 < a ∨
    (a = -(p : ℝ) / 2 ∧ MeasureTheory.IntegrableOn (fun κ ↦ κ⁻¹ * h κ) (Set.Ioo 0 1))

@[simp]
theorem marginalFiniteCond_iff (p : ℕ) (a : ℝ) (h : ℝ → ℝ) :
    MarginalFiniteCond p a h ↔
      -(p : ℝ) / 2 < a ∨
        (a = -(p : ℝ) / 2 ∧ MeasureTheory.IntegrableOn (fun κ ↦ κ⁻¹ * h κ) (Set.Ioo 0 1)) :=
  Iff.rfl

theorem marginalFiniteCond_of_neg_half_lt {p : ℕ} {a : ℝ} (ha : -(p : ℝ) / 2 < a) (h : ℝ → ℝ) :
    MarginalFiniteCond p a h :=
  Or.inl ha

/-! ### Induced prior on `\beta`, marginal density, and radial derivatives -/

/-- Induced prior density `\pi(\beta)` on `\beta \in \mathbb{R}^p` obtained by integrating
`N_p(0, \kappa^{-1}(1-\kappa) I_p)` against `\pi(\kappa)`. -/
@[expose] noncomputable def priorBeta (p : ℕ) (a b : ℝ) (h : ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / (2 * Real.pi) ^ ((p : ℝ) / 2)) *
    ∫ κ in (0 : ℝ)..1,
      (κ / (1 - κ)) ^ ((p : ℝ) / 2) *
        Real.exp (-(κ / (1 - κ)) * (‖β‖ ^ 2 / 2)) *
        priorKappa a b h κ

theorem priorBeta_def (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) :
    priorBeta p a b h = fun β ↦
      (1 / (2 * Real.pi) ^ ((p : ℝ) / 2)) *
        ∫ κ in (0 : ℝ)..1,
          (κ / (1 - κ)) ^ ((p : ℝ) / 2) *
            Real.exp (-(κ / (1 - κ)) * (‖β‖ ^ 2 / 2)) *
            priorKappa a b h κ :=
  rfl

@[simp]
theorem priorBeta_apply (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    priorBeta p a b h β =
      (1 / (2 * Real.pi) ^ ((p : ℝ) / 2)) *
        ∫ κ in (0 : ℝ)..1,
          (κ / (1 - κ)) ^ ((p : ℝ) / 2) *
            Real.exp (-(κ / (1 - κ)) * (‖β‖ ^ 2 / 2)) *
            priorKappa a b h κ :=
  rfl

/-- Radial profile `m_*(s)` of the marginal density `m(y) = m_*(\|y\|^2)`, defined for
`s \in \mathbb{R}` as `(2\pi)^{-p/2}` times the `\kappa`-integral of
`\exp(-\kappa s / 2) \kappa^{p/2+a-1} (1-\kappa)^{b-1} h(\kappa)`. -/
@[expose] noncomputable def radialMarginal (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 / (2 * Real.pi) ^ ((p : ℝ) / 2)) *
    ∫ κ in (0 : ℝ)..1,
      Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ

theorem radialMarginal_def (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) :
    radialMarginal p a b h = fun s ↦
      (1 / (2 * Real.pi) ^ ((p : ℝ) / 2)) *
        ∫ κ in (0 : ℝ)..1,
          Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ :=
  rfl

@[simp]
theorem radialMarginal_apply (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) (s : ℝ) :
    radialMarginal p a b h s =
      (1 / (2 * Real.pi) ^ ((p : ℝ) / 2)) *
        ∫ κ in (0 : ℝ)..1,
          Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ :=
  rfl

/-- First derivative `m'_*(s)` of the radial marginal profile `m_*(s)` with respect to
`s = \|y\|^2`. -/
@[expose] noncomputable def radialMarginalDeriv (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  -(1 / (2 * (2 * Real.pi) ^ ((p : ℝ) / 2))) *
    ∫ κ in (0 : ℝ)..1,
      Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ (b - 1) * h κ

theorem radialMarginalDeriv_def (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) :
    radialMarginalDeriv p a b h = fun s ↦
      -(1 / (2 * (2 * Real.pi) ^ ((p : ℝ) / 2))) *
        ∫ κ in (0 : ℝ)..1,
          Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ (b - 1) * h κ :=
  rfl

@[simp]
theorem radialMarginalDeriv_apply (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) (s : ℝ) :
    radialMarginalDeriv p a b h s =
      -(1 / (2 * (2 * Real.pi) ^ ((p : ℝ) / 2))) *
        ∫ κ in (0 : ℝ)..1,
          Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ (b - 1) * h κ :=
  rfl

/-- Second derivative `m''_*(s)` of the radial marginal profile `m_*(s)` with respect to
`s = \|y\|^2`. -/
@[expose] noncomputable def radialMarginalSecondDeriv (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 / (4 * (2 * Real.pi) ^ ((p : ℝ) / 2))) *
    ∫ κ in (0 : ℝ)..1,
      Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a + 1) * (1 - κ) ^ (b - 1) * h κ

theorem radialMarginalSecondDeriv_def (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) :
    radialMarginalSecondDeriv p a b h = fun s ↦
      (1 / (4 * (2 * Real.pi) ^ ((p : ℝ) / 2))) *
        ∫ κ in (0 : ℝ)..1,
          Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a + 1) * (1 - κ) ^ (b - 1) * h κ :=
  rfl

@[simp]
theorem radialMarginalSecondDeriv_apply (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) (s : ℝ) :
    radialMarginalSecondDeriv p a b h s =
      (1 / (4 * (2 * Real.pi) ^ ((p : ℝ) / 2))) *
        ∫ κ in (0 : ℝ)..1,
          Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a + 1) * (1 - κ) ^ (b - 1) * h κ :=
  rfl

/-- Marginal density `m(y) = m_*(\|y\|^2)` of `y \in \mathbb{R}^p` under the prior `\pi(\kappa)`. -/
@[expose] noncomputable def marginalDensity (p : ℕ) (a b : ℝ) (h : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) : ℝ :=
  radialMarginal p a b h (‖y‖ ^ 2)

theorem marginalDensity_def (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) :
    marginalDensity p a b h = fun y ↦ radialMarginal p a b h (‖y‖ ^ 2) :=
  rfl

theorem marginalDensity_eq_radialMarginal (p : ℕ) (a b : ℝ) (h : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) :
    marginalDensity p a b h y = radialMarginal p a b h (‖y‖ ^ 2) :=
  rfl

@[simp]
theorem marginalDensity_apply (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin p)) :
    marginalDensity p a b h y =
      (1 / (2 * Real.pi) ^ ((p : ℝ) / 2)) *
        ∫ κ in (0 : ℝ)..1,
          Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) *
            (1 - κ) ^ (b - 1) * h κ :=
  rfl

/-! ### Shrinkage factor, Bayes estimator, and quadratic-risk minimaxity -/

/-- Shrinkage factor `\phi(s)` in `\hat{\beta}(y) = (1 - \phi(\|y\|^2)/\|y\|^2) y`,
guarded to `0` for `s \le 0`. -/
@[expose] noncomputable def shrinkageFactor (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ≤ 0 then 0
  else s *
    (∫ κ in (0 : ℝ)..1,
      Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ (b - 1) * h κ) /
    (∫ κ in (0 : ℝ)..1,
      Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)

theorem shrinkageFactor_def (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) :
    shrinkageFactor p a b h = fun s ↦
      if s ≤ 0 then 0
      else s *
        (∫ κ in (0 : ℝ)..1,
          Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ (b - 1) * h κ) /
        (∫ κ in (0 : ℝ)..1,
          Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ) :=
  rfl

@[simp]
theorem shrinkageFactor_apply (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) (s : ℝ) :
    shrinkageFactor p a b h s =
      if s ≤ 0 then 0
      else s *
        (∫ κ in (0 : ℝ)..1,
          Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ (b - 1) * h κ) /
        (∫ κ in (0 : ℝ)..1,
          Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ) :=
  rfl

theorem shrinkageFactor_of_nonpos (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) {s : ℝ} (hs : s ≤ 0) :
    shrinkageFactor p a b h s = 0 :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd hs hnot

theorem shrinkageFactor_of_pos (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    shrinkageFactor p a b h s =
      s *
        (∫ κ in (0 : ℝ)..1,
          Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ (b - 1) * h κ) /
        (∫ κ in (0 : ℝ)..1,
          Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ) :=
  ite_eq_right_iff.mpr fun hle ↦ absurd hs hle.not_gt

/-- The (generalized) Bayes estimator `\hat{\beta}(y) = (1 - \phi(\|y\|^2)/\|y\|^2) y`
with respect to the prior `\pi(\kappa)`. -/
@[expose] noncomputable def bayesEstimator (p : ℕ) (a b : ℝ) (h : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  (1 - shrinkageFactor p a b h (‖y‖ ^ 2) / ‖y‖ ^ 2) • y

theorem bayesEstimator_def (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) :
    bayesEstimator p a b h = fun y ↦
      (1 - shrinkageFactor p a b h (‖y‖ ^ 2) / ‖y‖ ^ 2) • y :=
  rfl

@[simp]
theorem bayesEstimator_apply (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin p)) :
    bayesEstimator p a b h y = (1 - shrinkageFactor p a b h (‖y‖ ^ 2) / ‖y‖ ^ 2) • y :=
  rfl

theorem bayesEstimator_zero (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) :
    bayesEstimator p a b h 0 = 0 := by
  simp

theorem bayesEstimator_eq_ratio_smul (p : ℕ) (a b : ℝ) (h : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) :
    bayesEstimator p a b h y =
      (1 -
        (∫ κ in (0 : ℝ)..1,
          Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ (b - 1) * h κ) /
        (∫ κ in (0 : ℝ)..1,
          Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) *
            (1 - κ) ^ (b - 1) * h κ)) •
        y := by
  by_cases hy : y = 0
  · subst hy
    simp
  · have hnorm : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
    rw [bayesEstimator_apply, shrinkageFactor_of_pos p a b h hnorm]
    congr 2
    field_simp [hnorm.ne']

/-- Frequentist quadratic risk `E_\beta[\|\delta(Y) - \beta\|^2]` for `Y \sim N_p(\beta, I_p)`. -/
@[expose] noncomputable def quadraticRisk (p : ℕ)
    (δ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∫ y, ‖δ y - β‖ ^ 2
    ∂(ProbabilityTheory.multivariateGaussian β (1 : Matrix (Fin p) (Fin p) ℝ))

theorem quadraticRisk_def (p : ℕ)
    (δ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) :
    quadraticRisk p δ = fun β ↦
      ∫ y, ‖δ y - β‖ ^ 2
        ∂(ProbabilityTheory.multivariateGaussian β (1 : Matrix (Fin p) (Fin p) ℝ)) :=
  rfl

@[simp]
theorem quadraticRisk_apply (p : ℕ)
    (δ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) :
    quadraticRisk p δ β =
      ∫ y, ‖δ y - β‖ ^ 2
        ∂(ProbabilityTheory.multivariateGaussian β (1 : Matrix (Fin p) (Fin p) ℝ)) :=
  rfl

/-- Minimaxity of an estimator `\delta : \mathbb{R}^p \to \mathbb{R}^p` under quadratic loss
for `Y \sim N_p(\beta, I_p)`: integrable squared error and risk bounded above by `p` for all
`\beta \in \mathbb{R}^p`. -/
@[expose] def IsMinimaxGaussianMean (p : ℕ)
    (δ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) : Prop :=
  (∀ β, MeasureTheory.Integrable (fun y ↦ ‖δ y - β‖ ^ 2)
    (ProbabilityTheory.multivariateGaussian β (1 : Matrix (Fin p) (Fin p) ℝ))) ∧
  ∀ β, quadraticRisk p δ β ≤ p

@[simp]
theorem isMinimaxGaussianMean_iff (p : ℕ)
    (δ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) :
    IsMinimaxGaussianMean p δ ↔
      (∀ β, MeasureTheory.Integrable (fun y ↦ ‖δ y - β‖ ^ 2)
        (ProbabilityTheory.multivariateGaussian β (1 : Matrix (Fin p) (Fin p) ℝ))) ∧
      ∀ β, quadraticRisk p δ β ≤ p :=
  Iff.rfl

/-! ### Logarithmic-derivative functionals `H`, `H_1`, and `H_2` -/

/-- Logarithmic-derivative ratio `H(\kappa) = \kappa h'(\kappa)/h(\kappa)`, set to `0` at
`\kappa = 0` in agreement with `\lim_{\kappa \to 0^+} \kappa h'(\kappa)/h(\kappa) = 0`. -/
@[expose] noncomputable def logDerivRatio (h : ℝ → ℝ) (κ : ℝ) : ℝ :=
  if κ = 0 then 0 else κ * deriv h κ / h κ

theorem logDerivRatio_def (h : ℝ → ℝ) :
    logDerivRatio h = fun κ ↦ if κ = 0 then 0 else κ * deriv h κ / h κ :=
  rfl

@[simp]
theorem logDerivRatio_apply (h : ℝ → ℝ) (κ : ℝ) :
    logDerivRatio h κ = if κ = 0 then 0 else κ * deriv h κ / h κ :=
  rfl

theorem logDerivRatio_zero (h : ℝ → ℝ) : logDerivRatio h 0 = 0 :=
  ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0

theorem logDerivRatio_of_ne_zero (h : ℝ → ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    logDerivRatio h κ = κ * deriv h κ / h κ :=
  ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hκ

theorem logDerivRatio_const_one (κ : ℝ) : logDerivRatio (fun _ ↦ 1) κ = 0 := by
  by_cases hκ : κ = 0 <;> simp [hκ]

/-- Running infimum `H_1(\kappa) = \inf_{t \in [0, \kappa]} H(t)` of
`H = \mathrm{logDerivRatio}\ h`. -/
@[expose] noncomputable def runningInfH (h : ℝ → ℝ) (κ : ℝ) : ℝ :=
  sInf (logDerivRatio h '' Set.Icc 0 κ)

theorem runningInfH_def (h : ℝ → ℝ) :
    runningInfH h = fun κ ↦ sInf (logDerivRatio h '' Set.Icc 0 κ) :=
  rfl

@[simp]
theorem runningInfH_apply (h : ℝ → ℝ) (κ : ℝ) :
    runningInfH h κ = sInf (logDerivRatio h '' Set.Icc 0 κ) :=
  rfl

theorem runningInfH_zero (h : ℝ → ℝ) : runningInfH h 0 = 0 := by
  simp

/-- Non-negative excess `H_2(\kappa) = H(\kappa) - H_1(\kappa)`. -/
@[expose] noncomputable def excessH (h : ℝ → ℝ) (κ : ℝ) : ℝ :=
  logDerivRatio h κ - runningInfH h κ

theorem excessH_def (h : ℝ → ℝ) :
    excessH h = fun κ ↦ logDerivRatio h κ - runningInfH h κ :=
  rfl

@[simp]
theorem excessH_apply (h : ℝ → ℝ) (κ : ℝ) :
    excessH h κ = logDerivRatio h κ - runningInfH h κ :=
  rfl

theorem excessH_zero (h : ℝ → ℝ) : excessH h 0 = 0 := by
  simp

end Papers.arxiv_2308_09339
