module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gladwin James V., Thomas Xavier, Nicy
   Sebastian, "Stress-strength reliability estimation for type-1 pathway generated exponential
   distribution with applications to AIDS incubation time", arXiv:2303.05060 (v1),
   https://arxiv.org/abs/2303.05060v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.StochasticOrder
public import PaperLib.Statistics.Survival.Orderings
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Moments.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2303_05060.Distribution

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Distributional Properties of the PGE-1 Distribution

Moment generating function (Euler Beta integral representation and ascending-Pochhammer series
expansion), likelihood-ratio ordering, first-order stochastic dominance, and stress-strength
reliability $R = \mathbb{P}(X > Y)$ for the Type-1 Pathway Generated Exponential
($\mathrm{PGE\text{-}1}$) distribution.

## Main declarations

- `Papers.arxiv_2303_05060.pge1MgfTerm`: $k$-th summand of the series expansion of the
  $\mathrm{PGE\text{-}1}$ moment generating function in terms of ascending Pochhammer symbols and
  Euler Beta functions.
- `Papers.arxiv_2303_05060.mgf_pge1Measure_eq_integral_Ioo`: Euler-type integral representation
  of `ProbabilityTheory.mgf id (pge1Measure a δ lam η q) t` on `(0, 1)` obtained by the change of
  variables $u = a(1-q)(1 - e^{-\lambda x})^\delta$.
- `Papers.arxiv_2303_05060.hasSum_pge1MgfTerm`: convergent infinite series representation of
  `ProbabilityTheory.mgf id (pge1Measure a δ lam η q) t` for all $t \in \mathbb{R}$.
- `Papers.arxiv_2303_05060.pge1Pdf_div_pge1Pdf` and
  `Papers.arxiv_2303_05060.hasDerivAt_pge1Pdf_div_pge1Pdf`: likelihood ratio and its exact
  derivative on $(0, b)$ for two $\mathrm{PGE\text{-}1}$ densities sharing
  $(a, \delta, \lambda, q)$.
- `Papers.arxiv_2303_05060.isLikelihoodRatioDominated_pge1Pdf` and
  `Papers.arxiv_2303_05060.stochOrderLe_pge1Measure`: likelihood-ratio dominance and
  first-order stochastic dominance between $\mathrm{PGE\text{-}1}(a, \delta, \lambda, \eta_1, q)$
  and $\mathrm{PGE\text{-}1}(a, \delta, \lambda, \eta_2, q)$ when $\eta_2 \le \eta_1$ (with the
  companion $\eta_1 \le \eta_2$ statements `isLikelihoodRatioDominated_pge1Pdf_of_le` and
  `stochOrderLe_pge1Measure_of_le`).
- `Papers.arxiv_2303_05060.integral_pge1Pdf_mul_pge1Cdf_eq_stressStrength` and
  `Papers.arxiv_2303_05060.prob_gt_pge1Measure_eq_stressStrength`: exact closed-form
  stress-strength reliability $\mathbb{P}(Y < X) = (\eta_2 + 1 - q)/(\eta_1 + \eta_2 + 2(1 - q))$
  for independent $\mathrm{PGE\text{-}1}$ strength $X$ and stress $Y$.

## Source correspondence

Compiled from `TPE.tex` (`arXiv:2303.05060v1`):
- Section 2.1 (Moment generating function): `pge1MgfTerm`, `mgf_pge1Measure_eq_integral_Ioo`,
  `hasSum_pge1MgfTerm`.
- Section 2.2 (Stochastic ordering): `pge1Pdf_div_pge1Pdf`, `hasDerivAt_pge1Pdf_div_pge1Pdf`,
  `isLikelihoodRatioDominated_pge1Pdf`, `stochOrderLe_pge1Measure`,
  `isLikelihoodRatioDominated_pge1Pdf_of_le`, `stochOrderLe_pge1Measure_of_le`.
- Section 2.3 (Stress-strength reliability, Equation `\label{R}`):
  `integral_pge1Pdf_mul_pge1Cdf_eq_stressStrength`, `prob_gt_pge1Measure_eq_stressStrength`.

## Formalization Notes

- Section 2.1 (unnumbered MGF equations): changing variables
  $u = a(1-q)(1 - e^{-\lambda x})^\delta$ divides $f(x)$ by
  $\mathrm{d}u/\mathrm{d}x = a(1-q)\delta\lambda e^{-\lambda x}(1 - e^{-\lambda x})^{\delta-1}$,
  yielding the prefactor $(\eta + 1 - q)/(1 - q)$ rather than $(\eta + 1 - q)$ or
  $(\eta + 1 - q) / (a(1-q))^{-1/\delta}$.
- Section 2.2 (unnumbered likelihood-ratio derivative and ordering conclusion): differentiating
  $[1 - a(1-q)(1 - e^{-\lambda x})^\delta]^{(\eta_1 - \eta_2)/(1 - q)}$ introduces both a minus
  sign (turning $\eta_1 - \eta_2$ into $\eta_2 - \eta_1$) and the exponent
  $(\eta_1 - \eta_2)/(1 - q) - 1$; consequently $\eta_1 \le \eta_2$ makes $f_X / g_Y$ increasing
  ($Y \le_{\mathrm{lr}} X$ and $Y \le_{\mathrm{st}} X$), whereas $\eta_2 \le \eta_1$ yields
  $X \le_{\mathrm{lr}} Y$ and $X \le_{\mathrm{st}} Y$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2303_05060

/-! ### Section 2.1: Moment generating function -/

/-- The `k`-th term in the ascending-Pochhammer / Euler-Beta series expansion of the moment
generating function `M_X(t) = E[exp (t * X)]` of `PGE-1(a, δ, lam, η, q)`. -/
noncomputable def pge1MgfTerm (a δ lam η q t : ℝ) (k : ℕ) : ℝ :=
  ((η + 1 - q) / (1 - q)) * ((ascPochhammer ℝ k).eval (t / lam) / (k.factorial : ℝ)) *
    (a * (1 - q)) ^ (-(k : ℝ) / δ) *
    ProbabilityTheory.beta ((k : ℝ) / δ + 1) (η / (1 - q) + 1)

/-- Definitional unfolding of `pge1MgfTerm`. -/
theorem pge1MgfTerm_def (a δ lam η q t : ℝ) :
    pge1MgfTerm a δ lam η q t = fun k ↦
      ((η + 1 - q) / (1 - q)) * ((ascPochhammer ℝ k).eval (t / lam) / (k.factorial : ℝ)) *
        (a * (1 - q)) ^ (-(k : ℝ) / δ) *
        ProbabilityTheory.beta ((k : ℝ) / δ + 1) (η / (1 - q) + 1) := by rfl

/-- Evaluation formula for `pge1MgfTerm`. -/
@[simp]
theorem pge1MgfTerm_apply (a δ lam η q t : ℝ) (k : ℕ) :
    pge1MgfTerm a δ lam η q t k =
      ((η + 1 - q) / (1 - q)) * ((ascPochhammer ℝ k).eval (t / lam) / (k.factorial : ℝ)) *
        (a * (1 - q)) ^ (-(k : ℝ) / δ) *
        ProbabilityTheory.beta ((k : ℝ) / δ + 1) (η / (1 - q) + 1) := by rfl

private lemma descPochhammer_smeval_int_eq_eval (s : ℝ) (k : ℕ) :
    (descPochhammer ℤ k).smeval s = (descPochhammer ℝ k).eval s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast]
    simp

private lemma ring_choose_eq_ascPochhammer_div (s : ℝ) (k : ℕ) :
    Ring.choose (s + k - 1) k = (ascPochhammer ℝ k).eval s / (k.factorial : ℝ) := by
  rw [Ring.choose_eq_smul, smul_eq_mul, inv_mul_eq_div, descPochhammer_smeval_int_eq_eval,
    descPochhammer_eval_eq_ascPochhammer]
  ring_nf

private lemma pge1Subst_mapsTo {a δ lam q x : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam)
    (hq : q < 1) (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx : x ∈ Set.Ioo (0 : ℝ) (pge1UpperBound a δ lam q)) :
    a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ ∈ Set.Ioo (0 : ℝ) 1 := by
  have haq : 0 < a * (1 - q) := mul_pos ha (sub_pos.mpr hq)
  have hu : 0 < 1 - Real.exp (-lam * x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hx.1]))
  have hbase := (pge1Base_pos_and_lt_one ha hδ hlam hq htrunc hx.1 hx.2).1
  exact ⟨mul_pos haq (Real.rpow_pos_of_pos hu δ), by linarith⟩

private lemma pge1Subst_left_inv {a δ lam q x : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam)
    (hq : q < 1) (hx0 : 0 < x) :
    -(1 / lam) * Real.log
      (1 - ((a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) / (a * (1 - q))) ^ (1 / δ)) = x := by
  have haq : 0 < a * (1 - q) := mul_pos ha (sub_pos.mpr hq)
  have hu : 0 < 1 - Real.exp (-lam * x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  rw [mul_div_cancel_left₀ _ haq.ne', ← Real.rpow_mul hu.le, mul_one_div_cancel hδ.ne',
    Real.rpow_one, sub_sub_cancel, Real.log_exp]
  field_simp [hlam.ne']

private lemma pge1Subst_surjOn {a δ lam q u : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam)
    (hq : q < 1) (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    let x := -(1 / lam) * Real.log (1 - (u / (a * (1 - q))) ^ (1 / δ))
    x ∈ Set.Ioo (0 : ℝ) (pge1UpperBound a δ lam q) ∧
      a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ = u := by
  intro x
  have haq : 0 < a * (1 - q) := mul_pos ha (sub_pos.mpr hq)
  have hr_pos : 0 < (u / (a * (1 - q))) ^ (1 / δ) :=
    Real.rpow_pos_of_pos (div_pos hu.1 haq) _
  have hr_lt : (u / (a * (1 - q))) ^ (1 / δ) < (a * (1 - q)) ^ (-(1 / δ)) := by
    have hdiv : u / (a * (1 - q)) < (a * (1 - q))⁻¹ := by
      rw [div_eq_mul_inv]
      simpa using mul_lt_mul_of_pos_right hu.2 (inv_pos.mpr haq)
    calc (u / (a * (1 - q))) ^ (1 / δ)
        < ((a * (1 - q))⁻¹) ^ (1 / δ) :=
          Real.rpow_lt_rpow (div_pos hu.1 haq).le hdiv (one_div_pos.mpr hδ)
      _ = ((a * (1 - q)) ^ (-1 : ℝ)) ^ (1 / δ) := by rw [Real.rpow_neg_one]
      _ = (a * (1 - q)) ^ (-(1 / δ)) := by
          rw [← Real.rpow_mul haq.le]; congr 1; ring
  have h1r_pos : 0 < 1 - (u / (a * (1 - q))) ^ (1 / δ) := by linarith
  have h1m_pos : 0 < 1 - (a * (1 - q)) ^ (-(1 / δ)) := sub_pos.mpr htrunc
  have hx0 : 0 < x := by
    have hlog_neg : Real.log (1 - (u / (a * (1 - q))) ^ (1 / δ)) < 0 :=
      Real.log_neg h1r_pos (by linarith)
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (one_div_pos.mpr hlam)) hlog_neg
  have hxb : x < pge1UpperBound a δ lam q := by
    rw [pge1UpperBound_def]
    have hlog_lt : Real.log (1 - (a * (1 - q)) ^ (-(1 / δ))) <
        Real.log (1 - (u / (a * (1 - q))) ^ (1 / δ)) :=
      Real.log_lt_log h1m_pos (by linarith)
    exact mul_lt_mul_of_neg_left hlog_lt (neg_lt_zero.mpr (one_div_pos.mpr hlam))
  refine ⟨⟨hx0, hxb⟩, ?_⟩
  have hexp : Real.exp (-lam * x) = 1 - (u / (a * (1 - q))) ^ (1 / δ) := by
    have harg : -lam * x = Real.log (1 - (u / (a * (1 - q))) ^ (1 / δ)) := by
      dsimp [x]
      field_simp [hlam.ne']
    rw [harg, Real.exp_log h1r_pos]
  rw [hexp, sub_sub_cancel, ← Real.rpow_mul (div_pos hu.1 haq).le, one_div_mul_cancel hδ.ne',
    Real.rpow_one, mul_div_cancel₀ _ haq.ne']

/-- Euler-type integral representation of the `PGE-1` moment generating function on `(0, 1)`
obtained via the substitution `u = a * (1 - q) * (1 - exp (-lam * x)) ^ δ`. -/
theorem mgf_pge1Measure_eq_integral_Ioo {a δ lam η q : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hlam : 0 < lam) (hη : 0 < η) (hq : q < 1) (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (t : ℝ) :
    ProbabilityTheory.mgf id (pge1Measure a δ lam η q) t =
      ((η + 1 - q) / (1 - q)) *
        ∫ u in Set.Ioo (0 : ℝ) 1,
          (1 - (u / (a * (1 - q))) ^ (1 / δ)) ^ (-t / lam) * (1 - u) ^ (η / (1 - q)) := by
  set b := pge1UpperBound a δ lam q
  have haq : 0 < a * (1 - q) := mul_pos ha (sub_pos.mpr hq)
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hmgf_dens : ProbabilityTheory.mgf id (pge1Measure a δ lam η q) t =
      ∫ x, pge1Pdf a δ lam η q x * Real.exp (t * x) := by
    rw [ProbabilityTheory.mgf, pge1Measure_def,
      integral_withDensity_eq_integral_toReal_smul
        (measurable_pge1Pdf a δ lam η q).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (pge1Pdf_nonneg ha hδ hlam hη hq htrunc x), smul_eq_mul, id]
  have hsupp : ∫ x, pge1Pdf a δ lam η q x * Real.exp (t * x) =
      ∫ x in Set.Ioo (0 : ℝ) b, pge1Pdf a δ lam η q x * Real.exp (t * x) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    have hnot : ¬ (0 < x ∧ x < b) := fun h ↦ hx h
    rw [pge1Pdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul]
  let φ : ℝ → ℝ := fun x ↦ a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ
  let φ' : ℝ → ℝ := fun x ↦
    a * (1 - q) * δ * lam * Real.exp (-lam * x) * (1 - Real.exp (-lam * x)) ^ (δ - 1)
  have hφ_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivWithinAt φ (φ' x) (Set.Ioo 0 b) x := by
    intro x hx
    have hu : 0 < 1 - Real.exp (-lam * x) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hx.1]))
    have hd_u : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-lam * s)) (lam * Real.exp (-lam * x)) x := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam * 1) x :=
        (hasDerivAt_id x).const_mul (-lam)
      exact (hd1.exp.const_sub 1).congr_deriv (by ring)
    have hd_pow := hd_u.rpow_const (p := δ) (Or.inl hu.ne')
    exact ((hd_pow.const_mul (a * (1 - q))).congr_deriv (by dsimp [φ']; ring)).hasDerivWithinAt
  have hφ_inj : InjOn φ (Set.Ioo (0 : ℝ) b) := fun x hx y hy hxy ↦ by
    have h1 := pge1Subst_left_inv ha hδ hlam hq hx.1
    have h2 := pge1Subst_left_inv ha hδ hlam hq hy.1
    dsimp [φ] at hxy
    rw [← h1, ← h2, hxy]
  have hφ_img : φ '' Set.Ioo (0 : ℝ) b = Set.Ioo (0 : ℝ) 1 := by
    ext u
    refine ⟨?_, fun hu ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact pge1Subst_mapsTo ha hδ hlam hq htrunc hx
    · obtain ⟨hx, hφx⟩ := pge1Subst_surjOn ha hδ hlam hq htrunc hu
      exact ⟨_, hx, hφx⟩
  let g : ℝ → ℝ := fun u ↦
    (1 - (u / (a * (1 - q))) ^ (1 / δ)) ^ (-t / lam) * (1 - u) ^ (η / (1 - q))
  have hchange := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hφ_deriv hφ_inj g
  rw [hφ_img] at hchange
  rw [hmgf_dens, hsupp, hchange, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hu : 0 < 1 - Real.exp (-lam * x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hx.1]))
  have hφ'_pos : 0 < φ' x := by
    dsimp [φ']
    positivity
  have hgφ : g (φ x) = Real.exp (t * x) *
      (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) ^ (η / (1 - q)) := by
    dsimp [g, φ]
    rw [mul_div_cancel_left₀ _ haq.ne', ← Real.rpow_mul hu.le, mul_one_div_cancel hδ.ne',
      Real.rpow_one, sub_sub_cancel, ← Real.exp_mul]
    congr 2
    field_simp [hlam.ne']
  rw [smul_eq_mul, abs_of_pos hφ'_pos, hgφ, pge1Pdf_apply]
  split_ifs with h
  · dsimp [φ']
    have hcoef : ((η + 1 - q) / (1 - q)) * (a * (1 - q)) = (η + 1 - q) * a := by
      field_simp [h1q]
    calc (η + 1 - q) * a * δ * lam * Real.exp (-lam * x) * (1 - Real.exp (-lam * x)) ^ (δ - 1) *
          (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) ^ (η / (1 - q)) * Real.exp (t * x)
        = ((η + 1 - q) * a) * δ * lam * Real.exp (-lam * x) * (1 - Real.exp (-lam * x)) ^ (δ - 1) *
            (Real.exp (t * x) *
              (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) ^ (η / (1 - q))) := by ring
      _ = (η + 1 - q) / (1 - q) *
            (a * (1 - q) * δ * lam * Real.exp (-lam * x) * (1 - Real.exp (-lam * x)) ^ (δ - 1) *
              (Real.exp (t * x) *
                (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) ^ (η / (1 - q)))) := by
            rw [← hcoef]; ring
  · exact absurd hx h

/-- Series expansion of the moment generating function of `PGE-1(a, δ, lam, η, q)` in terms of
ascending Pochhammer symbols and Euler Beta functions, valid for all `t : ℝ`. -/
theorem hasSum_pge1MgfTerm {a δ lam η q : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam)
    (hη : 0 < η) (hq : q < 1) (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1) (t : ℝ) :
    HasSum (pge1MgfTerm a δ lam η q t) (ProbabilityTheory.mgf id (pge1Measure a δ lam η q) t) := by
  set c := a * (1 - q)
  set r₀ := c ^ (-(1 / δ))
  have hc : 0 < c := mul_pos ha (sub_pos.mpr hq)
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hc _
  have hbeta_pos : 0 < η / (1 - q) + 1 := by
    have : 0 < η / (1 - q) := div_pos hη h1q
    linarith
  let r : ℝ → ℝ := fun u ↦ (u / c) ^ (1 / δ)
  have hr_bounds : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < r u ∧ r u < r₀ := by
    intro u hu
    refine ⟨Real.rpow_pos_of_pos (div_pos hu.1 hc) _, ?_⟩
    have hdiv : u / c < c⁻¹ := by
      rw [div_eq_mul_inv]
      simpa using mul_lt_mul_of_pos_right hu.2 (inv_pos.mpr hc)
    calc (u / c) ^ (1 / δ)
        < (c⁻¹) ^ (1 / δ) := Real.rpow_lt_rpow (div_pos hu.1 hc).le hdiv (one_div_pos.mpr hδ)
      _ = (c ^ (-1 : ℝ)) ^ (1 / δ) := by rw [Real.rpow_neg_one]
      _ = r₀ := by dsimp [r₀]; rw [← Real.rpow_mul hc.le]; congr 1; ring
  let F : ℕ → ℝ → ℝ := fun k u ↦
    ((ascPochhammer ℝ k).eval (t / lam) / (k.factorial : ℝ)) * (r u) ^ k *
      (1 - u) ^ (η / (1 - q))
  have hF_pow : ∀ (k : ℕ) {u : ℝ}, 0 < u →
      (r u) ^ k = c ^ (-(k : ℝ) / δ) * u ^ ((k : ℝ) / δ) := by
    intro k u hu
    dsimp [r]
    rw [← Real.rpow_natCast ((u / c) ^ (1 / δ)) k, ← Real.rpow_mul (div_pos hu hc).le,
      Real.div_rpow hu.le hc.le, div_eq_mul_inv, ← Real.rpow_neg hc.le, mul_comm]
    congr 1
    · congr 1; ring
    · congr 1; ring
  have hF_int_eq : ∀ k : ℕ,
      ∫ u in Set.Ioo (0 : ℝ) 1, F k u =
        ((ascPochhammer ℝ k).eval (t / lam) / (k.factorial : ℝ)) * c ^ (-(k : ℝ) / δ) *
          ProbabilityTheory.beta ((k : ℝ) / δ + 1) (η / (1 - q) + 1) := by
    intro k
    have hk_pos : 0 < (k : ℝ) / δ + 1 := by
      have : 0 ≤ (k : ℝ) / δ := div_nonneg (Nat.cast_nonneg k) hδ.le
      linarith
    have hcongr : Set.EqOn (F k)
        (fun u : ℝ ↦ (((ascPochhammer ℝ k).eval (t / lam) / (k.factorial : ℝ)) *
          c ^ (-(k : ℝ) / δ)) * (u ^ (((k : ℝ) / δ + 1) - 1) *
            (1 - u) ^ ((η / (1 - q) + 1) - 1))) (Set.Ioo 0 1) := by
      intro u hu
      dsimp [F]
      rw [hF_pow k hu.1, add_sub_cancel_right, add_sub_cancel_right]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le zero_le_one,
      TauCeti.integral_rpow_mul_one_sub_rpow hk_pos hbeta_pos]
  have hF_integrable : ∀ k : ℕ, IntegrableOn (F k) (Set.Ioo (0 : ℝ) 1) volume := by
    intro k
    have hk_pos : 0 < (k : ℝ) / δ + 1 := by
      have : 0 ≤ (k : ℝ) / δ := div_nonneg (Nat.cast_nonneg k) hδ.le
      linarith
    have hbeta_int : IntegrableOn
        (fun u : ℝ ↦ u ^ (((k : ℝ) / δ + 1) - 1) * (1 - u) ^ ((η / (1 - q) + 1) - 1))
        (Set.Ioo 0 1) :=
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hk_pos, hbeta_pos⟩
    have hscaled_int : IntegrableOn
        (fun u : ℝ ↦ (((ascPochhammer ℝ k).eval (t / lam) / (k.factorial : ℝ)) *
          c ^ (-(k : ℝ) / δ)) *
          (u ^ (((k : ℝ) / δ + 1) - 1) * (1 - u) ^ ((η / (1 - q) + 1) - 1)))
        (Set.Ioo 0 1) :=
      hbeta_int.const_mul _
    refine hscaled_int.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    dsimp [F]
    rw [hF_pow k hu.1, add_sub_cancel_right, add_sub_cancel_right]
    ring
  have hfps := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (t / lam)
  have hF_summable_norm : Summable fun k : ℕ ↦ ∫ u in Set.Ioo (0 : ℝ) 1, ‖F k u‖ := by
    let r₁ : ℝ := (r₀ + 1) / 2
    have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
    have hr₀_lt_r₁ : r₀ < r₁ := by dsimp [r₁]; linarith
    have hr₁_lt_one : r₁ < 1 := by dsimp [r₁]; linarith
    have hr₁_mem : r₁ ∈ Metric.eball (0 : ℝ) 1 := by
      rw [Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_one, Real.dist_eq, sub_zero,
        abs_of_pos hr₁_pos]
      exact hr₁_lt_one
    have hsum_r₁ : Summable fun k : ℕ ↦ Ring.choose (t / lam + k - 1) k * r₁ ^ k := by
      have hs := (hfps.hasSum hr₁_mem).summable
      refine hs.congr fun k ↦ ?_
      simp [FormalMultilinearSeries.ofScalars, mul_comm]
    obtain ⟨C, hC⟩ := hsum_r₁.norm.tendsto_atTop_zero.bddAbove_range
    have hratio_nonneg : 0 ≤ r₀ / r₁ := div_nonneg hr₀_pos.le hr₁_pos.le
    have hratio_lt : r₀ / r₁ < 1 := (div_lt_one hr₁_pos).mpr hr₀_lt_r₁
    have hsum_series : Summable fun k : ℕ ↦ |Ring.choose (t / lam + k - 1) k| * r₀ ^ k := by
      refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
        ((summable_geometric_of_lt_one hratio_nonneg hratio_lt).mul_left C)
      have hpow_eq : r₀ ^ k = r₁ ^ k * (r₀ / r₁) ^ k := by
        rw [← mul_pow, mul_div_cancel₀ _ hr₁_pos.ne']
      have hterm_eq : |Ring.choose (t / lam + k - 1) k| * r₀ ^ k =
          ‖Ring.choose (t / lam + k - 1) k * r₁ ^ k‖ * (r₀ / r₁) ^ k := by
        rw [hpow_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr₁_pos k), mul_assoc]
      rw [hterm_eq]
      exact mul_le_mul_of_nonneg_right (hC ⟨k, rfl⟩) (pow_nonneg hratio_nonneg k)
    have hbase_int : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (η / (1 - q))) (Set.Ioo (0 : ℝ) 1) := by
      simpa using TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨zero_lt_one, hbeta_pos⟩
    refine Summable.of_nonneg_of_le
      (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hsum_series.mul_right (∫ u in Set.Ioo (0 : ℝ) 1, (1 - u) ^ (η / (1 - q))))
    have hle_on : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        ‖F k u‖ ≤ (|Ring.choose (t / lam + k - 1) k| * r₀ ^ k) * (1 - u) ^ (η / (1 - q)) := by
      intro u hu
      obtain ⟨hru0, hru_lt⟩ := hr_bounds u hu
      have h1u : 0 ≤ (1 - u) ^ (η / (1 - q)) := Real.rpow_nonneg (by linarith [hu.2]) _
      dsimp [F]
      rw [← ring_choose_eq_ascPochhammer_div, abs_mul, abs_mul,
        abs_of_nonneg (pow_nonneg hru0.le k), abs_of_nonneg h1u]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hru0.le hru_lt.le k) (abs_nonneg _)) h1u
    calc ∫ u in Set.Ioo (0 : ℝ) 1, ‖F k u‖
        ≤ ∫ u in Set.Ioo (0 : ℝ) 1,
            (|Ring.choose (t / lam + k - 1) k| * r₀ ^ k) * (1 - u) ^ (η / (1 - q)) :=
          setIntegral_mono_on (hF_integrable k).norm (hbase_int.const_mul _) measurableSet_Ioo
            hle_on
      _ = (|Ring.choose (t / lam + k - 1) k| * r₀ ^ k) *
            ∫ u in Set.Ioo (0 : ℝ) 1, (1 - u) ^ (η / (1 - q)) := integral_const_mul _ _
  have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) hF_integrable hF_summable_norm
  have hae_sum :
      (fun u ↦ ∑' k : ℕ, F k u) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun u ↦ (1 - r u) ^ (-t / lam) * (1 - u) ^ (η / (1 - q)) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    refine ae_of_all _ fun u hu ↦ ?_
    obtain ⟨hru0, hru_lt⟩ := hr_bounds u hu
    have hru_mem : r u ∈ Metric.eball (0 : ℝ) 1 := by
      rw [Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_one, Real.dist_eq, sub_zero,
        abs_of_pos hru0]
      exact hru_lt.trans htrunc
    have hs_u : HasSum (fun k : ℕ ↦ Ring.choose (t / lam + k - 1) k * (r u) ^ k)
        (1 / (1 - r u) ^ (t / lam)) := by
      simpa [FormalMultilinearSeries.ofScalars, mul_comm] using hfps.hasSum hru_mem
    have h1r_pos : 0 < 1 - r u := by linarith [hru_lt.trans htrunc]
    have hval : 1 / (1 - r u) ^ (t / lam) = (1 - r u) ^ (-t / lam) := by
      rw [one_div, ← Real.rpow_neg h1r_pos.le, neg_div]
    rw [hval] at hs_u
    have hs_mul := hs_u.mul_right ((1 - u) ^ (η / (1 - q)))
    have hterm_eq : (fun k : ℕ ↦ Ring.choose (t / lam + k - 1) k * (r u) ^ k *
        (1 - u) ^ (η / (1 - q))) = fun k ↦ F k u := by
      ext k
      dsimp [F]
      rw [ring_choose_eq_ascPochhammer_div]
    rw [hterm_eq] at hs_mul
    exact hs_mul.tsum_eq
  rw [integral_congr_ae hae_sum] at hswap
  have hscaled := hswap.mul_left ((η + 1 - q) / (1 - q))
  rw [← mgf_pge1Measure_eq_integral_Ioo ha hδ hlam hη hq htrunc t] at hscaled
  refine hscaled.congr_fun fun k ↦ ?_
  rw [hF_int_eq k, pge1MgfTerm_apply]
  ring

/-! ### Section 2.2: Likelihood ratio and stochastic ordering -/

/-- Ratio of two `PGE-1` probability densities with common `(a, δ, lam, q)` and shape parameters
`η₁, η₂` on the open support `(0, pge1UpperBound a δ lam q)`. -/
theorem pge1Pdf_div_pge1Pdf {a δ lam η₁ η₂ q x : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam)
    (_hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hq : q < 1) (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx0 : 0 < x) (hxb : x < pge1UpperBound a δ lam q) :
    pge1Pdf a δ lam η₁ q x / pge1Pdf a δ lam η₂ q x =
      ((η₁ + 1 - q) / (η₂ + 1 - q)) *
        (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) ^ ((η₁ - η₂) / (1 - q)) := by
  have hbase := (pge1Base_pos_and_lt_one ha hδ hlam hq htrunc hx0 hxb).1
  have hu : 0 < 1 - Real.exp (-lam * x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  have hη2q : 0 < η₂ + 1 - q := by linarith
  rw [pge1Pdf_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx0, hxb⟩ h,
    pge1Pdf_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx0, hxb⟩ h]
  set C := a * δ * lam * Real.exp (-lam * x) * (1 - Real.exp (-lam * x)) ^ (δ - 1)
  have hC : C ≠ 0 := by dsimp [C]; positivity
  set B := 1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ
  have hB2 : B ^ (η₂ / (1 - q)) ≠ 0 := (Real.rpow_pos_of_pos hbase _).ne'
  have hpow : B ^ (η₁ / (1 - q)) / B ^ (η₂ / (1 - q)) = B ^ ((η₁ - η₂) / (1 - q)) := by
    rw [← Real.rpow_sub hbase, sub_div]
  calc ((η₁ + 1 - q) * a * δ * lam * Real.exp (-lam * x) * (1 - Real.exp (-lam * x)) ^ (δ - 1) *
          B ^ (η₁ / (1 - q))) /
        ((η₂ + 1 - q) * a * δ * lam * Real.exp (-lam * x) * (1 - Real.exp (-lam * x)) ^ (δ - 1) *
          B ^ (η₂ / (1 - q)))
      = ((η₁ + 1 - q) * C * B ^ (η₁ / (1 - q))) /
          ((η₂ + 1 - q) * C * B ^ (η₂ / (1 - q))) := by dsimp [C]; ring
    _ = ((η₁ + 1 - q) / (η₂ + 1 - q)) * (B ^ (η₁ / (1 - q)) / B ^ (η₂ / (1 - q))) := by
          field_simp [hC, hη2q.ne', hB2]
    _ = ((η₁ + 1 - q) / (η₂ + 1 - q)) * B ^ ((η₁ - η₂) / (1 - q)) := by rw [hpow]

/-- Exact derivative of the `PGE-1` likelihood ratio `x ↦ pge1Pdf η₁ x / pge1Pdf η₂ x` on
`(0, pge1UpperBound a δ lam q)`. -/
theorem hasDerivAt_pge1Pdf_div_pge1Pdf {a δ lam η₁ η₂ q x : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hlam : 0 < lam) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx0 : 0 < x) (hxb : x < pge1UpperBound a δ lam q) :
    HasDerivAt (fun s ↦ pge1Pdf a δ lam η₁ q s / pge1Pdf a δ lam η₂ q s)
      (a * δ * lam * (η₂ - η₁) * ((η₁ + 1 - q) / (η₂ + 1 - q)) * Real.exp (-lam * x) *
        (1 - Real.exp (-lam * x)) ^ (δ - 1) *
        (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) ^ ((η₁ - η₂) / (1 - q) - 1)) x := by
  have hu : 0 < 1 - Real.exp (-lam * x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hbase := (pge1Base_pos_and_lt_one ha hδ hlam hq htrunc hx0 hxb).1
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hd_u : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-lam * s)) (lam * Real.exp (-lam * x)) x := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam * 1) x :=
      (hasDerivAt_id x).const_mul (-lam)
    exact (hd1.exp.const_sub 1).congr_deriv (by ring)
  have hd_pow1 := hd_u.rpow_const (p := δ) (Or.inl hu.ne')
  have hd_base := (hd_pow1.const_mul (a * (1 - q))).const_sub 1
  have hd_outer := (hd_base.rpow_const (p := (η₁ - η₂) / (1 - q)) (Or.inl hbase.ne')).const_mul
    ((η₁ + 1 - q) / (η₂ + 1 - q))
  have h_eq_nhds : (fun s ↦ pge1Pdf a δ lam η₁ q s / pge1Pdf a δ lam η₂ q s) =ᶠ[𝓝 x]
      fun s ↦ ((η₁ + 1 - q) / (η₂ + 1 - q)) *
        (1 - a * (1 - q) * (1 - Real.exp (-lam * s)) ^ δ) ^ ((η₁ - η₂) / (1 - q)) := by
    filter_upwards [Ioo_mem_nhds hx0 hxb] with s hs
    exact pge1Pdf_div_pge1Pdf ha hδ hlam hη₁ hη₂ hq htrunc hs.1 hs.2
  refine (hd_outer.congr_of_eventuallyEq h_eq_nhds).congr_deriv ?_
  have hcoef : ((η₁ - η₂) / (1 - q)) * (-(1 - q)) = η₂ - η₁ := by
    field_simp [h1q]; ring
  calc ((η₁ + 1 - q) / (η₂ + 1 - q)) *
        (-(a * (1 - q) * (lam * Real.exp (-lam * x) * δ * (1 - Real.exp (-lam * x)) ^ (δ - 1))) *
          ((η₁ - η₂) / (1 - q)) *
          (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) ^ ((η₁ - η₂) / (1 - q) - 1))
      = a * δ * lam * (((η₁ - η₂) / (1 - q)) * (-(1 - q))) * ((η₁ + 1 - q) / (η₂ + 1 - q)) *
          Real.exp (-lam * x) * (1 - Real.exp (-lam * x)) ^ (δ - 1) *
          (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) ^ ((η₁ - η₂) / (1 - q) - 1) := by ring
    _ = a * δ * lam * (η₂ - η₁) * ((η₁ + 1 - q) / (η₂ + 1 - q)) * Real.exp (-lam * x) *
          (1 - Real.exp (-lam * x)) ^ (δ - 1) *
          (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) ^ ((η₁ - η₂) / (1 - q) - 1) := by
          rw [hcoef]

/-- Likelihood-ratio dominance for `PGE-1` densities: when `η₂ ≤ η₁`,
`pge1Pdf a δ lam η₁ q` is likelihood-ratio dominated by `pge1Pdf a δ lam η₂ q`. -/
theorem isLikelihoodRatioDominated_pge1Pdf {a δ lam η₁ η₂ q : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hlam : 0 < lam) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1) (hη : η₂ ≤ η₁) :
    ProbabilityTheory.IsLikelihoodRatioDominated
      (pge1Pdf a δ lam η₁ q) (pge1Pdf a δ lam η₂ q) := by
  set S := Set.Ioo (0 : ℝ) (pge1UpperBound a δ lam q)
  refine ProbabilityTheory.isLikelihoodRatioDominated_of_monotoneOn_div (S := S)
    (pge1Pdf_nonneg ha hδ hlam hη₁ hq htrunc)
    (pge1Pdf_nonneg ha hδ hlam hη₂ hq htrunc)
    (fun x hx ↦ by
      rw [pge1Pdf_apply]
      split_ifs with h
      · exact absurd (show x ∈ S from h) hx
      · rfl)
    (fun x hx ↦ by
      rw [pge1Pdf_apply]
      split_ifs with h
      · exact absurd (show x ∈ S from h) hx
      · rfl)
    (fun x hx ↦ pge1Pdf_pos ha hδ hlam hη₁ hq htrunc hx.1 hx.2) ?_
  refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    (fun x hx ↦
      (hasDerivAt_pge1Pdf_div_pge1Pdf ha hδ hlam hη₂ hη₁ hq htrunc hx.1 hx.2).continuousAt
        |>.continuousWithinAt) ?_ ?_
  · rw [interior_Ioo]
    intro x hx
    exact (hasDerivAt_pge1Pdf_div_pge1Pdf ha hδ hlam hη₂ hη₁ hq htrunc hx.1 hx.2).differentiableAt
      |>.differentiableWithinAt
  · rw [interior_Ioo]
    intro x hx
    rw [(hasDerivAt_pge1Pdf_div_pge1Pdf ha hδ hlam hη₂ hη₁ hq htrunc hx.1 hx.2).deriv]
    have h1q : 0 < 1 - q := sub_pos.mpr hq
    have hη1q : 0 < η₁ + 1 - q := by linarith
    have hη2q : 0 < η₂ + 1 - q := by linarith
    have hu : 0 < 1 - Real.exp (-lam * x) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hx.1]))
    have hbase := (pge1Base_pos_and_lt_one ha hδ hlam hq htrunc hx.1 hx.2).1
    have hdiff : 0 ≤ η₁ - η₂ := sub_nonneg.mpr hη
    positivity

/-- First-order stochastic dominance for `PGE-1` probability measures: when `η₂ ≤ η₁`,
`StochOrderLe (pge1Measure a δ lam η₁ q) (pge1Measure a δ lam η₂ q)`. -/
theorem stochOrderLe_pge1Measure {a δ lam η₁ η₂ q : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hlam : 0 < lam) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1) (hη : η₂ ≤ η₁) :
    ProbabilityTheory.StochOrderLe (pge1Measure a δ lam η₁ q) (pge1Measure a δ lam η₂ q) := by
  let _ : IsProbabilityMeasure (pge1Measure a δ lam η₁ q) :=
    isProbabilityMeasure_pge1Measure ha hδ hlam hη₁ hq htrunc
  let _ : IsProbabilityMeasure (pge1Measure a δ lam η₂ q) :=
    isProbabilityMeasure_pge1Measure ha hδ hlam hη₂ hq htrunc
  let _ : IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (pge1Pdf a δ lam η₁ q x)) := by
    rw [← pge1Measure_def]; infer_instance
  let _ : IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (pge1Pdf a δ lam η₂ q x)) := by
    rw [← pge1Measure_def]; infer_instance
  have hsd := (isLikelihoodRatioDominated_pge1Pdf ha hδ hlam hη₁ hη₂ hq htrunc hη)
    |>.isStochasticallyDominated_volume_withDensity
      (measurable_pge1Pdf a δ lam η₁ q) (measurable_pge1Pdf a δ lam η₂ q)
  rw [← pge1Measure_def, ← pge1Measure_def] at hsd
  rw [ProbabilityTheory.stochOrderLe_iff,
    ProbabilityTheory.isStochasticallyDominated_iff_Ioi_le] at *
  intro t
  rw [ProbabilityTheory.survivalFun_eq_measureReal_Ioi,
    ProbabilityTheory.survivalFun_eq_measureReal_Ioi, measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (hsd t)

/-- Companion orientation of `isLikelihoodRatioDominated_pge1Pdf` for `η₁ ≤ η₂`, corresponding to
Section 2.2 of the source paper (`Y ≤_lr X` when `η₁ ≤ η₂`). -/
theorem isLikelihoodRatioDominated_pge1Pdf_of_le {a δ lam η₁ η₂ q : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hlam : 0 < lam) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1) (hη : η₁ ≤ η₂) :
    ProbabilityTheory.IsLikelihoodRatioDominated
      (pge1Pdf a δ lam η₂ q) (pge1Pdf a δ lam η₁ q) :=
  isLikelihoodRatioDominated_pge1Pdf ha hδ hlam hη₂ hη₁ hq htrunc hη

/-- Companion orientation of `stochOrderLe_pge1Measure` for `η₁ ≤ η₂` (`Y ≤_st X`). -/
theorem stochOrderLe_pge1Measure_of_le {a δ lam η₁ η₂ q : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hlam : 0 < lam) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1) (hη : η₁ ≤ η₂) :
    ProbabilityTheory.StochOrderLe (pge1Measure a δ lam η₂ q) (pge1Measure a δ lam η₁ q) :=
  stochOrderLe_pge1Measure ha hδ hlam hη₂ hη₁ hq htrunc hη

/-! ### Section 2.3: Stress-strength reliability `R = P(X > Y)` -/

private noncomputable def pge1StressStrengthAntideriv (a δ lam η₁ η₂ q x : ℝ) : ℝ :=
  pge1Cdf a δ lam η₁ q x -
    ((η₁ + 1 - q) / (η₁ + η₂ + 2 * (1 - q))) *
      (1 - (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) ^ ((η₁ + η₂) / (1 - q) + 2))

private lemma continuous_pge1StressStrengthAntideriv {a δ lam η₁ η₂ q : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1) :
    Continuous (pge1StressStrengthAntideriv a δ lam η₁ η₂ q) := by
  have hexp_pos : 0 < (η₁ + η₂) / (1 - q) + 2 := by
    have : 0 < (η₁ + η₂) / (1 - q) := div_pos (by linarith) (sub_pos.mpr hq)
    linarith
  have h1 : Continuous (fun x : ℝ ↦ 1 - Real.exp (-lam * x)) := by fun_prop
  have h2 : Continuous (fun x : ℝ ↦ (1 - Real.exp (-lam * x)) ^ δ) :=
    h1.rpow_const fun _ ↦ Or.inr hδ.le
  have h3 : Continuous (fun x : ℝ ↦ 1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) :=
    continuous_const.sub (continuous_const.mul h2)
  have h4 : Continuous (fun x : ℝ ↦
      (1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ) ^ ((η₁ + η₂) / (1 - q) + 2)) :=
    h3.rpow_const fun _ ↦ Or.inr hexp_pos.le
  exact (continuous_pge1Cdf ha hδ hlam hη₁ hq htrunc).sub
    (continuous_const.mul (continuous_const.sub h4))

private lemma hasDerivAt_pge1StressStrengthAntideriv {a δ lam η₁ η₂ q x : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx0 : 0 < x) (hxb : x < pge1UpperBound a δ lam q) :
    HasDerivAt (pge1StressStrengthAntideriv a δ lam η₁ η₂ q)
      (pge1Pdf a δ lam η₁ q x * pge1Cdf a δ lam η₂ q x) x := by
  have hu : 0 < 1 - Real.exp (-lam * x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hbase := (pge1Base_pos_and_lt_one ha hδ hlam hq htrunc hx0 hxb).1
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hden : η₁ + η₂ + 2 * (1 - q) ≠ 0 := by linarith [sub_pos.mpr hq]
  have hd_u : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-lam * s)) (lam * Real.exp (-lam * x)) x := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam * 1) x :=
      (hasDerivAt_id x).const_mul (-lam)
    exact (hd1.exp.const_sub 1).congr_deriv (by ring)
  have hd_pow1 := hd_u.rpow_const (p := δ) (Or.inl hu.ne')
  have hd_base := (hd_pow1.const_mul (a * (1 - q))).const_sub 1
  have hd_pow2 := hd_base.rpow_const (p := (η₁ + η₂) / (1 - q) + 2) (Or.inl hbase.ne')
  have hd_sec := (hd_pow2.const_sub 1).const_mul ((η₁ + 1 - q) / (η₁ + η₂ + 2 * (1 - q)))
  refine ((hasDerivAt_pge1Cdf ha hδ hlam hq htrunc hx0 hxb).sub hd_sec).congr_deriv ?_
  rw [pge1Pdf_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx0, hxb⟩ h,
    pge1Cdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx0),
    ite_eq_left_iff.mpr fun h ↦ absurd hxb h]
  set B := 1 - a * (1 - q) * (1 - Real.exp (-lam * x)) ^ δ
  have hexp1 : (η₁ + η₂) / (1 - q) + 2 - 1 = η₁ / (1 - q) + (η₂ / (1 - q) + 1) := by
    field_simp [h1q]; ring
  have hcoef : ((η₁ + 1 - q) / (η₁ + η₂ + 2 * (1 - q))) * (((η₁ + η₂) / (1 - q) + 2) * (1 - q)) =
      η₁ + 1 - q := by
    have hlin : ((η₁ + η₂) / (1 - q) + 2) * (1 - q) = η₁ + η₂ + 2 * (1 - q) := by
      field_simp [h1q]
    rw [hlin]
    field_simp [hden]
  rw [hexp1, Real.rpow_add hbase]
  calc (η₁ + 1 - q) * a * δ * lam * Real.exp (-lam * x) * (1 - Real.exp (-lam * x)) ^ (δ - 1) *
          B ^ (η₁ / (1 - q)) -
        ((η₁ + 1 - q) / (η₁ + η₂ + 2 * (1 - q))) *
          -(-(a * (1 - q) * (lam * Real.exp (-lam * x) * δ * (1 - Real.exp (-lam * x)) ^ (δ - 1))) *
            ((η₁ + η₂) / (1 - q) + 2) * (B ^ (η₁ / (1 - q)) * B ^ (η₂ / (1 - q) + 1)))
      = ((η₁ + 1 - q) -
          ((η₁ + 1 - q) / (η₁ + η₂ + 2 * (1 - q))) * (((η₁ + η₂) / (1 - q) + 2) * (1 - q)) *
            B ^ (η₂ / (1 - q) + 1)) *
          a * δ * lam * Real.exp (-lam * x) * (1 - Real.exp (-lam * x)) ^ (δ - 1) *
          B ^ (η₁ / (1 - q)) := by ring
    _ = (η₁ + 1 - q) * a * δ * lam * Real.exp (-lam * x) * (1 - Real.exp (-lam * x)) ^ (δ - 1) *
          B ^ (η₁ / (1 - q)) * (1 - B ^ (η₂ / (1 - q) + 1)) := by rw [hcoef]; ring

/-- Closed-form stress-strength integral `\int_0^b f_1(x) F_2(x) dx = R` for `PGE-1` distributions
sharing `(a, δ, lam, q)`. -/
theorem integral_pge1Pdf_mul_pge1Cdf_eq_stressStrength {a δ lam η₁ η₂ q : ℝ} (ha : 0 < a)
    (hδ : 0 < δ) (hlam : 0 < lam) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1) :
    ∫ x in (0 : ℝ)..pge1UpperBound a δ lam q,
        pge1Pdf a δ lam η₁ q x * pge1Cdf a δ lam η₂ q x =
      pge1StressStrength η₁ η₂ q := by
  set b := pge1UpperBound a δ lam q
  have hb : 0 < b := pge1UpperBound_pos δ ha hlam hq htrunc
  have haq : 0 < a * (1 - q) := mul_pos ha (sub_pos.mpr hq)
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  have hexp_pos : 0 < (η₁ + η₂) / (1 - q) + 2 := by
    have : 0 < (η₁ + η₂) / (1 - q) := div_pos (by linarith) h1q
    linarith
  have hnonneg : ∀ x : ℝ, 0 ≤ pge1Pdf a δ lam η₁ q x * pge1Cdf a δ lam η₂ q x := by
    intro x
    refine mul_nonneg (pge1Pdf_nonneg ha hδ hlam hη₁ hq htrunc x) ?_
    rw [← cdf_pge1Measure_eq ha hδ hlam hη₂ hq htrunc x]
    exact cdf_nonneg _ x
  rw [TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hb.le
    (continuous_pge1StressStrengthAntideriv ha hδ hlam hη₁ hη₂ hq htrunc).continuousOn
    (fun x hx ↦ hasDerivAt_pge1StressStrengthAntideriv ha hδ hlam hη₁ hη₂ hq htrunc hx.1 hx.2)
    (fun x _ ↦ hnonneg x)]
  have h0 : pge1StressStrengthAntideriv a δ lam η₁ η₂ q 0 = 0 := by
    simp [pge1StressStrengthAntideriv, pge1Cdf_apply, Real.zero_rpow hδ.ne']
  have hb_val : pge1StressStrengthAntideriv a δ lam η₁ η₂ q b = pge1StressStrength η₁ η₂ q := by
    have h1m : 0 < 1 - (a * (1 - q)) ^ (-(1 / δ)) := sub_pos.mpr htrunc
    have hexpb : Real.exp (-lam * b) = 1 - (a * (1 - q)) ^ (-(1 / δ)) := by
      have : -lam * b = Real.log (1 - (a * (1 - q)) ^ (-(1 / δ))) := by
        dsimp [b]
        rw [pge1UpperBound_def]
        field_simp [hlam.ne']
      rw [this, Real.exp_log h1m]
    have hub : 1 - Real.exp (-lam * b) = (a * (1 - q)) ^ (-(1 / δ)) := by linarith
    have hpowb : a * (1 - q) * (1 - Real.exp (-lam * b)) ^ δ = 1 := by
      rw [hub, ← Real.rpow_mul haq.le, show -(1 / δ) * δ = -1 by field_simp [hδ.ne'],
        Real.rpow_neg_one, mul_inv_cancel₀ haq.ne']
    dsimp [pge1StressStrengthAntideriv]
    rw [pge1Cdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hb),
      ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl b), hpowb, sub_self,
      Real.zero_rpow hexp_pos.ne', sub_zero, mul_one, pge1StressStrength_apply]
    have hden : η₁ + η₂ + 2 * (1 - q) ≠ 0 := by linarith
    field_simp [hden]
    ring
  rw [hb_val, h0, sub_zero]

/-- Stress-strength reliability `P(Y < X) = (η₂ + 1 - q) / (η₁ + η₂ + 2 * (1 - q))` for independent
random variables `X ~ PGE-1(a, δ, lam, η₁, q)` and `Y ~ PGE-1(a, δ, lam, η₂, q)` on any probability
space `(Ω, P)`. -/
theorem prob_gt_pge1Measure_eq_stressStrength {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    {a δ lam η₁ η₂ q : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hq : q < 1) (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (pge1Measure a δ lam η₁ q) P)
    (hY : HasLaw Y (pge1Measure a δ lam η₂ q) P) :
    P.real {ω | Y ω < X ω} = pge1StressStrength η₁ η₂ q := by
  set μ₁ := pge1Measure a δ lam η₁ q
  set μ₂ := pge1Measure a δ lam η₂ q
  let _ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_pge1Measure ha hδ hlam hη₁ hq htrunc
  let _ : IsProbabilityMeasure μ₂ := isProbabilityMeasure_pge1Measure ha hδ hlam hη₂ hq htrunc
  have hS_meas : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  have hjoint : P.map (fun ω ↦ (X ω, Y ω)) = μ₁.prod μ₂ := by
    rw [hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hX.map_eq, hY.map_eq]
  have hP_eq : P {ω | Y ω < X ω} = (μ₁.prod μ₂) {p : ℝ × ℝ | p.2 < p.1} := by
    rw [← hjoint,
      Measure.map_apply_of_aemeasurable (hX.aemeasurable.prodMk hY.aemeasurable) hS_meas]
    rfl
  have hμ₂_Iio : ∀ x : ℝ, μ₂ (Set.Iio x) = μ₂ (Set.Iic x) := by
    intro x
    have hsing : μ₂ {x} = 0 := by
      dsimp [μ₂]
      rw [pge1Measure_def, withDensity_apply _ (measurableSet_singleton x),
        Measure.restrict_eq_zero.mpr (measure_singleton x), lintegral_zero_measure]
    have hdisj : Disjoint (Set.Iio x) {x} :=
      Set.disjoint_iff.mpr fun y ⟨hy1, hy2⟩ ↦
        not_lt_of_ge (mem_singleton_iff.mp hy2).ge (mem_Iio.mp hy1)
    rw [← Set.Iio_union_right, measure_union hdisj (measurableSet_singleton x), hsing, add_zero]
  have htonelli : (μ₁.prod μ₂) {p : ℝ × ℝ | p.2 < p.1} =
      ∫⁻ x, ENNReal.ofReal (pge1Cdf a δ lam η₂ q x) ∂μ₁ := by
    rw [Measure.prod_apply hS_meas]
    refine lintegral_congr fun x ↦ ?_
    have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 < p.1} = Set.Iio x := by ext y; simp
    rw [hpre, hμ₂_Iio x, ← cdf_pge1Measure_eq ha hδ hlam hη₂ hq htrunc x,
      cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ₂ _)]
  have hint_cdf : Integrable (pge1Cdf a δ lam η₂ q) μ₁ := by
    refine Integrable.of_bound
      (continuous_pge1Cdf ha hδ hlam hη₂ hq htrunc).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ ?_)
    rw [← cdf_pge1Measure_eq ha hδ hlam hη₂ hq htrunc x, Real.norm_eq_abs,
      abs_of_nonneg (cdf_nonneg _ x)]
    exact cdf_le_one _ x
  have hreal_eq : P.real {ω | Y ω < X ω} = ∫ x, pge1Cdf a δ lam η₂ q x ∂μ₁ := by
    rw [measureReal_def, hP_eq, htonelli,
      ← ofReal_integral_eq_lintegral_ofReal hint_cdf
        (ae_of_all _ fun x ↦ by
          rw [← cdf_pge1Measure_eq ha hδ hlam hη₂ hq htrunc x]; exact cdf_nonneg _ x),
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ by
        rw [← cdf_pge1Measure_eq ha hδ hlam hη₂ hq htrunc x]; exact cdf_nonneg _ x)]
  rw [hreal_eq]
  dsimp [μ₁]
  rw [pge1Measure_def,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_pge1Pdf a δ lam η₁ q).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hprod_eq : (∫ x, (ENNReal.ofReal (pge1Pdf a δ lam η₁ q x)).toReal •
      pge1Cdf a δ lam η₂ q x) =
      ∫ x, pge1Pdf a δ lam η₁ q x * pge1Cdf a δ lam η₂ q x := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (pge1Pdf_nonneg ha hδ hlam hη₁ hq htrunc x), smul_eq_mul]
  set b := pge1UpperBound a δ lam q
  have hb : 0 < b := pge1UpperBound_pos δ ha hlam hq htrunc
  have hsupp : ∀ x ∉ Set.Ioc (0 : ℝ) b, pge1Pdf a δ lam η₁ q x * pge1Cdf a δ lam η₂ q x = 0 := by
    intro x hx
    have hnot : ¬ (0 < x ∧ x < b) := fun h ↦ hx ⟨h.1, h.2.le⟩
    rw [pge1Pdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul]
  rw [hprod_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← intervalIntegral.integral_of_le hb.le,
    integral_pge1Pdf_mul_pge1Cdf_eq_stressStrength ha hδ hlam hη₁ hη₂ hq htrunc]

end Papers.arxiv_2303_05060
