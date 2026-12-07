module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gao Huang, Song Li, Hang Xu, "Robust
   Outlier Bound Condition to Phase Retrieval with Adversarial Sparse Outliers",
   arXiv:2311.13219 (v1), https://arxiv.org/abs/2311.13219v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13219.CriticalOutlierRatio

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.CharFun

/-!
# Tighter Quantitative Enclosure for the Critical Outlier Ratio

Sharper rigorous rational enclosure `1 / 10 < criticalOutlierRatio < 13 / 100` for the unique
root $s^*$ of $\mathcal{H}^*(s) = 0$ (Proposition 1(d) at `Adversarial_PhaseLift.tex:439`):

1. `one_tenth_lt_criticalOutlierRatio`: proves `1 / 10 < criticalOutlierRatio` by decomposing
   correlated Gaussian products $(X, Y) \sim \mathcal{N}(0, \Sigma_\rho)$ into independent standard
   normals $(U, V)$ via $XY = \frac{1+\rho}{2} U^2 - \frac{1-\rho}{2} V^2$, bounding the upper tail
   moment via $|a U^2 - b V^2| \le T + (a U^2 - T)_+ + (b V^2 - T)_+$, and certifying positivity of
   $H(\rho, 1/10)$ across 14 rational subintervals of $[0, 1]$.
2. `criticalOutlierRatio_lt_thirteen_hundredths`: refines the $\rho = 1$ upper-tail threshold
   $c = 31 / 20$ from `CriticalOutlierRatio.lean` to prove `criticalOutlierRatio < 13 / 100`.

## Main declarations

* `Papers.arxiv_2311_13219.one_tenth_lt_criticalOutlierRatio`,
  `Papers.arxiv_2311_13219.criticalOutlierRatio_lt_thirteen_hundredths`.

## Source correspondence

* Section 3.1 (Proposition 1(d), `Adversarial_PhaseLift.tex:439`) of `arXiv:2311.13219v1`.

## Formalization Notes

These bounds narrow the rigorous interval for `criticalOutlierRatio` from `[10⁻⁶, 3 / 20)` to
`(1 / 10, 13 / 100)` (`0.10 < s* < 0.13`), bracketing the paper's informal numerical estimate
`s* ≈ 0.1185`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_13219

private lemma p_cb_exp_neg_half_sq_integrable (c : ℝ) :
    IntegrableOn (fun x : ℝ ↦ exp (-x ^ 2 / 2)) (Ioi c) := by
  have h1 : Integrable (fun x : ℝ ↦ exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  exact (h1.congr (Eventually.of_forall fun x ↦ by ring_nf)).integrableOn

private lemma p_cb_sq_mul_exp_neg_half_sq_integrable (c : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x ^ 2 * exp (-x ^ 2 / 2)) (Ioi c) := by
  have h1 : Integrable (fun x : ℝ ↦ x ^ 2 * exp (-(1 / 2 : ℝ) * x ^ 2)) volume := by
    simpa [mul_comm] using integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (-1 : ℝ) < 2)
  have heq : (fun x : ℝ ↦ x ^ 2 * exp (-(1 / 2 : ℝ) * x ^ 2)) =
      fun x : ℝ ↦ x ^ 2 * exp (-x ^ 2 / 2) := by
    ext x; congr 2; ring
  rw [← heq]; exact h1.integrableOn

private lemma p_cb_tendsto_rat_mul_exp {r : ℝ → ℝ} (hr : ∀ᶠ x in atTop, |r x| ≤ 1) :
    Tendsto (fun x : ℝ ↦ r x * exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
  have hexp0 : Tendsto (fun x : ℝ ↦ exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
    refine tendsto_exp_atBot.comp ?_
    rw [tendsto_atBot]
    intro b
    filter_upwards [eventually_ge_atTop (max 1 (2 * |b| + 1))] with x hx
    have h1 : 1 ≤ x := (le_max_left _ _).trans hx
    have h2 : 2 * |b| + 1 ≤ x := (le_max_right _ _).trans hx
    have hsq : x ≤ x ^ 2 := by nlinarith
    have hb : -b ≤ |b| := neg_le_abs b
    linarith
  refine squeeze_zero_norm' ?_ hexp0
  filter_upwards [hr] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_left (exp_pos _).le hx

private lemma p_cb_ibp_gauss_tail (c : ℝ) :
    ∫ x in Ioi c, x ^ 2 * exp (-x ^ 2 / 2) =
      c * exp (-c ^ 2 / 2) + ∫ x in Ioi c, exp (-x ^ 2 / 2) := by
  have hderiv : ∀ x ∈ Ici c, HasDerivAt (fun t : ℝ ↦ -t * exp (-t ^ 2 / 2))
      (x ^ 2 * exp (-x ^ 2 / 2) - exp (-x ^ 2 / 2)) x := fun x _ ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id' x).neg
    have hd2 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
      have := (((hasDerivAt_id' x).pow 2).neg).div_const 2
      exact this.congr_deriv (by ring)
    exact (hd1.mul hd2.exp).congr_deriv (by ring)
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ 2 * exp (-x ^ 2 / 2) - exp (-x ^ 2 / 2)) (Ioi c) :=
    (p_cb_sq_mul_exp_neg_half_sq_integrable c).sub (p_cb_exp_neg_half_sq_integrable c)
  have hlim : Tendsto (fun x : ℝ ↦ -x * exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
    have hpos : Tendsto (fun x : ℝ ↦ x * exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ (2 : ℝ) * x⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_inv_atTop_zero
      refine squeeze_zero' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; positivity)
        ?_ h0
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have h1 : x ^ 2 / 2 ≤ exp (x ^ 2 / 2) := by linarith [add_one_le_exp (x ^ 2 / 2)]
      rw [neg_div, exp_neg]
      have h2 := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h1) hx.le
      have h3 : x * (x ^ 2 / 2)⁻¹ = 2 * x⁻¹ := by field_simp [hx.ne']
      rwa [h3] at h2
    simpa using hpos.neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  rw [integral_sub (p_cb_sq_mul_exp_neg_half_sq_integrable c)
    (p_cb_exp_neg_half_sq_integrable c)] at hftc
  linarith

private lemma p_cb_hasDerivAt_neg_rat_exp {num den : ℝ → ℝ} {x num' den' c : ℝ}
    (hnum : HasDerivAt num num' x) (hden : HasDerivAt den den' x) (hden0 : den x ≠ 0)
    (hc : -((num' * den x - num x * den') / den x ^ 2) + (num x / den x) * x = c) :
    HasDerivAt (fun t : ℝ ↦ -(num t / den t) * exp (-t ^ 2 / 2)) (c * exp (-x ^ 2 / 2)) x := by
  have hd_rat : HasDerivAt (fun t : ℝ ↦ -(num t / den t))
      (-((num' * den x - num x * den') / den x ^ 2)) x :=
    (hnum.div hden hden0).neg
  have hd_exp : HasDerivAt (fun t : ℝ ↦ exp (-t ^ 2 / 2)) (-x * exp (-x ^ 2 / 2)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x :=
      ((((hasDerivAt_id' x).pow 2).neg).div_const 2).congr_deriv (by ring)
    exact h1.exp.congr_deriv (by ring)
  refine (hd_rat.mul hd_exp).congr_deriv ?_
  rw [← hc]; ring

private lemma p_cb_gauss_tail_le {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi c, exp (-x ^ 2 / 2) ≤ ((c ^ 2 + 2) / (c ^ 3 + 3 * c)) * exp (-c ^ 2 / 2) := by
  let F : ℝ → ℝ := fun x ↦ -((x ^ 2 + 2) / (x ^ 3 + 3 * x)) * exp (-x ^ 2 / 2)
  let f' : ℝ → ℝ := fun x ↦ (1 + 6 / (x ^ 3 + 3 * x) ^ 2) * exp (-x ^ 2 / 2)
  have hderiv : ∀ x ∈ Ici c, HasDerivAt F (f' x) x := fun x (hx : c ≤ x) ↦ by
    have hx0 : 0 < x := hc.trans_le hx
    have hden : x ^ 3 + 3 * x ≠ 0 := (by positivity : 0 < x ^ 3 + 3 * x).ne'
    have hd_num : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 2) (2 * x) x :=
      (((hasDerivAt_id' x).pow 2).add_const 2).congr_deriv (by ring)
    have hd_den : HasDerivAt (fun t : ℝ ↦ t ^ 3 + 3 * t) (3 * x ^ 2 + 3) x :=
      (((hasDerivAt_id' x).pow 3).add (((hasDerivAt_id' x).const_mul 3).congr_deriv (mul_one 3)))
        |>.congr_deriv (by ring)
    exact p_cb_hasDerivAt_neg_rat_exp hd_num hd_den hden (by field_simp [hden]; ring)
  have hint_f' : IntegrableOn f' (Ioi c) := by
    have hdom : IntegrableOn (fun x : ℝ ↦ (1 + 6 / (c ^ 3 + 3 * c) ^ 2) * exp (-x ^ 2 / 2))
        (Ioi c) := (p_cb_exp_neg_half_sq_integrable c).const_mul _
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : c < x)
    have h3 : c ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hc.le hx.le 3
    have hcx : c ^ 3 + 3 * c ≤ x ^ 3 + 3 * x := by linarith
    have hden_pos : 0 < c ^ 3 + 3 * c := by positivity
    rw [Real.norm_of_nonneg (by dsimp [f']; positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    have hsq_le : (c ^ 3 + 3 * c) ^ 2 ≤ (x ^ 3 + 3 * x) ^ 2 :=
      pow_le_pow_left₀ hden_pos.le hcx 2
    linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6) (sq_pos_of_pos hden_pos) hsq_le]
  have hlim : Tendsto F atTop (𝓝 0) := by
    refine p_cb_tendsto_rat_mul_exp ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ (x ^ 2 + 2) / (x ^ 3 + 3 * x)),
      div_le_one (by positivity)]
    nlinarith [sq_nonneg (x - 1)]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_f' hlim
  have hmono : ∫ x in Ioi c, exp (-x ^ 2 / 2) ≤ ∫ x in Ioi c, f' x := by
    refine setIntegral_mono_on (p_cb_exp_neg_half_sq_integrable c) hint_f' measurableSet_Ioi
      fun x _ ↦ ?_
    dsimp [f']
    have hpos : 0 ≤ 6 / (x ^ 3 + 3 * x) ^ 2 := by positivity
    nlinarith [exp_pos (-x ^ 2 / 2)]
  dsimp [F] at hftc
  linarith

private lemma p_cb_gauss_tail_ge_cubic (c : ℝ) :
    ((c ^ 3 + 5 * c) / (c ^ 4 + 6 * c ^ 2 + 3)) * exp (-c ^ 2 / 2) ≤
      ∫ x in Ioi c, exp (-x ^ 2 / 2) := by
  let F : ℝ → ℝ := fun x ↦ -((x ^ 3 + 5 * x) / (x ^ 4 + 6 * x ^ 2 + 3)) * exp (-x ^ 2 / 2)
  let f' : ℝ → ℝ := fun x ↦ (1 - 24 / (x ^ 4 + 6 * x ^ 2 + 3) ^ 2) * exp (-x ^ 2 / 2)
  have hderiv : ∀ x ∈ Ici c, HasDerivAt F (f' x) x := fun x _ ↦ by
    have hden : x ^ 4 + 6 * x ^ 2 + 3 ≠ 0 := (by positivity : 0 < x ^ 4 + 6 * x ^ 2 + 3).ne'
    have hd_num : HasDerivAt (fun t : ℝ ↦ t ^ 3 + 5 * t) (3 * x ^ 2 + 5) x :=
      (((hasDerivAt_id' x).pow 3).add (((hasDerivAt_id' x).const_mul 5).congr_deriv (mul_one 5)))
        |>.congr_deriv (by ring)
    have hd_den : HasDerivAt (fun t : ℝ ↦ t ^ 4 + 6 * t ^ 2 + 3) (4 * x ^ 3 + 12 * x) x :=
      ((((hasDerivAt_id' x).pow 4).add (((hasDerivAt_id' x).pow 2).const_mul 6)).add_const 3)
        |>.congr_deriv (by ring)
    exact p_cb_hasDerivAt_neg_rat_exp hd_num hd_den hden (by field_simp [hden]; ring)
  have hint_f' : IntegrableOn f' (Ioi c) := by
    have hdom : IntegrableOn (fun x : ℝ ↦ (4 : ℝ) * exp (-x ^ 2 / 2)) (Ioi c) :=
      (p_cb_exp_neg_half_sq_integrable c).const_mul 4
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    dsimp only [f']
    have hden3 : (9 : ℝ) ≤ (x ^ 4 + 6 * x ^ 2 + 3) ^ 2 := by
      have h0 : 3 ≤ x ^ 4 + 6 * x ^ 2 + 3 := by linarith [sq_nonneg (x ^ 2), sq_nonneg x]
      nlinarith
    have hdiv_le : 24 / (x ^ 4 + 6 * x ^ 2 + 3) ^ 2 ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have habs : |1 - 24 / (x ^ 4 + 6 * x ^ 2 + 3) ^ 2| ≤ 4 := by
      rw [abs_le]; constructor <;>
        linarith [show (0 : ℝ) ≤ 24 / (x ^ 4 + 6 * x ^ 2 + 3) ^ 2 by positivity]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_right habs (exp_pos _).le
  have hlim : Tendsto F atTop (𝓝 0) := by
    refine p_cb_tendsto_rat_mul_exp ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ (x ^ 3 + 5 * x) / (x ^ 4 + 6 * x ^ 2 + 3)),
      div_le_one (by positivity)]
    nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (x - 1)]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_f' hlim
  have hmono : ∫ x in Ioi c, f' x ≤ ∫ x in Ioi c, exp (-x ^ 2 / 2) := by
    refine setIntegral_mono_on hint_f' (p_cb_exp_neg_half_sq_integrable c) measurableSet_Ioi
      fun x _ ↦ ?_
    dsimp [f']
    have hpos : 0 ≤ 24 / (x ^ 4 + 6 * x ^ 2 + 3) ^ 2 := by positivity
    nlinarith [exp_pos (-x ^ 2 / 2)]
  dsimp [F] at hftc
  linarith

private lemma p_cb_sqrt_two_pi_lo : (25065 / 10000 : ℝ) < sqrt (2 * π) := by
  have hpi : (3.1415 : ℝ) < π := Real.pi_gt_d4
  rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 25065 / 10000)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)

private lemma p_cb_sqrt_two_pi_hi : sqrt (2 * π) < 25067 / 10000 := by
  have hpi : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have hlt : 2 * π < (25067 / 10000 : ℝ) ^ 2 := by linarith
  exact (Real.sqrt_lt_sqrt (by positivity) hlt).trans_eq
    (sqrt_sq (by norm_num : (0 : ℝ) ≤ 25067 / 10000))

private lemma p_cb_map_orthogonal {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ (sqrt ((1 + ρ) / 2) * p.1 + sqrt ((1 - ρ) / 2) * p.2,
        sqrt ((1 + ρ) / 2) * p.1 - sqrt ((1 - ρ) / 2) * p.2)) =
      bivariateStdGaussian ρ := by
  have hρ_mem : ρ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hρ.1], hρ.2⟩
  set α : ℝ := sqrt ((1 + ρ) / 2)
  set β : ℝ := sqrt ((1 - ρ) / 2)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (α * p.1 + β * p.2, α * p.1 - β * p.2)
  apply Measure.ext_of_charFunDual; ext L
  set t₁ : ℝ := L (1, 0); set t₂ : ℝ := L (0, 1)
  rw [charFunDual_apply, integral_map (by fun_prop) (by fun_prop),
    charFunDual_bivariateStdGaussian hρ_mem L]
  have hlhs : (fun p : ℝ × ℝ ↦ Complex.exp (↑(L (Φ p)) * Complex.I)) =
      fun p : ℝ × ℝ ↦ Complex.exp (↑(α * (t₁ + t₂)) * ↑p.1 * Complex.I) *
        Complex.exp (↑(β * (t₁ - t₂)) * ↑p.2 * Complex.I) := by
    ext p
    have hL : L (Φ p) = (Φ p).1 * t₁ + (Φ p).2 * t₂ := by
      have hpair : Φ p = (Φ p).1 • ((1 : ℝ), (0 : ℝ)) + (Φ p).2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      conv_lhs => rw [hpair]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hL, ← Complex.exp_add]; congr 1
    dsimp only [Φ]; push_cast; ring
  rw [hlhs, integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
    (fun u : ℝ ↦ Complex.exp (↑(α * (t₁ + t₂)) * ↑u * Complex.I))
    (fun v : ℝ ↦ Complex.exp (↑(β * (t₁ - t₂)) * ↑v * Complex.I)),
    ← charFun_apply_real, ← charFun_apply_real, charFun_gaussianReal, charFun_gaussianReal,
    ← Complex.exp_add]
  congr 1
  have hα2 : α ^ 2 = (1 + ρ) / 2 := sq_sqrt (by linarith [hρ.1])
  have hβ2 : β ^ 2 = (1 - ρ) / 2 := sq_sqrt (by linarith [hρ.2])
  have hquad : (α * (t₁ + t₂)) ^ 2 + (β * (t₁ - t₂)) ^ 2 =
      t₁ ^ 2 + 2 * ρ * t₁ * t₂ + t₂ ^ 2 := by
    rw [mul_pow, mul_pow, hα2, hβ2]; ring
  have hquadC := congrArg Complex.ofReal hquad
  simp only [Complex.ofReal_zero, zero_mul, mul_zero, zero_sub, NNReal.coe_one,
    Complex.ofReal_one, one_mul]
  push_cast at hquadC ⊢
  linear_combination -hquadC / 2

private lemma p_cb_excess_integral_le {c : ℝ} (hc1 : 1 < c) :
    ∫ u : ℝ, max (u ^ 2 - c ^ 2) 0 ∂(gaussianReal 0 1) ≤
      2 * ((2 * c ^ 3 + 8 * c) / (c ^ 4 + 6 * c ^ 2 + 3)) *
        (exp (-c ^ 2 / 2) / sqrt (2 * π)) := by
  have hc0 : 0 < c := by linarith
  have hpdf : ∀ u : ℝ, gaussianPDFReal 0 1 (-u) = gaussianPDFReal 0 1 u := fun u ↦ by
    simp [gaussianPDFReal_def]
  have hint_g : Integrable (fun u : ℝ ↦ max (u ^ 2 - c ^ 2) 0) (gaussianReal 0 1) := by
    have hsq : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 1) := by
      simpa using (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2).integrable_sq
    refine hsq.mono' (by fun_prop) (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [sq_nonneg c]) (sq_nonneg u)
  rw [integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) one_ne_zero]
  simp only [smul_eq_mul]
  have hsplit : (fun u : ℝ ↦ gaussianPDFReal 0 1 u * max (u ^ 2 - c ^ 2) 0) =
      fun u : ℝ ↦
        (Ioi c).indicator (fun x ↦ gaussianPDFReal 0 1 x * (x ^ 2 - c ^ 2)) u +
        (Ioi c).indicator (fun x ↦ gaussianPDFReal 0 1 x * (x ^ 2 - c ^ 2)) (-u) := by
    ext u
    by_cases h1 : c < u
    · have h2 : ¬ c < -u := by linarith
      rw [indicator_of_mem h1, indicator_of_notMem h2, add_zero, max_eq_left (by nlinarith)]
    · by_cases h2 : c < -u
      · rw [indicator_of_notMem h1, indicator_of_mem h2, zero_add, max_eq_left (by nlinarith),
          hpdf u, neg_sq]
      · rw [indicator_of_notMem h1, indicator_of_notMem h2, add_zero, max_eq_right, mul_zero]
        have habs : |u| ≤ c := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith [sq_abs u, abs_nonneg u]
  have hint_pos : Integrable
      (fun x : ℝ ↦ (Ioi c).indicator (fun x ↦ gaussianPDFReal 0 1 x * (x ^ 2 - c ^ 2)) x) := by
    have hsub : IntegrableOn (fun x : ℝ ↦ gaussianPDFReal 0 1 x * (x ^ 2 - c ^ 2)) (Ioi c) := by
      have h1 : IntegrableOn (fun x : ℝ ↦ (1 / sqrt (2 * π)) * (x ^ 2 * exp (-x ^ 2 / 2)))
          (Ioi c) := (p_cb_sq_mul_exp_neg_half_sq_integrable c).const_mul _
      have h2 : IntegrableOn (fun x : ℝ ↦ (c ^ 2 / sqrt (2 * π)) * exp (-x ^ 2 / 2))
          (Ioi c) := (p_cb_exp_neg_half_sq_integrable c).const_mul _
      refine (h1.sub h2).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      dsimp only [Pi.sub_apply]
      rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]; ring
    exact (integrable_indicator_iff measurableSet_Ioi).mpr hsub
  have hint_neg : Integrable
      (fun u : ℝ ↦ (Ioi c).indicator (fun x ↦ gaussianPDFReal 0 1 x * (x ^ 2 - c ^ 2)) (-u)) :=
    hint_pos.comp_neg
  rw [hsplit, integral_add hint_pos hint_neg, integral_neg_eq_self, ← two_mul,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ indicator_of_notMem hx _]
  have hval : ∫ x in Ioi c, (Ioi c).indicator (fun x ↦ gaussianPDFReal 0 1 x * (x ^ 2 - c ^ 2)) x =
      (1 / sqrt (2 * π)) *
        ((∫ x in Ioi c, x ^ 2 * exp (-x ^ 2 / 2)) - c ^ 2 * ∫ x in Ioi c, exp (-x ^ 2 / 2)) := by
    calc ∫ x in Ioi c, (Ioi c).indicator (fun x ↦ gaussianPDFReal 0 1 x * (x ^ 2 - c ^ 2)) x
        = ∫ x in Ioi c, gaussianPDFReal 0 1 x * (x ^ 2 - c ^ 2) := by
          rw [setIntegral_indicator measurableSet_Ioi, inter_self]
      _ = ∫ x in Ioi c,
            (1 / sqrt (2 * π)) * (x ^ 2 * exp (-x ^ 2 / 2) - c ^ 2 * exp (-x ^ 2 / 2)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
          rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]; ring
      _ = (1 / sqrt (2 * π)) * ((∫ x in Ioi c, x ^ 2 * exp (-x ^ 2 / 2)) -
            c ^ 2 * ∫ x in Ioi c, exp (-x ^ 2 / 2)) := by
          rw [integral_const_mul, integral_sub (p_cb_sq_mul_exp_neg_half_sq_integrable c)
            ((p_cb_exp_neg_half_sq_integrable c).const_mul (c ^ 2)), integral_const_mul]
  rw [hval, p_cb_ibp_gauss_tail c]
  have hc2 : 0 < c ^ 2 - 1 := by nlinarith
  have htail := mul_le_mul_of_nonneg_left (p_cb_gauss_tail_ge_cubic c) hc2.le
  have hsub : c * exp (-c ^ 2 / 2) + (∫ x in Ioi c, exp (-x ^ 2 / 2)) -
      c ^ 2 * (∫ x in Ioi c, exp (-x ^ 2 / 2)) ≤
      ((2 * c ^ 3 + 8 * c) / (c ^ 4 + 6 * c ^ 2 + 3)) * exp (-c ^ 2 / 2) := by
    have hden : 0 < c ^ 4 + 6 * c ^ 2 + 3 := by positivity
    calc c * exp (-c ^ 2 / 2) + (∫ x in Ioi c, exp (-x ^ 2 / 2)) -
          c ^ 2 * (∫ x in Ioi c, exp (-x ^ 2 / 2))
        = c * exp (-c ^ 2 / 2) - (c ^ 2 - 1) * (∫ x in Ioi c, exp (-x ^ 2 / 2)) := by ring
      _ ≤ c * exp (-c ^ 2 / 2) - (c ^ 2 - 1) *
            (((c ^ 3 + 5 * c) / (c ^ 4 + 6 * c ^ 2 + 3)) * exp (-c ^ 2 / 2)) :=
          sub_le_sub_left htail _
      _ = ((2 * c ^ 3 + 8 * c) / (c ^ 4 + 6 * c ^ 2 + 3)) * exp (-c ^ 2 / 2) := by
          field_simp [hden.ne']; ring
  have hmul := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ 2 * (1 / sqrt (2 * π)))
  calc 2 * (1 / sqrt (2 * π) *
        ((c * exp (-c ^ 2 / 2) + ∫ x in Ioi c, exp (-x ^ 2 / 2)) -
          c ^ 2 * ∫ x in Ioi c, exp (-x ^ 2 / 2)))
      = 2 * (1 / sqrt (2 * π)) *
          ((c * exp (-c ^ 2 / 2) + ∫ x in Ioi c, exp (-x ^ 2 / 2)) -
            c ^ 2 * ∫ x in Ioi c, exp (-x ^ 2 / 2)) := by ring
    _ ≤ 2 * (1 / sqrt (2 * π)) *
          (((2 * c ^ 3 + 8 * c) / (c ^ 4 + 6 * c ^ 2 + 3)) * exp (-c ^ 2 / 2)) := hmul
    _ = 2 * ((2 * c ^ 3 + 8 * c) / (c ^ 4 + 6 * c ^ 2 + 3)) *
          (exp (-c ^ 2 / 2) / sqrt (2 * π)) := by ring

private lemma p_cb_balanceH2_le {ρ s T ca cb : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) (_hT : 0 < T)
    (hca : ((1 + ρ) / 2) * ca ^ 2 ≤ T) (hcb : ((1 - ρ) / 2) * cb ^ 2 ≤ T) :
    balanceH2 ρ s ≤ T * s +
      ((1 + ρ) / 2) * ∫ u : ℝ, max (u ^ 2 - ca ^ 2) 0 ∂(gaussianReal 0 1) +
      ((1 - ρ) / 2) * ∫ v : ℝ, max (v ^ 2 - cb ^ 2) 0 ∂(gaussianReal 0 1) := by
  have hρ_mem : ρ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hρ.1], hρ.2⟩
  let μ₀ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have : IsProbabilityMeasure μ₀ := inferInstance
  set α : ℝ := sqrt ((1 + ρ) / 2)
  set β : ℝ := sqrt ((1 - ρ) / 2)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (α * p.1 + β * p.2, α * p.1 - β * p.2)
  let Z : ℝ × ℝ → ℝ := fun p ↦ absCorrProdRV (Φ p)
  have ha_nn : 0 ≤ (1 + ρ) / 2 := by linarith [hρ.1]
  have hb_nn : 0 ≤ (1 - ρ) / 2 := by linarith [hρ.2]
  have hZ_eq : ∀ p : ℝ × ℝ, Z p = |((1 + ρ) / 2) * p.1 ^ 2 - ((1 - ρ) / 2) * p.2 ^ 2| := fun p ↦ by
    dsimp only [Z, Φ]; rw [absCorrProdRV_apply]; congr 1
    have h1 : α ^ 2 = (1 + ρ) / 2 := sq_sqrt ha_nn
    have h2 : β ^ 2 = (1 - ρ) / 2 := sq_sqrt hb_nn
    calc (α * p.1 + β * p.2) * (α * p.1 - β * p.2)
        = α ^ 2 * p.1 ^ 2 - β ^ 2 * p.2 ^ 2 := by ring
      _ = ((1 + ρ) / 2) * p.1 ^ 2 - ((1 - ρ) / 2) * p.2 ^ 2 := by rw [h1, h2]
  set q : ℝ := absCorrGaussianProdQuantile ρ (1 - s)
  have hq_nn : 0 ≤ q := absCorrGaussianProdQuantile_nonneg ρ (1 - s)
  have hmap := p_cb_map_orthogonal hρ
  have hH2 : balanceH2 ρ s = ∫ p : ℝ × ℝ, (Ioi q).indicator id (Z p) ∂μ₀ := by
    rw [balanceH2_of_mem_Ioo ρ hs, ← integral_indicator_Ioi_absCorrProdRV hρ_mem q, ← hmap]
    exact integral_map (by fun_prop)
      (((measurable_id.indicator measurableSet_Ioi).comp
        measurable_absCorrProdRV).aestronglyMeasurable)
  have hs_eq : s = ∫ p : ℝ × ℝ, (Ioi q).indicator (fun _ ↦ (1 : ℝ)) (Z p) ∂μ₀ := by
    have h1 := integral_indicator_Ioi_one_absCorrProdRV hρ_mem hq_nn
    rw [absCorrGaussianProdCDF_quantile hρ_mem ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      sub_sub_cancel, ← hmap] at h1
    exact h1.symm.trans (integral_map (by fun_prop)
      (((measurable_const.indicator measurableSet_Ioi).comp
        measurable_absCorrProdRV).aestronglyMeasurable))
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    simpa using (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2).integrable_sq
  have hmax_a_int : Integrable (fun u : ℝ ↦ max (u ^ 2 - ca ^ 2) 0) (gaussianReal 0 1) := by
    refine hsq_int.mono' (by fun_prop) (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [sq_nonneg ca]) (sq_nonneg u)
  have hmax_b_int : Integrable (fun v : ℝ ↦ max (v ^ 2 - cb ^ 2) 0) (gaussianReal 0 1) := by
    refine hsq_int.mono' (by fun_prop) (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [sq_nonneg cb]) (sq_nonneg v)
  have hZ_int : Integrable Z μ₀ := by
    have h1 : Integrable (fun p : ℝ × ℝ ↦
        ((1 + ρ) / 2) * p.1 ^ 2 + ((1 - ρ) / 2) * p.2 ^ 2) μ₀ :=
      ((hsq_int.comp_fst _).const_mul _).add ((hsq_int.comp_snd _).const_mul _)
    refine h1.mono' (by fun_prop) (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, hZ_eq p, abs_abs]
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hint_lhs : Integrable (fun p : ℝ × ℝ ↦ (Ioi q).indicator id (Z p)) μ₀ := by
    refine hZ_int.mono' (((measurable_id.indicator measurableSet_Ioi).comp
      (by fun_prop : Measurable Z)).aestronglyMeasurable) (Eventually.of_forall fun p ↦ ?_)
    have hZnn : 0 ≤ Z p := by rw [hZ_eq p]; exact abs_nonneg _
    by_cases hp : Z p ∈ Ioi q
    · rw [indicator_of_mem hp, id, Real.norm_of_nonneg hZnn]
    · rw [indicator_of_notMem hp, norm_zero]; exact hZnn
  let G : ℝ × ℝ → ℝ := fun p ↦
    T * (Ioi q).indicator (fun _ ↦ (1 : ℝ)) (Z p) +
      ((1 + ρ) / 2) * max (p.1 ^ 2 - ca ^ 2) 0 +
      ((1 - ρ) / 2) * max (p.2 ^ 2 - cb ^ 2) 0
  have hint_ind : Integrable (fun p : ℝ × ℝ ↦ (Ioi q).indicator (fun _ ↦ (1 : ℝ)) (Z p)) μ₀ := by
    refine (integrable_const (1 : ℝ)).mono' (((measurable_const.indicator measurableSet_Ioi).comp
      (by fun_prop : Measurable Z)).aestronglyMeasurable) (Eventually.of_forall fun p ↦ ?_)
    change ‖(Ioi q).indicator (fun _ ↦ (1 : ℝ)) (Z p)‖ ≤ 1
    by_cases hp : Z p ∈ Ioi q
    · rw [indicator_of_mem hp]; simp
    · rw [indicator_of_notMem hp]; simp
  have hint_G : Integrable G μ₀ :=
    ((hint_ind.const_mul T).add ((hmax_a_int.comp_fst _).const_mul ((1 + ρ) / 2))).add
      ((hmax_b_int.comp_snd _).const_mul ((1 - ρ) / 2))
  have hpt : ∀ p : ℝ × ℝ, (Ioi q).indicator id (Z p) ≤ G p := fun p ↦ by
    by_cases hp : q < Z p
    · rw [indicator_of_mem hp, id]
      dsimp only [G]
      rw [indicator_of_mem hp, mul_one]
      have habs : Z p ≤ max (((1 + ρ) / 2) * p.1 ^ 2) (((1 - ρ) / 2) * p.2 ^ 2) := by
        rw [hZ_eq p, abs_sub_le_iff]
        have h1 : 0 ≤ ((1 + ρ) / 2) * p.1 ^ 2 := by positivity
        have h2 : 0 ≤ ((1 - ρ) / 2) * p.2 ^ 2 := by positivity
        constructor <;> [linarith [le_max_left (((1 + ρ) / 2) * p.1 ^ 2) (((1 - ρ) / 2) * p.2 ^ 2)];
          linarith [le_max_right (((1 + ρ) / 2) * p.1 ^ 2) (((1 - ρ) / 2) * p.2 ^ 2)]]
      have hmax_le : max (((1 + ρ) / 2) * p.1 ^ 2) (((1 - ρ) / 2) * p.2 ^ 2) ≤
          T + ((1 + ρ) / 2) * max (p.1 ^ 2 - ca ^ 2) 0 +
            ((1 - ρ) / 2) * max (p.2 ^ 2 - cb ^ 2) 0 := by
        have h1 : ((1 + ρ) / 2) * p.1 ^ 2 ≤ T + ((1 + ρ) / 2) * max (p.1 ^ 2 - ca ^ 2) 0 := by
          have hsub : ((1 + ρ) / 2) * p.1 ^ 2 - T ≤ ((1 + ρ) / 2) * (p.1 ^ 2 - ca ^ 2) := by
            linarith
          have hm := le_max_left (p.1 ^ 2 - ca ^ 2) 0
          linarith [mul_le_mul_of_nonneg_left hm ha_nn]
        have h2 : ((1 - ρ) / 2) * p.2 ^ 2 ≤ T + ((1 - ρ) / 2) * max (p.2 ^ 2 - cb ^ 2) 0 := by
          have hsub : ((1 - ρ) / 2) * p.2 ^ 2 - T ≤ ((1 - ρ) / 2) * (p.2 ^ 2 - cb ^ 2) := by
            linarith
          have hm := le_max_left (p.2 ^ 2 - cb ^ 2) 0
          linarith [mul_le_mul_of_nonneg_left hm hb_nn]
        exact max_le (by linarith [mul_nonneg hb_nn (le_max_right (p.2 ^ 2 - cb ^ 2) 0)])
          (by linarith [mul_nonneg ha_nn (le_max_right (p.1 ^ 2 - ca ^ 2) 0)])
      linarith
    · rw [indicator_of_notMem hp]
      dsimp only [G]; rw [indicator_of_notMem hp, mul_zero, zero_add]
      exact add_nonneg (mul_nonneg ha_nn (le_max_right _ _))
        (mul_nonneg hb_nn (le_max_right _ _))
  have hint_le := integral_mono hint_lhs hint_G hpt
  rw [hH2]
  refine hint_le.trans_eq ?_
  have h1 : ∫ p : ℝ × ℝ, ((1 + ρ) / 2) * max (p.1 ^ 2 - ca ^ 2) 0 ∂μ₀ =
      ((1 + ρ) / 2) * ∫ u : ℝ, max (u ^ 2 - ca ^ 2) 0 ∂(gaussianReal 0 1) := by
    rw [integral_const_mul]
    congr 1
    have hp := integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (fun u : ℝ ↦ max (u ^ 2 - ca ^ 2) 0) (fun _ : ℝ ↦ (1 : ℝ))
    simpa [μ₀, integral_const, probReal_univ] using hp
  have h2 : ∫ p : ℝ × ℝ, ((1 - ρ) / 2) * max (p.2 ^ 2 - cb ^ 2) 0 ∂μ₀ =
      ((1 - ρ) / 2) * ∫ v : ℝ, max (v ^ 2 - cb ^ 2) 0 ∂(gaussianReal 0 1) := by
    rw [integral_const_mul]
    congr 1
    have hp := integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (fun _ : ℝ ↦ (1 : ℝ)) (fun v : ℝ ↦ max (v ^ 2 - cb ^ 2) 0)
    simpa [μ₀, integral_const, probReal_univ] using hp
  have hint_t : Integrable (fun p : ℝ × ℝ ↦ T * (Ioi q).indicator (fun _ ↦ (1 : ℝ)) (Z p)) μ₀ :=
    hint_ind.const_mul T
  have hint_a : Integrable (fun p : ℝ × ℝ ↦ ((1 + ρ) / 2) * max (p.1 ^ 2 - ca ^ 2) 0) μ₀ :=
    (hmax_a_int.comp_fst _).const_mul ((1 + ρ) / 2)
  have hint_b : Integrable (fun p : ℝ × ℝ ↦ ((1 - ρ) / 2) * max (p.2 ^ 2 - cb ^ 2) 0) μ₀ :=
    (hmax_b_int.comp_snd _).const_mul ((1 - ρ) / 2)
  have hadd1 : ∫ p : ℝ × ℝ, G p ∂μ₀ =
      (∫ p : ℝ × ℝ, T * (Ioi q).indicator (fun _ ↦ (1 : ℝ)) (Z p) +
        ((1 + ρ) / 2) * max (p.1 ^ 2 - ca ^ 2) 0 ∂μ₀) +
      ∫ p : ℝ × ℝ, ((1 - ρ) / 2) * max (p.2 ^ 2 - cb ^ 2) 0 ∂μ₀ :=
    integral_add (hint_t.add hint_a) hint_b
  have hadd2 : (∫ p : ℝ × ℝ, T * (Ioi q).indicator (fun _ ↦ (1 : ℝ)) (Z p) +
        ((1 + ρ) / 2) * max (p.1 ^ 2 - ca ^ 2) 0 ∂μ₀) =
      (∫ p : ℝ × ℝ, T * (Ioi q).indicator (fun _ ↦ (1 : ℝ)) (Z p) ∂μ₀) +
      ∫ p : ℝ × ℝ, ((1 + ρ) / 2) * max (p.1 ^ 2 - ca ^ 2) 0 ∂μ₀ :=
    integral_add hint_t hint_a
  rw [hadd1, hadd2, integral_const_mul, ← hs_eq, h1, h2]

private lemma p_cb_monotone_mean_factor :
    MonotoneOn (fun ρ : ℝ ↦ sqrt (1 - ρ ^ 2) + ρ * arcsin ρ) (Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
  · exact ((continuousOn_const.sub (continuousOn_pow 2)).sqrt).add
      (continuousOn_id.mul continuous_arcsin.continuousOn)
  · intro ρ hρ
    rw [interior_Icc] at hρ
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * ρ) ρ :=
      ((hasDerivAt_const ρ 1).sub ((hasDerivAt_id' ρ).pow 2)).congr_deriv (by ring)
    have hpos : 1 - ρ ^ 2 ≠ 0 := by nlinarith [hρ.1, hρ.2]
    have h2 : HasDerivAt (fun t : ℝ ↦ sqrt (1 - t ^ 2)) (-ρ / sqrt (1 - ρ ^ 2)) ρ :=
      (h1.sqrt hpos).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ ↦ t * arcsin t)
        (arcsin ρ + ρ / sqrt (1 - ρ ^ 2)) ρ := by
      have ha : HasDerivAt arcsin (1 / sqrt (1 - ρ ^ 2)) ρ :=
        (Real.hasDerivAt_arcsin (by linarith [hρ.1]) (by linarith [hρ.2])).congr_deriv
          (by rw [one_div])
      exact ((hasDerivAt_id' ρ).mul ha).congr_deriv (by ring)
    exact (h2.add h3).differentiableAt.differentiableWithinAt
  · intro ρ hρ
    rw [interior_Icc] at hρ
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * ρ) ρ :=
      ((hasDerivAt_const ρ 1).sub ((hasDerivAt_id' ρ).pow 2)).congr_deriv (by ring)
    have hpos : 1 - ρ ^ 2 ≠ 0 := by nlinarith [hρ.1, hρ.2]
    have h2 : HasDerivAt (fun t : ℝ ↦ sqrt (1 - t ^ 2)) (-ρ / sqrt (1 - ρ ^ 2)) ρ :=
      (h1.sqrt hpos).congr_deriv (by ring)
    have ha : HasDerivAt arcsin (1 / sqrt (1 - ρ ^ 2)) ρ :=
      (Real.hasDerivAt_arcsin (by linarith [hρ.1]) (by linarith [hρ.2])).congr_deriv
        (by rw [one_div])
    have h3 : HasDerivAt (fun t : ℝ ↦ t * arcsin t)
        (arcsin ρ + ρ / sqrt (1 - ρ ^ 2)) ρ :=
      ((hasDerivAt_id' ρ).mul ha).congr_deriv (by ring)
    have hd : HasDerivAt (fun t : ℝ ↦ sqrt (1 - t ^ 2) + t * arcsin t) (arcsin ρ) ρ :=
      (h2.add h3).congr_deriv (by ring)
    rw [hd.deriv]
    exact arcsin_nonneg.mpr hρ.1.le

private lemma p_cb_sin_le_poly {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hcos : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
    intro t ht
    have hmono : MonotoneOn (fun u : ℝ ↦ (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) ?_ ?_
      · intro u _
        have hd : HasDerivAt (fun v : ℝ ↦ (1 - v ^ 2 / 2 + v ^ 4 / 24) - Real.cos v)
            (Real.sin u - (u - u ^ 3 / 6)) u := by
          have h1 : HasDerivAt (fun v : ℝ ↦ 1 - v ^ 2 / 2 + v ^ 4 / 24) (-u + u ^ 3 / 6) u := by
            have := ((hasDerivAt_const u 1).sub (((hasDerivAt_id' u).pow 2).div_const 2)).add
              (((hasDerivAt_id' u).pow 4).div_const 24)
            exact this.congr_deriv (by ring)
          exact (h1.sub (Real.hasDerivAt_cos u)).congr_deriv (by ring)
        exact hd.differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Ici] at hu
        have hd : HasDerivAt (fun v : ℝ ↦ (1 - v ^ 2 / 2 + v ^ 4 / 24) - Real.cos v)
            (Real.sin u - (u - u ^ 3 / 6)) u := by
          have h1 : HasDerivAt (fun v : ℝ ↦ 1 - v ^ 2 / 2 + v ^ 4 / 24) (-u + u ^ 3 / 6) u := by
            have := ((hasDerivAt_const u 1).sub (((hasDerivAt_id' u).pow 2).div_const 2)).add
              (((hasDerivAt_id' u).pow 4).div_const 24)
            exact this.congr_deriv (by ring)
          exact (h1.sub (Real.hasDerivAt_cos u)).congr_deriv (by ring)
        rw [hd.deriv]
        linarith [Real.sin_gt_sub_cube hu]
    have h0 := hmono (mem_Ici.mpr le_rfl) ht ht
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
      add_zero, Real.cos_zero, sub_self] at h0
    linarith
  have hmono : MonotoneOn (fun u : ℝ ↦ (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) ?_ ?_
    · intro u _
      have h1 : HasDerivAt (fun v : ℝ ↦ v - v ^ 3 / 6 + v ^ 5 / 120)
          (1 - u ^ 2 / 2 + u ^ 4 / 24) u := by
        have := ((hasDerivAt_id' u).sub (((hasDerivAt_id' u).pow 3).div_const 6)).add
          (((hasDerivAt_id' u).pow 5).div_const 120)
        exact this.congr_deriv (by ring)
      exact (h1.sub (Real.hasDerivAt_sin u)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      have h1 : HasDerivAt (fun v : ℝ ↦ v - v ^ 3 / 6 + v ^ 5 / 120)
          (1 - u ^ 2 / 2 + u ^ 4 / 24) u := by
        have := ((hasDerivAt_id' u).sub (((hasDerivAt_id' u).pow 3).div_const 6)).add
          (((hasDerivAt_id' u).pow 5).div_const 120)
        exact this.congr_deriv (by ring)
      have hd : HasDerivAt (fun v : ℝ ↦ (v - v ^ 3 / 6 + v ^ 5 / 120) - Real.sin v)
          (1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u) u := h1.sub (Real.hasDerivAt_sin u)
      rw [hd.deriv]
      linarith [hcos u hu.le]
  have h0 := hmono (mem_Ici.mpr le_rfl) hx hx
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, Real.sin_zero, sub_self] at h0
  linarith

private lemma p_cb_le_arcsin_of_poly {θ r : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 3 / 2)
    (_hr : r ∈ Icc (-1 : ℝ) 1) (hpoly : θ - θ ^ 3 / 6 + θ ^ 5 / 120 ≤ r) :
    θ ≤ arcsin r := by
  have hpi : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hsin : Real.sin θ ≤ r := (p_cb_sin_le_poly hθ0).trans hpoly
  have heq : arcsin (Real.sin θ) = θ := Real.arcsin_sin (by linarith) (by linarith)
  rw [← heq]
  exact Real.arcsin_le_arcsin hsin

private lemma p_cb_exp_neg_half_sq_le (c : ℝ) :
    exp (-c ^ 2 / 2) ≤ (∑ i ∈ Finset.range 10, (c ^ 2 / 2) ^ i / (i.factorial : ℝ))⁻¹ := by
  have hpos : 0 < ∑ i ∈ Finset.range 10, (c ^ 2 / 2) ^ i / (i.factorial : ℝ) := by
    have h0 := Finset.single_le_sum (f := fun i : ℕ ↦ (c ^ 2 / 2) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by norm_num : 0 < 10))
    simp at h0; linarith
  have hexp := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ c ^ 2 / 2) 10
  rw [show -c ^ 2 / 2 = -(c ^ 2 / 2) by ring, Real.exp_neg]
  exact inv_anti₀ hpos hexp

private lemma p_cb_excess_ub_of_rat {c : ℝ} (hc1 : 1 < c) :
    ∫ u : ℝ, max (u ^ 2 - c ^ 2) 0 ∂(gaussianReal 0 1) ≤
      2 * ((2 * c ^ 3 + 8 * c) / (c ^ 4 + 6 * c ^ 2 + 3)) /
        ((25065 / 10000 : ℝ) * ∑ i ∈ Finset.range 10, (c ^ 2 / 2) ^ i / (i.factorial : ℝ)) := by
  have h1 := p_cb_excess_integral_le hc1
  have h2 := p_cb_exp_neg_half_sq_le c
  have h3 := p_cb_sqrt_two_pi_lo
  have hsum_pos : 0 < ∑ i ∈ Finset.range 10, (c ^ 2 / 2) ^ i / (i.factorial : ℝ) := by
    have h0 := Finset.single_le_sum (f := fun i : ℕ ↦ (c ^ 2 / 2) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by norm_num : 0 < 10))
    simp at h0; linarith
  have hdiv : exp (-c ^ 2 / 2) / sqrt (2 * π) ≤
      ((25065 / 10000 : ℝ) * ∑ i ∈ Finset.range 10, (c ^ 2 / 2) ^ i / (i.factorial : ℝ))⁻¹ := by
    calc exp (-c ^ 2 / 2) / sqrt (2 * π)
        ≤ (∑ i ∈ Finset.range 10, (c ^ 2 / 2) ^ i / (i.factorial : ℝ))⁻¹ /
            (25065 / 10000 : ℝ) :=
          div_le_div₀ (by positivity) h2 (by norm_num) h3.le
      _ = ((25065 / 10000 : ℝ) *
            ∑ i ∈ Finset.range 10, (c ^ 2 / 2) ^ i / (i.factorial : ℝ))⁻¹ := by
          rw [div_eq_mul_inv, ← mul_inv, mul_comm]
  have hc0 : 0 < c := by linarith
  have hrat_nn : 0 ≤ 2 * ((2 * c ^ 3 + 8 * c) / (c ^ 4 + 6 * c ^ 2 + 3)) := by positivity
  calc ∫ u : ℝ, max (u ^ 2 - c ^ 2) 0 ∂(gaussianReal 0 1)
      ≤ 2 * ((2 * c ^ 3 + 8 * c) / (c ^ 4 + 6 * c ^ 2 + 3)) *
          (exp (-c ^ 2 / 2) / sqrt (2 * π)) := h1
    _ ≤ 2 * ((2 * c ^ 3 + 8 * c) / (c ^ 4 + 6 * c ^ 2 + 3)) *
          ((25065 / 10000 : ℝ) *
            ∑ i ∈ Finset.range 10, (c ^ 2 / 2) ^ i / (i.factorial : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left hdiv hrat_nn
    _ = 2 * ((2 * c ^ 3 + 8 * c) / (c ^ 4 + 6 * c ^ 2 + 3)) /
          ((25065 / 10000 : ℝ) *
            ∑ i ∈ Finset.range 10, (c ^ 2 / 2) ^ i / (i.factorial : ℝ)) := by
        ring

private noncomputable def p_cb_excessBound (c : ℝ) : ℝ :=
  2 * ((2 * c ^ 3 + 8 * c) / (c ^ 4 + 6 * c ^ 2 + 3)) /
    ((25065 / 10000 : ℝ) * ∑ i ∈ Finset.range 10, (c ^ 2 / 2) ^ i / (i.factorial : ℝ))

private lemma p_cb_interval_pos (r0 r1 ca cb sq0 as0 : ℝ)
    (hr0 : 0 ≤ r0) (hr01 : r0 ≤ r1) (hr1 : r1 ≤ 1)
    (hca1 : 1 < ca) (hcb1 : 1 < cb)
    (hcaT : ((1 + r1) / 2) * ca ^ 2 ≤ (215 / 100 : ℝ))
    (hcbT : ((1 - r0) / 2) * cb ^ 2 ≤ (215 / 100 : ℝ))
    (hsq0_nn : 0 ≤ sq0) (hsq0 : sq0 ^ 2 ≤ 1 - r0 ^ 2)
    (has0_nn : 0 ≤ as0) (has0_le : as0 ≤ 3 / 2)
    (hpoly : as0 - as0 ^ 3 / 6 + as0 ^ 5 / 120 ≤ r0)
    (hnum : 2 * ((215 / 100 : ℝ) * (1 / 10 : ℝ) + ((1 + r1) / 2) * p_cb_excessBound ca +
        ((1 - r0) / 2) * p_cb_excessBound cb) <
      (2 / (31416 / 10000 : ℝ)) * (sq0 + r0 * as0)) :
    ∀ ρ ∈ Icc r0 r1, 0 < balanceFun ρ (1 / 10) := by
  intro ρ hρ
  have hρ01 : ρ ∈ Icc (0 : ℝ) 1 := ⟨hr0.trans hρ.1, hρ.2.trans hr1⟩
  have hρ_mem : ρ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hρ01.1], hρ01.2⟩
  have hs : (1 / 10 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ha_le : (1 + ρ) / 2 ≤ (1 + r1) / 2 := by linarith [hρ.2]
  have hb_le : (1 - ρ) / 2 ≤ (1 - r0) / 2 := by linarith [hρ.1]
  have hca_ρ : ((1 + ρ) / 2) * ca ^ 2 ≤ (215 / 100 : ℝ) :=
    (mul_le_mul_of_nonneg_right ha_le (sq_nonneg ca)).trans hcaT
  have hcb_ρ : ((1 - ρ) / 2) * cb ^ 2 ≤ (215 / 100 : ℝ) :=
    (mul_le_mul_of_nonneg_right hb_le (sq_nonneg cb)).trans hcbT
  have hH2 := p_cb_balanceH2_le hρ01 hs (by norm_num : (0 : ℝ) < 215 / 100) hca_ρ hcb_ρ
  have h_ex_a : ∫ u : ℝ, max (u ^ 2 - ca ^ 2) 0 ∂(gaussianReal 0 1) ≤ p_cb_excessBound ca :=
    p_cb_excess_ub_of_rat hca1
  have h_ex_b : ∫ v : ℝ, max (v ^ 2 - cb ^ 2) 0 ∂(gaussianReal 0 1) ≤ p_cb_excessBound cb :=
    p_cb_excess_ub_of_rat hcb1
  have h_ex_a_nn : 0 ≤ ∫ u : ℝ, max (u ^ 2 - ca ^ 2) 0 ∂(gaussianReal 0 1) :=
    integral_nonneg fun _ ↦ le_max_right _ _
  have h_ex_b_nn : 0 ≤ ∫ v : ℝ, max (v ^ 2 - cb ^ 2) 0 ∂(gaussianReal 0 1) :=
    integral_nonneg fun _ ↦ le_max_right _ _
  have hH2_ub : balanceH2 ρ (1 / 10) ≤ (215 / 100 : ℝ) * (1 / 10 : ℝ) +
      ((1 + r1) / 2) * p_cb_excessBound ca + ((1 - r0) / 2) * p_cb_excessBound cb := by
    have ha_nn : 0 ≤ (1 + ρ) / 2 := by linarith [hρ01.1]
    have hb_nn : 0 ≤ (1 - ρ) / 2 := by linarith [hρ01.2]
    have h1 := mul_le_mul ha_le h_ex_a h_ex_a_nn (by linarith [hr0, hr01, hr1])
    have h2 := mul_le_mul hb_le h_ex_b h_ex_b_nn (by linarith [hr0, hr01, hr1])
    linarith
  have hmean_eq : (∫ z in Ioi (0 : ℝ), z * absCorrGaussianProdPDF ρ z) =
      (2 / π) * (sqrt (1 - ρ ^ 2) + ρ * arcsin ρ) :=
    integral_mul_absCorrGaussianProdPDF_Ioi_of_nonneg hρ01
  have hmono_m := p_cb_monotone_mean_factor ⟨hr0, hr01.trans hr1⟩ hρ01 hρ.1
  have hsq_lb : sq0 ≤ sqrt (1 - r0 ^ 2) := (Real.le_sqrt hsq0_nn (by nlinarith)).mpr hsq0
  have hr0_mem : r0 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hr01.trans hr1⟩
  have has_lb : as0 ≤ arcsin r0 :=
    p_cb_le_arcsin_of_poly has0_nn has0_le hr0_mem hpoly
  have hmean_lb : (2 / (31416 / 10000 : ℝ)) * (sq0 + r0 * as0) ≤
      (∫ z in Ioi (0 : ℝ), z * absCorrGaussianProdPDF ρ z) := by
    rw [hmean_eq]
    have hpi : π ≤ (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
    have hfac1 : (2 / (31416 / 10000 : ℝ)) ≤ 2 / π :=
      div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hpi
    have hfac2 : sq0 + r0 * as0 ≤ sqrt (1 - ρ ^ 2) + ρ * arcsin ρ := by
      have h1 : sq0 + r0 * as0 ≤ sqrt (1 - r0 ^ 2) + r0 * arcsin r0 :=
        add_le_add hsq_lb (mul_le_mul_of_nonneg_left has_lb hr0)
      exact h1.trans hmono_m
    have hs_nn : 0 ≤ sq0 + r0 * as0 := add_nonneg hsq0_nn (mul_nonneg hr0 has0_nn)
    exact mul_le_mul hfac1 hfac2 hs_nn (div_nonneg (by norm_num) Real.pi_pos.le)
  rw [balanceFun_eq_sub_two_mul_balanceH2 hρ_mem (1 / 10)]
  linarith

local macro "cert_interval" r0:term "," r1:term "," ca:term "," cb:term ","
    sq0:term "," as0:term "," hlo:term "," hhi:term : tactic =>
  `(tactic| exact p_cb_interval_pos $r0 $r1 $ca $cb $sq0 $as0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [p_cb_excessBound, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, Nat.factorial]; norm_num) _ ⟨$hlo, $hhi⟩)

/-- Strict quantitative lower bound `1 / 10 < criticalOutlierRatio` (`0.10 < s*`), proved by
certifying `0 < balanceFun ρ (1 / 10)` uniformly over `ρ ∈ [0, 1]` across 14 rational
subintervals. -/
theorem one_tenth_lt_criticalOutlierRatio : (1 / 10 : ℝ) < criticalOutlierRatio := by
  have hpos_all : ∀ ρ ∈ Icc (0 : ℝ) 1, 0 < balanceFun ρ (1 / 10) := by
    intro ρ hρ
    rcases le_or_gt ρ (1 / 2 : ℝ) with hle_half | hgt_half
    · rcases le_or_gt ρ (2 / 7 : ℝ) with hle_4 | hgt_4
      · rcases le_or_gt ρ (1 / 7 : ℝ) with hle_2 | hgt_2
        · rcases le_or_gt ρ (1 / 14 : ℝ) with hle_1 | hgt_1
          · cert_interval 0, 1/14, 2, 207/100, 1, 0, hρ.1, hle_1
          · cert_interval 1/14, 1/7, 193/100, 43/20, 997/1000, 69/1000, hgt_1.le, hle_2
        · rcases le_or_gt ρ (3 / 14 : ℝ) with hle_3 | hgt_3
          · cert_interval 1/7, 3/14, 47/25, 223/100, 989/1000, 141/1000, hgt_2.le, hle_3
          · cert_interval 3/14, 2/7, 91/50, 233/100, 122/125, 213/1000, hgt_3.le, hle_4
      · rcases le_or_gt ρ (5 / 14 : ℝ) with hle_5 | hgt_5
        · cert_interval 2/7, 5/14, 89/50, 49/20, 479/500, 287/1000, hgt_4.le, hle_5
        · rcases le_or_gt ρ (3 / 7 : ℝ) with hle_6 | hgt_6
          · cert_interval 5/14, 3/7, 173/100, 129/50, 467/500, 363/1000, hgt_5.le, hle_6
          · cert_interval 3/7, 1/2, 169/100, 137/50, 903/1000, 11/25, hgt_6.le, hle_half
    · rcases le_or_gt ρ (11 / 14 : ℝ) with hle_11 | hgt_11
      · rcases le_or_gt ρ (9 / 14 : ℝ) with hle_9 | hgt_9
        · rcases le_or_gt ρ (4 / 7 : ℝ) with hle_8 | hgt_8
          · cert_interval 1/2, 4/7, 33/20, 293/100, 433/500, 521/1000, hgt_half.le, hle_8
          · cert_interval 4/7, 9/14, 161/100, 79/25, 41/50, 303/500, hgt_8.le, hle_9
        · rcases le_or_gt ρ (5 / 7 : ℝ) with hle_10 | hgt_10
          · cert_interval 9/14, 5/7, 79/50, 173/50, 153/200, 87/125, hgt_9.le, hle_10
          · cert_interval 5/7, 11/14, 31/20, 387/100, 699/1000, 793/1000, hgt_10.le, hle_11
      · rcases le_or_gt ρ (13 / 14 : ℝ) with hle_13 | hgt_13
        · rcases le_or_gt ρ (6 / 7 : ℝ) with hle_12 | hgt_12
          · cert_interval 11/14, 6/7, 38/25, 447/100, 309/500, 901/1000, hgt_11.le, hle_12
          · cert_interval 6/7, 13/14, 149/100, 137/25, 103/200, 1027/1000, hgt_12.le, hle_13
        · cert_interval 13/14, 1, 73/50, 31/4, 371/1000, 297/250, hgt_13.le, hρ.2
  obtain ⟨ρ, hρ, hmin⟩ := exists_rho_scaledBalanceFun_eq_minBalanceFun
    (⟨by norm_num, by norm_num⟩ : (1 / 10 : ℝ) ∈ Icc 0 1)
  have hmin_pos : 0 < minBalanceFun (1 / 10) := by
    rw [← hmin, scaledBalanceFun_def]
    exact mul_pos (sqrt_pos.mpr (by positivity)) (hpos_all ρ hρ)
  by_contra hle; push Not at hle
  have hle0 : minBalanceFun (1 / 10) ≤ 0 := by
    rw [← minBalanceFun_criticalOutlierRatio]
    exact antitoneOn_minBalanceFun
      ⟨criticalOutlierRatio_mem_Ioo.1.le, criticalOutlierRatio_lt_one.le⟩
      ⟨by norm_num, by norm_num⟩ hle
  linarith

private lemma p_cb_gauss_tail_le_quartic {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi c, exp (-x ^ 2 / 2) ≤
      ((c ^ 4 + 9 * c ^ 2 + 8) / (c ^ 5 + 10 * c ^ 3 + 15 * c)) * exp (-c ^ 2 / 2) := by
  let F : ℝ → ℝ :=
    fun x ↦ -((x ^ 4 + 9 * x ^ 2 + 8) / (x ^ 5 + 10 * x ^ 3 + 15 * x)) * exp (-x ^ 2 / 2)
  let f' : ℝ → ℝ :=
    fun x ↦ (1 + 120 / (x ^ 5 + 10 * x ^ 3 + 15 * x) ^ 2) * exp (-x ^ 2 / 2)
  have hderiv : ∀ x ∈ Ici c, HasDerivAt F (f' x) x := fun x (hx : c ≤ x) ↦ by
    have hx0 : 0 < x := hc.trans_le hx
    have hden : x ^ 5 + 10 * x ^ 3 + 15 * x ≠ 0 :=
      (by positivity : 0 < x ^ 5 + 10 * x ^ 3 + 15 * x).ne'
    have hd_num : HasDerivAt (fun t : ℝ ↦ t ^ 4 + 9 * t ^ 2 + 8) (4 * x ^ 3 + 18 * x) x :=
      ((((hasDerivAt_id' x).pow 4).add (((hasDerivAt_id' x).pow 2).const_mul 9)).add_const 8)
        |>.congr_deriv (by ring)
    have hd_den : HasDerivAt (fun t : ℝ ↦ t ^ 5 + 10 * t ^ 3 + 15 * t)
        (5 * x ^ 4 + 30 * x ^ 2 + 15) x :=
      ((((hasDerivAt_id' x).pow 5).add (((hasDerivAt_id' x).pow 3).const_mul 10)).add
        (((hasDerivAt_id' x).const_mul 15).congr_deriv (mul_one 15))).congr_deriv (by ring)
    exact p_cb_hasDerivAt_neg_rat_exp hd_num hd_den hden (by field_simp [hden]; ring)
  have hint_f' : IntegrableOn f' (Ioi c) := by
    have hdom : IntegrableOn
        (fun x : ℝ ↦ (1 + 120 / (c ^ 5 + 10 * c ^ 3 + 15 * c) ^ 2) * exp (-x ^ 2 / 2))
        (Ioi c) := (p_cb_exp_neg_half_sq_integrable c).const_mul _
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : c < x)
    have h5 : c ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ hc.le hx.le 5
    have h3 : c ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hc.le hx.le 3
    have hcx : c ^ 5 + 10 * c ^ 3 + 15 * c ≤ x ^ 5 + 10 * x ^ 3 + 15 * x := by linarith
    have hden_pos : 0 < c ^ 5 + 10 * c ^ 3 + 15 * c := by positivity
    rw [Real.norm_of_nonneg (by dsimp [f']; positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    have hsq_le : (c ^ 5 + 10 * c ^ 3 + 15 * c) ^ 2 ≤ (x ^ 5 + 10 * x ^ 3 + 15 * x) ^ 2 :=
      pow_le_pow_left₀ hden_pos.le hcx 2
    linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 120)
      (sq_pos_of_pos hden_pos) hsq_le]
  have hlim : Tendsto F atTop (𝓝 0) := by
    refine p_cb_tendsto_rat_mul_exp ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x (hx : 1 ≤ x)
    rw [abs_neg, abs_of_nonneg (by positivity :
        0 ≤ (x ^ 4 + 9 * x ^ 2 + 8) / (x ^ 5 + 10 * x ^ 3 + 15 * x)),
      div_le_one (by positivity)]
    have hx4 : x ^ 4 ≤ x ^ 5 := pow_le_pow_right₀ hx (by norm_num)
    have hx2 : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ hx (by norm_num)
    have hx3_nn : 0 ≤ x ^ 3 := pow_nonneg (by linarith) 3
    linarith
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_f' hlim
  have hmono : ∫ x in Ioi c, exp (-x ^ 2 / 2) ≤ ∫ x in Ioi c, f' x := by
    refine setIntegral_mono_on (p_cb_exp_neg_half_sq_integrable c) hint_f' measurableSet_Ioi
      fun x _ ↦ ?_
    dsimp [f']
    have hpos : 0 ≤ 120 / (x ^ 5 + 10 * x ^ 3 + 15 * x) ^ 2 := by positivity
    nlinarith [exp_pos (-x ^ 2 / 2)]
  dsimp [F] at hftc
  linarith

private lemma p_cb_integral_Ioi_sq_eq {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ) :
    ∫ z in Ioi (c ^ 2), g z = ∫ x in Ioi c, (2 * x) * g (x ^ 2) := by
  have himg : ((fun x : ℝ ↦ x) ^ 2) '' Ioi c = Ioi (c ^ 2) := by
    ext z; simp only [mem_image, mem_Ioi, Pi.pow_apply]
    refine ⟨fun ⟨x, hx, hxz⟩ ↦ by rw [← hxz]; nlinarith [hc.trans hx], fun hz ↦ ?_⟩
    have hz_pos : 0 < z := (sq_pos_of_pos hc).trans hz
    exact ⟨sqrt z, (sqrt_sq hc.le).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg c) hz, sq_sqrt hz_pos.le⟩
  have hsub := integral_image_eq_integral_abs_deriv_smul (f := (fun x : ℝ ↦ x) ^ 2)
    (f' := fun x : ℝ ↦ 2 * x) measurableSet_Ioi
    (fun x _ ↦ (((hasDerivAt_id' x).pow 2).congr_deriv (by ring)).hasDerivWithinAt)
    (fun x₁ (hx₁ : c < x₁) x₂ (hx₂ : c < x₂) h ↦ by
      have h' : x₁ ^ 2 = x₂ ^ 2 := h; nlinarith [hc.trans hx₁, hc.trans hx₂]) g
  rw [← himg, hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : c < x) ↦ ?_
  rw [smul_eq_mul, abs_of_pos (by linarith [hc.trans hx] : 0 < 2 * x), Pi.pow_apply]

/-- Quantitative upper bound `criticalOutlierRatio < 13 / 100` (`s* < 0.13`), proved by
evaluating the $\chi^2(1)$ branch at $\rho = 1$ and threshold $c = 153 / 100$. -/
theorem criticalOutlierRatio_lt_thirteen_hundredths : criticalOutlierRatio < 13 / 100 := by
  have h1_mem : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  set c : ℝ := 153 / 100
  have hc : 0 < c := by norm_num [c]
  set s₀ : ℝ := 1 - absCorrGaussianProdCDF 1 (c ^ 2)
  have hs_eq : s₀ = 2 / sqrt (2 * π) * ∫ x in Ioi c, exp (-x ^ 2 / 2) := by
    have hadd := absCorrGaussianProdCDF_add_setIntegral_Ioi h1_mem (sq_nonneg c)
    have hchg : ∫ z in Ioi (c ^ 2), absCorrGaussianProdPDF 1 z =
        2 / sqrt (2 * π) * ∫ x in Ioi c, exp (-x ^ 2 / 2) := by
      rw [p_cb_integral_Ioi_sq_eq hc, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : c < x) ↦ ?_
      have hx0 : 0 < x := hc.trans hx
      rw [absCorrGaussianProdPDF_of_pos_of_one_le_abs (by simp) (sq_pos_of_pos hx0),
        sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), sqrt_sq hx0.le]
      have h2pi : sqrt (2 * π) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
      field_simp [h2pi, hx0.ne']
    rw [hchg] at hadd; dsimp [s₀]; linarith
  have hs_pos : 0 < s₀ := by
    dsimp [s₀]; linarith [absCorrGaussianProdCDF_lt_one h1_mem (c ^ 2)]
  have hs_lt_one : s₀ < 1 := by
    dsimp [s₀]
    have hpos : 0 < absCorrGaussianProdCDF 1 (c ^ 2) := by
      rw [← absCorrGaussianProdCDF_zero 1]
      exact strictMonoOn_absCorrGaussianProdCDF h1_mem
        (mem_Ici.mpr le_rfl) (mem_Ici.mpr (sq_nonneg c)) (sq_pos_of_pos hc)
    linarith
  have hphi_ub : exp (-c ^ 2 / 2) / sqrt (2 * π) ≤
      ((25065 / 10000 : ℝ) * ∑ i ∈ Finset.range 10, (c ^ 2 / 2) ^ i / (i.factorial : ℝ))⁻¹ := by
    have hexp := p_cb_exp_neg_half_sq_le c
    have hsq := p_cb_sqrt_two_pi_lo
    have hsum_pos : 0 < ∑ i ∈ Finset.range 10, (c ^ 2 / 2) ^ i / (i.factorial : ℝ) := by
      have h0 := Finset.single_le_sum (f := fun i : ℕ ↦ (c ^ 2 / 2) ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by norm_num : 0 < 10))
      simp at h0; linarith
    calc exp (-c ^ 2 / 2) / sqrt (2 * π)
        ≤ (∑ i ∈ Finset.range 10, (c ^ 2 / 2) ^ i / (i.factorial : ℝ))⁻¹ /
            (25065 / 10000 : ℝ) :=
          div_le_div₀ (by positivity) hexp (by norm_num) hsq.le
      _ = ((25065 / 10000 : ℝ) *
            ∑ i ∈ Finset.range 10, (c ^ 2 / 2) ^ i / (i.factorial : ℝ))⁻¹ := by
          rw [div_eq_mul_inv, ← mul_inv, mul_comm]
  have hs_lt_13 : s₀ < 13 / 100 := by
    have hup := p_cb_gauss_tail_le_quartic hc
    have h1 : s₀ ≤ 2 * ((c ^ 4 + 9 * c ^ 2 + 8) / (c ^ 5 + 10 * c ^ 3 + 15 * c)) *
        (exp (-c ^ 2 / 2) / sqrt (2 * π)) := by
      rw [hs_eq]
      calc 2 / sqrt (2 * π) * ∫ x in Ioi c, exp (-x ^ 2 / 2)
          ≤ 2 / sqrt (2 * π) * (((c ^ 4 + 9 * c ^ 2 + 8) / (c ^ 5 + 10 * c ^ 3 + 15 * c)) *
              exp (-c ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left hup (by positivity)
        _ = 2 * ((c ^ 4 + 9 * c ^ 2 + 8) / (c ^ 5 + 10 * c ^ 3 + 15 * c)) *
              (exp (-c ^ 2 / 2) / sqrt (2 * π)) := by ring
    have h2 : s₀ ≤ 2 * ((c ^ 4 + 9 * c ^ 2 + 8) / (c ^ 5 + 10 * c ^ 3 + 15 * c)) *
        ((25065 / 10000 : ℝ) *
          ∑ i ∈ Finset.range 10, (c ^ 2 / 2) ^ i / (i.factorial : ℝ))⁻¹ :=
      h1.trans (mul_le_mul_of_nonneg_left hphi_ub (by positivity))
    refine h2.trans_lt ?_
    simp only [c, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hq : absCorrGaussianProdQuantile 1 (1 - s₀) = c ^ 2 := by
    dsimp [s₀]; rw [sub_sub_cancel, absCorrGaussianProdQuantile_cdf h1_mem (sq_nonneg c)]
  have hH2_gt : (1 / 2 : ℝ) < balanceH2 1 s₀ := by
    have hmom_eq : ∫ z in Ioi (c ^ 2), z * absCorrGaussianProdPDF 1 z =
        2 / sqrt (2 * π) * ∫ x in Ioi c, x ^ 2 * exp (-x ^ 2 / 2) := by
      rw [p_cb_integral_Ioi_sq_eq hc, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : c < x) ↦ ?_
      have hx0 : 0 < x := hc.trans hx
      rw [absCorrGaussianProdPDF_of_pos_of_one_le_abs (by simp) (sq_pos_of_pos hx0),
        sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), sqrt_sq hx0.le]
      have h2pi : sqrt (2 * π) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
      field_simp [h2pi, hx0.ne']
    have h_lo : 2 * (c + (c ^ 3 + 5 * c) / (c ^ 4 + 6 * c ^ 2 + 3)) *
        (exp (-c ^ 2 / 2) / sqrt (2 * π)) ≤ balanceH2 1 s₀ := by
      rw [balanceH2_of_mem_Ioo 1 ⟨hs_pos, hs_lt_one⟩, hq, hmom_eq, p_cb_ibp_gauss_tail c]
      have htail := p_cb_gauss_tail_ge_cubic c
      calc 2 * (c + (c ^ 3 + 5 * c) / (c ^ 4 + 6 * c ^ 2 + 3)) *
            (exp (-c ^ 2 / 2) / sqrt (2 * π))
          = 2 / sqrt (2 * π) *
              (c * exp (-c ^ 2 / 2) + ((c ^ 3 + 5 * c) / (c ^ 4 + 6 * c ^ 2 + 3)) *
                exp (-c ^ 2 / 2)) := by ring
        _ ≤ 2 / sqrt (2 * π) * (c * exp (-c ^ 2 / 2) + ∫ x in Ioi c, exp (-x ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hphi_lb : (1 / 2 : ℝ) <
        2 * (c + (c ^ 3 + 5 * c) / (c ^ 4 + 6 * c ^ 2 + 3)) *
          (exp (-c ^ 2 / 2) / sqrt (2 * π)) := by
      have hexp_eq : exp (c ^ 2 / 2) = (exp (c ^ 2 / 8)) ^ 4 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have h1 : exp (c ^ 2 / 8) < 1341 / 1000 := by
        have hb := Real.exp_bound' (x := c ^ 2 / 8) (by norm_num [c]) (by norm_num [c])
          (n := 4) (by norm_num)
        simp [c, Finset.sum_range_succ, Nat.factorial] at hb
        linarith
      have hexp_hi : exp (c ^ 2 / 2) < 3234 / 1000 := by
        rw [hexp_eq]
        calc (exp (c ^ 2 / 8)) ^ 4 < (1341 / 1000 : ℝ) ^ 4 := by gcongr
          _ < 3234 / 1000 := by norm_num
      have hsq_hi := p_cb_sqrt_two_pi_hi
      have hinv : (exp (-c ^ 2 / 2) / sqrt (2 * π)) = 1 / (exp (c ^ 2 / 2) * sqrt (2 * π)) := by
        rw [show -c ^ 2 / 2 = -(c ^ 2 / 2) by ring, Real.exp_neg, div_eq_mul_inv,
          ← mul_inv, mul_comm, one_div]
      have hden_pos : 0 < exp (c ^ 2 / 2) * sqrt (2 * π) :=
        mul_pos (exp_pos _) (sqrt_pos.mpr (by positivity))
      have hphi_gt : (1233 / 10000 : ℝ) < exp (-c ^ 2 / 2) / sqrt (2 * π) := by
        rw [hinv, lt_div_iff₀ hden_pos]
        nlinarith [exp_pos (c ^ 2 / 2), sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * π)]
      have hcoef : (1 / 2 : ℝ) <
          2 * (c + (c ^ 3 + 5 * c) / (c ^ 4 + 6 * c ^ 2 + 3)) * (1233 / 10000 : ℝ) := by
        dsimp [c]; norm_num
      nlinarith [show (0 : ℝ) ≤ 2 * (c + (c ^ 3 + 5 * c) / (c ^ 4 + 6 * c ^ 2 + 3)) by positivity]
    exact hphi_lb.trans_le h_lo
  have hmom1 : (∫ z in Ioi (0 : ℝ), z * absCorrGaussianProdPDF 1 z) = 1 := by
    rw [integral_mul_absCorrGaussianProdPDF_Ioi_of_nonneg ⟨zero_le_one, le_rfl⟩]
    simp only [one_pow, sub_self, sqrt_zero, zero_add, one_mul, arcsin_one]
    field_simp [pi_pos.ne']
  have hH_neg : balanceFun 1 s₀ < 0 := by
    rw [balanceFun_eq_sub_two_mul_balanceH2 h1_mem s₀, hmom1]; linarith
  have hm_neg : minBalanceFun s₀ < 0 := by
    have hle : minBalanceFun s₀ ≤ scaledBalanceFun 1 s₀ := by
      rw [minBalanceFun_def]
      exact csInf_le (bddBelow_image_scaledBalanceFun s₀) ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩
    have hs1_eq : scaledBalanceFun 1 s₀ = balanceFun 1 s₀ := by
      rw [scaledBalanceFun_def]; norm_num
    linarith
  have hc_lt_s₀ : criticalOutlierRatio < s₀ := by
    by_contra hle; push Not at hle
    have hge : 0 ≤ minBalanceFun s₀ := by
      rw [← minBalanceFun_criticalOutlierRatio]
      exact antitoneOn_minBalanceFun ⟨hs_pos.le, hs_lt_one.le⟩
        ⟨criticalOutlierRatio_mem_Ioo.1.le, criticalOutlierRatio_lt_one.le⟩ hle
    linarith
  exact hc_lt_s₀.trans hs_lt_13

end Papers.arxiv_2311_13219
end
