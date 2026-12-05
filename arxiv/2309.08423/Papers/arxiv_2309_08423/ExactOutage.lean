module

public import PaperLib.Probability.Distributions.MarcumQAsymptotics
public import Papers.arxiv_2309_08423.SystemModel
public import TauCeti.Probability.Distributions.Nakagami.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José~David~Vega-Sánchez,
   Luis~Urquiza-Aguiar, Martha Cecilia Paredes Paredes, Diana~Pamela~Moya~Osorio, "A Simple
   Method for the Performance Analysis of Fluid Antenna Systems under Correlated Nakagami-$m$
   Fading", arXiv:2309.08423 (v1), https://arxiv.org/abs/2309.08423. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2309.08423/README.md.
-/

/-!
# Exact Outage Probability and Appendix A Integral Evaluation (`arXiv:2309.08423v1`)

This module formalizes:
1. Gradshteyn & Ryzhik `\cite[Eq.~(3.381.1)]{Gradshteyn}` evaluating
   $\int_0^R 2 r^{2m-1} e^{-C r^2}\, dr = C^{-m} \Upsilon(m, C R^2)$.
2. Section III Equation (4): the single-integral outage probability over correlated Nakagami-$m$
   channels (`exactOutageProb`, using the canonical Nakagami-$m$ envelope density
   `TauCeti.Probability.nakagamiPDFReal`), its $N = 1$ reduction to the canonical Nakagami-$m$ CDF
   `TauCeti.Probability.nakagamiMeasure`, and counterexamples demonstrating the typographic
   prefactor and integrand exponent discrepancy in the literal printed Equation (4)
   (`exactOutageProbLiteralEq4`).
3. Appendix A Equations (9)–(10): the small-argument integral approximation
   (`approxOutageIntegralEq9`) and its exact closed-form evaluation to Equation (10)
   (`approxOutageClosedFormEq10`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2309_08423

/-! ### Gradshteyn & Ryzhik `[16, Eq. (3.381.1)]` Gaussian-Power Integral Identity -/

/-- Derivative of $r \mapsto C^{-m} \Upsilon(m, C r^2)$ on $(0, \infty)$ for $m > 0$ and
$C > 0$. -/
theorem hasDerivAt_lowerIncompleteGamma_mul_sq {m C r : ℝ} (hm : 0 < m) (hC : 0 < C)
    (hr : 0 < r) :
    HasDerivAt (fun x : ℝ ↦ C ^ (-m) * TauCeti.lowerIncompleteGamma m (C * x ^ 2))
      (2 * r ^ (2 * m - 1) * Real.exp (-(C * r ^ 2))) r := by
  have hCr2 : 0 < C * r ^ 2 := mul_pos hC (sq_pos_of_pos hr)
  have hinner : HasDerivAt (fun x : ℝ ↦ C * x ^ 2) (C * (2 * r)) r :=
    ((hasDerivAt_pow 2 r).const_mul C).congr_deriv (by push_cast; ring)
  have houter := TauCeti.hasDerivAt_lowerIncompleteGamma hm hCr2
  have hcomp := (houter.comp r hinner).const_mul (C ^ (-m))
  refine hcomp.congr_deriv ?_
  have hpowC : C ^ (-m) * (C * r ^ 2) ^ (m - 1) * C = (r ^ 2) ^ (m - 1) := by
    rw [Real.mul_rpow hC.le (sq_nonneg r)]
    have hC1 : C ^ (-m) * C ^ (m - 1) * C = 1 := by
      have h1 : C ^ (-m) * C ^ (m - 1) = C ^ (-m + (m - 1)) :=
        (Real.rpow_add hC (-m) (m - 1)).symm
      rw [h1]
      have h2 : -m + (m - 1) = -1 := by ring
      rw [h2, Real.rpow_neg_one, inv_mul_cancel₀ hC.ne']
    calc
      C ^ (-m) * (C ^ (m - 1) * (r ^ 2) ^ (m - 1)) * C =
          (C ^ (-m) * C ^ (m - 1) * C) * (r ^ 2) ^ (m - 1) := by ring
      _ = (r ^ 2) ^ (m - 1) := by rw [hC1, one_mul]
  have hpowr : (r ^ 2) ^ (m - 1) * r = r ^ (2 * m - 1) := by
    rw [← Real.rpow_two r, ← Real.rpow_mul hr.le]
    have h1 : (r ^ (2 * (m - 1))) * r = r ^ (2 * (m - 1) + 1) := by
      simpa using (Real.rpow_add_one hr.ne' (2 * (m - 1))).symm
    rw [h1]
    congr 1
    ring
  calc
    C ^ (-m) * ((C * r ^ 2) ^ (m - 1) * Real.exp (-(C * r ^ 2)) * (C * (2 * r)))
      = 2 * ((C ^ (-m) * (C * r ^ 2) ^ (m - 1) * C) * r) * Real.exp (-(C * r ^ 2)) := by ring
    _ = 2 * r ^ (2 * m - 1) * Real.exp (-(C * r ^ 2)) := by rw [hpowC, hpowr]

/-- Interval integrability of $2 r^{2m-1} e^{-C r^2}$ on $[a, b]$ for $m > 0$. -/
theorem intervalIntegrable_two_mul_rpow_mul_exp_neg_sq {m : ℝ} (hm : 0 < m) (C a b : ℝ) :
    IntervalIntegrable (fun r : ℝ ↦ 2 * r ^ (2 * m - 1) * Real.exp (-(C * r ^ 2))) volume a b := by
  have hp : (-1 : ℝ) < 2 * m - 1 := by linarith
  have hcont : Continuous fun r : ℝ ↦ 2 * Real.exp (-(C * r ^ 2)) := by fun_prop
  have hint := (intervalIntegral.intervalIntegrable_rpow' hp (a := a) (b := b)).mul_continuousOn
    hcont.continuousOn
  refine hint.congr fun r _ ↦ ?_
  ring

/-- **Gradshteyn & Ryzhik `\cite[Eq.~(3.381.1)]{Gradshteyn}`**:
For $m > 0$, $C > 0$, and $R \ge 0$,
$$\int_0^R 2 r^{2m - 1} \exp(-C r^2)\, dr = C^{-m} \Upsilon(m, C R^2).$$ -/
theorem integral_two_mul_rpow_mul_exp_neg_sq {m C R : ℝ} (hm : 0 < m) (hC : 0 < C) (hR : 0 ≤ R) :
    (∫ r in (0 : ℝ)..R, 2 * r ^ (2 * m - 1) * Real.exp (-(C * r ^ 2))) =
      C ^ (-m) * TauCeti.lowerIncompleteGamma m (C * R ^ 2) := by
  let F : ℝ → ℝ := fun x ↦ C ^ (-m) * TauCeti.lowerIncompleteGamma m (C * x ^ 2)
  have hcont : Continuous F := by
    dsimp [F]
    exact continuous_const.mul ((TauCeti.continuous_lowerIncompleteGamma m).comp (by fun_prop))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hcont.continuousOn
    (fun r hr ↦ hasDerivAt_lowerIncompleteGamma_mul_sq hm hC hr.1)
    (intervalIntegrable_two_mul_rpow_mul_exp_neg_sq hm C 0 R)
  have hF0 : F 0 = 0 := by
    dsimp [F]
    simp
  rw [hFTC, hF0, sub_zero]

/-! ### Section III Equation (4): Exact Outage Probability and Prefactor Errata -/

/-- **Equation (4)** (with the canonical Nakagami-$m$ envelope density for port $1$ from
`\cite[Eq.~(10)]{Tlebaldiyeva1}` and Appendix A Equation (9)):
Exact single-integral outage probability $P_{\mathrm{out}}(\gamma_{\mathrm{th}})$ of an $N$-port
FAS over correlated Nakagami-$m$ fading channels with severity parameter $m$, average channel
powers $\Omega_k^2$, correlation coefficients $\mu_k$, threshold $\gamma_{\mathrm{th}}$, and
average transmit SNR $\overline{\gamma}$. -/
def exactOutageProb (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) (γ_th γ_bar : ℝ) : ℝ :=
  2 * m ^ m / (Real.Gamma m * (Ω 1) ^ (2 * m)) *
    ∫ r₁ in (0 : ℝ)..Real.sqrt (γ_th / γ_bar),
      r₁ ^ (2 * m - 1) * Real.exp (-(m * r₁ ^ 2 / (Ω 1) ^ 2)) *
        ∏ k ∈ Finset.Icc 2 N,
          (1 - marcumQ m
            (Real.sqrt (2 * m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2))))
            (Real.sqrt (2 * m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar))))

theorem exactOutageProb_def (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) (γ_th γ_bar : ℝ) :
    exactOutageProb N m Ω μ γ_th γ_bar =
      2 * m ^ m / (Real.Gamma m * (Ω 1) ^ (2 * m)) *
        ∫ r₁ in (0 : ℝ)..Real.sqrt (γ_th / γ_bar),
          r₁ ^ (2 * m - 1) * Real.exp (-(m * r₁ ^ 2 / (Ω 1) ^ 2)) *
            ∏ k ∈ Finset.Icc 2 N,
              (1 - marcumQ m
                (Real.sqrt (2 * m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2))))
                (Real.sqrt (2 * m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)))) := by
  unfold exactOutageProb
  rfl

/-- For $m > 0$, $\Omega_1 > 0$, and $r_1 > 0$, the port-$1$ envelope weighting in
`exactOutageProb` is identically the canonical Nakagami-$m$ density
`TauCeti.Probability.nakagamiPDFReal m ((Ω 1) ^ 2) r₁`. -/
theorem exactOutageProb_weight_eq_nakagamiPDFReal {m Ω₁ r₁ : ℝ} (hm : 0 < m) (hΩ₁ : 0 < Ω₁)
    (hr₁ : 0 < r₁) :
    2 * m ^ m / (Real.Gamma m * Ω₁ ^ (2 * m)) *
        (r₁ ^ (2 * m - 1) * Real.exp (-(m * r₁ ^ 2 / Ω₁ ^ 2))) =
      TauCeti.Probability.nakagamiPDFReal m (Ω₁ ^ 2) r₁ := by
  have hΩ₁_sq : 0 < Ω₁ ^ 2 := sq_pos_of_pos hΩ₁
  rw [TauCeti.Probability.nakagamiPDFReal_of_pos hm hΩ₁_sq hr₁]
  have hpow : (m / Ω₁ ^ 2) ^ m = m ^ m / Ω₁ ^ (2 * m) := by
    rw [Real.div_rpow hm.le hΩ₁_sq.le, ← Real.rpow_two Ω₁, ← Real.rpow_mul hΩ₁.le]
  rw [hpow]
  have harg : -(m / Ω₁ ^ 2 * r₁ ^ 2) = -(m * r₁ ^ 2 / Ω₁ ^ 2) := by ring
  rw [harg]
  ring

/-- For a single-port system ($N = 1$), `exactOutageProb` evaluates in closed form to the
regularized lower incomplete gamma function
`TauCeti.regularizedGamma m (m * γ_th / ((Ω 1) ^ 2 * γ_bar))`. -/
theorem exactOutageProb_one_port {m : ℝ} {Ω μ : ℕ → ℝ} {γ_th γ_bar : ℝ}
    (hm : 0 < m) (hΩ₁ : 0 < Ω 1) (hγ_th : 0 ≤ γ_th) (hγ_bar : 0 < γ_bar) :
    exactOutageProb 1 m Ω μ γ_th γ_bar =
      TauCeti.regularizedGamma m (m * γ_th / ((Ω 1) ^ 2 * γ_bar)) := by
  have hIcc : Finset.Icc 2 1 = ∅ := by rfl
  have hC : 0 < m / (Ω 1) ^ 2 := div_pos hm (sq_pos_of_pos hΩ₁)
  have hR : 0 ≤ Real.sqrt (γ_th / γ_bar) := Real.sqrt_nonneg _
  have hint :
      (∫ r₁ in (0 : ℝ)..Real.sqrt (γ_th / γ_bar),
        r₁ ^ (2 * m - 1) * Real.exp (-(m * r₁ ^ 2 / (Ω 1) ^ 2))) =
      (1 / 2 : ℝ) * (m / (Ω 1) ^ 2) ^ (-m) *
        TauCeti.lowerIncompleteGamma m (m * γ_th / ((Ω 1) ^ 2 * γ_bar)) := by
    have hrewrite :
        (fun r₁ : ℝ ↦ r₁ ^ (2 * m - 1) * Real.exp (-(m * r₁ ^ 2 / (Ω 1) ^ 2))) =
          fun r₁ : ℝ ↦ (1 / 2 : ℝ) * (2 * r₁ ^ (2 * m - 1) *
            Real.exp (-(m / (Ω 1) ^ 2 * r₁ ^ 2))) := by
      ext r₁
      have harg : -(m * r₁ ^ 2 / (Ω 1) ^ 2) = -(m / (Ω 1) ^ 2 * r₁ ^ 2) := by ring
      rw [harg]
      ring
    rw [hrewrite, intervalIntegral.integral_const_mul,
      integral_two_mul_rpow_mul_exp_neg_sq hm hC hR]
    have hsq : Real.sqrt (γ_th / γ_bar) ^ 2 = γ_th / γ_bar :=
      Real.sq_sqrt (div_nonneg hγ_th hγ_bar.le)
    have harg : m / (Ω 1) ^ 2 * (γ_th / γ_bar) = m * γ_th / ((Ω 1) ^ 2 * γ_bar) := by ring
    rw [hsq, harg, mul_assoc]
  simp only [exactOutageProb, hIcc, Finset.prod_empty, mul_one]
  rw [hint, TauCeti.regularizedGamma_eq_div]
  have hpow_cancel :
      2 * m ^ m / (Real.Gamma m * (Ω 1) ^ (2 * m)) * ((1 / 2 : ℝ) * (m / (Ω 1) ^ 2) ^ (-m)) =
        (Real.Gamma m)⁻¹ := by
    have h1 : (m / (Ω 1) ^ 2) ^ (-m) = (Ω 1) ^ (2 * m) / m ^ m := by
      rw [Real.rpow_neg hC.le, Real.div_rpow hm.le (sq_nonneg (Ω 1)), inv_div,
        ← Real.rpow_two (Ω 1), ← Real.rpow_mul hΩ₁.le]
    have hm_ne : m ^ m ≠ 0 := (Real.rpow_pos_of_pos hm m).ne'
    have hΩ_ne : (Ω 1) ^ (2 * m) ≠ 0 := (Real.rpow_pos_of_pos hΩ₁ (2 * m)).ne'
    have hG_ne : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
    rw [h1]
    field_simp
  calc
    2 * m ^ m / (Real.Gamma m * (Ω 1) ^ (2 * m)) *
        ((1 / 2 : ℝ) * (m / (Ω 1) ^ 2) ^ (-m) *
          TauCeti.lowerIncompleteGamma m (m * γ_th / ((Ω 1) ^ 2 * γ_bar)))
      = (2 * m ^ m / (Real.Gamma m * (Ω 1) ^ (2 * m)) *
          ((1 / 2 : ℝ) * (m / (Ω 1) ^ 2) ^ (-m))) *
          TauCeti.lowerIncompleteGamma m (m * γ_th / ((Ω 1) ^ 2 * γ_bar)) := by ring
    _ = TauCeti.lowerIncompleteGamma m (m * γ_th / ((Ω 1) ^ 2 * γ_bar)) / Real.Gamma m := by
      rw [hpow_cancel, inv_mul_eq_div]

/-- Identification of the $N = 1$ exact outage probability with the canonical `TauCeti`
Nakagami-$m$ distribution cumulative distribution function. -/
theorem exactOutageProb_one_port_eq_cdf_nakagamiMeasure {m : ℝ} {Ω μ : ℕ → ℝ} {γ_th γ_bar : ℝ}
    (hm : 0 < m) (hΩ₁ : 0 < Ω 1) (hγ_th : 0 ≤ γ_th) (hγ_bar : 0 < γ_bar) :
    exactOutageProb 1 m Ω μ γ_th γ_bar =
      cdf (TauCeti.Probability.nakagamiMeasure m ((Ω 1) ^ 2)) (Real.sqrt (γ_th / γ_bar)) := by
  rw [exactOutageProb_one_port hm hΩ₁ hγ_th hγ_bar,
    TauCeti.Probability.cdf_nakagamiMeasure_eq hm (sq_pos_of_pos hΩ₁),
    ite_eq_right (not_lt.mpr (Real.sqrt_nonneg _)),
    Real.sq_sqrt (div_nonneg hγ_th hγ_bar.le)]
  congr 1
  ring

/-- Interval integrability of the exact outage probability integrand on `[0, R]` for `m > 0`
and `R ≥ 0`. -/
theorem intervalIntegrable_exactOutageProb_integrand
    (N : ℕ) {m : ℝ} (hm : 0 < m) (Ω μ : ℕ → ℝ) (γ_th γ_bar R : ℝ) (hR : 0 ≤ R) :
    IntervalIntegrable
      (fun r₁ : ℝ ↦
        r₁ ^ (2 * m - 1) * Real.exp (-(m * r₁ ^ 2 / (Ω 1) ^ 2)) *
          ∏ k ∈ Finset.Icc 2 N,
            (1 - marcumQ m
              (Real.sqrt (2 * m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2))))
              (Real.sqrt (2 * m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)))))
      volume 0 R := by
  have hp : (-1 : ℝ) < 2 * m - 1 := by linarith
  have hdom : IntervalIntegrable (fun r₁ : ℝ ↦ r₁ ^ (2 * m - 1)) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hmeas :
      Measurable fun r₁ : ℝ ↦
        r₁ ^ (2 * m - 1) * Real.exp (-(m * r₁ ^ 2 / (Ω 1) ^ 2)) *
          ∏ k ∈ Finset.Icc 2 N,
            (1 - marcumQ m
              (Real.sqrt (2 * m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2))))
              (Real.sqrt (2 * m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)))) := by
    refine ((by fun_prop : Measurable fun r₁ : ℝ ↦ r₁ ^ (2 * m - 1)).mul
      (by fun_prop : Measurable fun r₁ : ℝ ↦ Real.exp (-(m * r₁ ^ 2 / (Ω 1) ^ 2)))).mul ?_
    refine Finset.measurable_prod _ fun k _ ↦ ?_
    exact (measurable_one_sub_marcumQ_left hm _).comp (by fun_prop)
  refine hdom.mono_fun' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r₁ hr₁
  rw [uIoc_of_le hR] at hr₁
  have hr₁_nonneg : 0 ≤ r₁ ^ (2 * m - 1) := Real.rpow_nonneg hr₁.1.le _
  have hexp_le : Real.exp (-(m * r₁ ^ 2 / (Ω 1) ^ 2)) ≤ 1 := by
    have harg : -(m * r₁ ^ 2 / (Ω 1) ^ 2) ≤ 0 := by
      have : 0 ≤ m * r₁ ^ 2 / (Ω 1) ^ 2 := by positivity
      linarith
    exact Real.exp_le_one_iff.mpr harg
  have hprod_nonneg :
      0 ≤ ∏ k ∈ Finset.Icc 2 N,
        (1 - marcumQ m
          (Real.sqrt (2 * m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2))))
          (Real.sqrt (2 * m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)))) :=
    Finset.prod_nonneg fun k _ ↦ one_sub_marcumQ_nonneg hm.le _ _
  have hprod_le :
      (∏ k ∈ Finset.Icc 2 N,
        (1 - marcumQ m
          (Real.sqrt (2 * m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2))))
          (Real.sqrt (2 * m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar))))) ≤ 1 :=
    Finset.prod_le_one₀ (fun k _ ↦ one_sub_marcumQ_nonneg hm.le _ _)
      (fun k _ ↦ one_sub_marcumQ_le_one hm.le _ _)
  have hnonneg :
      0 ≤ r₁ ^ (2 * m - 1) * Real.exp (-(m * r₁ ^ 2 / (Ω 1) ^ 2)) *
        ∏ k ∈ Finset.Icc 2 N,
          (1 - marcumQ m
            (Real.sqrt (2 * m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2))))
            (Real.sqrt (2 * m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)))) :=
    mul_nonneg (mul_nonneg hr₁_nonneg (Real.exp_pos _).le) hprod_nonneg
  rw [Real.norm_of_nonneg hnonneg]
  calc
    r₁ ^ (2 * m - 1) * Real.exp (-(m * r₁ ^ 2 / (Ω 1) ^ 2)) *
        ∏ k ∈ Finset.Icc 2 N,
          (1 - marcumQ m
            (Real.sqrt (2 * m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2))))
            (Real.sqrt (2 * m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar))))
      ≤ r₁ ^ (2 * m - 1) * 1 * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hr₁_nonneg) hprod_le hprod_nonneg ?_
        positivity
    _ = r₁ ^ (2 * m - 1) := by ring

/-- Literal printed **Equation (4)** (`\label{eq4}`, line 238 of `MainR1.tex`), containing the
typographic prefactor $\frac{2^m m}{\Gamma(m)\Omega_1^{2m}}$ and integrand factor $r_1^{2m}$
in place of the Nakagami-$m$ density prefactor $\frac{2 m^m}{\Gamma(m)\Omega_1^{2m}}$ and
$r_1^{2m-1}$ used in Appendix A Equation (9). -/
def exactOutageProbLiteralEq4 (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) (γ_th γ_bar : ℝ) : ℝ :=
  (2 : ℝ) ^ m * m / (Real.Gamma m * (Ω 1) ^ (2 * m)) *
    ∫ r₁ in (0 : ℝ)..Real.sqrt (γ_th / γ_bar),
      r₁ ^ (2 * m) * Real.exp (-(m * r₁ ^ 2 / (Ω 1) ^ 2)) *
        ∏ k ∈ Finset.Icc 2 N,
          (1 - marcumQ m
            (Real.sqrt (2 * m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2))))
            (Real.sqrt (2 * m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar))))

theorem exactOutageProbLiteralEq4_def (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) (γ_th γ_bar : ℝ) :
    exactOutageProbLiteralEq4 N m Ω μ γ_th γ_bar =
      (2 : ℝ) ^ m * m / (Real.Gamma m * (Ω 1) ^ (2 * m)) *
        ∫ r₁ in (0 : ℝ)..Real.sqrt (γ_th / γ_bar),
          r₁ ^ (2 * m) * Real.exp (-(m * r₁ ^ 2 / (Ω 1) ^ 2)) *
            ∏ k ∈ Finset.Icc 2 N,
              (1 - marcumQ m
                (Real.sqrt (2 * m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2))))
                (Real.sqrt (2 * m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)))) := by
  unfold exactOutageProbLiteralEq4
  rfl

/-- **Counterexample to Literal Printed Equation (4)** (recorded in
`README.md#formalization-notes`):
On a valid $2$-port FAS configuration satisfying all standing assumptions ($N = 2$, $m = 1$,
$\Omega_k = 1$, $\mu_k = 0 \in (-1, 1)$, $\gamma_{\mathrm{th}} = 1 > 0$,
$\overline{\gamma} = 1 > 0$), the literal printed Equation (4) (`exactOutageProbLiteralEq4`) is
strictly smaller than the true Nakagami-$m$ outage probability (`exactOutageProb`). -/
theorem exactOutageProbLiteralEq4_lt_exactOutageProb_two_port :
    exactOutageProbLiteralEq4 2 1 (fun _ ↦ 1) (fun _ ↦ 0) 1 1 <
      exactOutageProb 2 1 (fun _ ↦ 1) (fun _ ↦ 0) 1 1 := by
  have hIcc : Finset.Icc 2 2 = {2} := by rfl
  have hQ : 1 - marcumQ 1 0 (Real.sqrt 2) = 1 - Real.exp (-1) := by
    rw [one_sub_marcumQ_zero_left one_pos (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      div_self two_ne_zero, TauCeti.regularizedGamma_one zero_le_one]
  have hposQ : 0 < 1 - Real.exp (-1) := by
    have : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hlhs :
      exactOutageProbLiteralEq4 2 1 (fun _ ↦ 1) (fun _ ↦ 0) 1 1 =
        2 * ∫ r₁ in (0 : ℝ)..1, r₁ ^ 2 * Real.exp (-r₁ ^ 2) * (1 - Real.exp (-1)) := by
    simp only [exactOutageProbLiteralEq4, hIcc, Finset.prod_singleton]
    norm_num [Real.Gamma_one, hQ, Real.rpow_two]
  have hrhs :
      exactOutageProb 2 1 (fun _ ↦ 1) (fun _ ↦ 0) 1 1 =
        2 * ∫ r₁ in (0 : ℝ)..1, r₁ * Real.exp (-r₁ ^ 2) * (1 - Real.exp (-1)) := by
    simp only [exactOutageProb, hIcc, Finset.prod_singleton]
    norm_num [Real.Gamma_one, hQ]
  rw [hlhs, hrhs]
  refine mul_lt_mul_of_pos_left ?_ two_pos
  have hcont1 :
      ContinuousOn (fun r₁ : ℝ ↦ r₁ ^ 2 * Real.exp (-r₁ ^ 2) * (1 - Real.exp (-1))) (Icc 0 1) :=
    (by fun_prop :
      Continuous fun r₁ : ℝ ↦ r₁ ^ 2 * Real.exp (-r₁ ^ 2) * (1 - Real.exp (-1))).continuousOn
  have hcont2 :
      ContinuousOn (fun r₁ : ℝ ↦ r₁ * Real.exp (-r₁ ^ 2) * (1 - Real.exp (-1))) (Icc 0 1) :=
    (by fun_prop :
      Continuous fun r₁ : ℝ ↦ r₁ * Real.exp (-r₁ ^ 2) * (1 - Real.exp (-1))).continuousOn
  have hle : ∀ r₁ ∈ Ioc (0 : ℝ) 1,
      r₁ ^ 2 * Real.exp (-r₁ ^ 2) * (1 - Real.exp (-1)) ≤
        r₁ * Real.exp (-r₁ ^ 2) * (1 - Real.exp (-1)) := by
    intro r₁ hr₁
    have hr_le : r₁ ^ 2 ≤ r₁ := by nlinarith [hr₁.1.le, hr₁.2]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hr_le (Real.exp_pos _).le) hposQ.le
  have hlt_half :
      (1 / 2 : ℝ) ^ 2 * Real.exp (-(1 / 2 : ℝ) ^ 2) * (1 - Real.exp (-1)) <
        (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) ^ 2) * (1 - Real.exp (-1)) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by norm_num) (Real.exp_pos _)) hposQ
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (0 : ℝ) < 1) hcont1 hcont2 hle ⟨1 / 2, by norm_num, hlt_half⟩

theorem exactOutageProbLiteralEq4_ne_exactOutageProb_two_port :
    exactOutageProbLiteralEq4 2 1 (fun _ ↦ 1) (fun _ ↦ 0) 1 1 ≠
      exactOutageProb 2 1 (fun _ ↦ 1) (fun _ ↦ 0) 1 1 :=
  exactOutageProbLiteralEq4_lt_exactOutageProb_two_port.ne

/-- **Correlated $m = 3$ Counterexample to Literal Printed Equation (4)** (recorded in
`README.md#formalization-notes`): on a genuinely correlated $2$-port FAS configuration with
$m = 3 > 1$ ($N = 2$,
$\Omega_k = 1$, $\mu_k = 1/2$ so $0 < \mu_k^2 < 1$, $\gamma_{\mathrm{th}} = 1$,
$\overline{\gamma} = 1$), both the prefactor ($2^3 \cdot 3 / \Gamma(3) = 12 < 27 = 2 \cdot 3^3 /
\Gamma(3)$) and the integrand factor ($r_1^6 \le r_1^5$ on $[0, 1]$) fail strictly, yielding
`exactOutageProbLiteralEq4 < exactOutageProb`. -/
theorem exactOutageProbLiteralEq4_lt_exactOutageProb_two_port_m3 :
    exactOutageProbLiteralEq4 2 3 (fun _ ↦ 1) (fun _ ↦ 1 / 2) 1 1 <
      exactOutageProb 2 3 (fun _ ↦ 1) (fun _ ↦ 1 / 2) 1 1 := by
  let Ω₀ : ℕ → ℝ := fun _ ↦ 1
  let μ₀ : ℕ → ℝ := fun _ ↦ 1 / 2
  let W : ℝ → ℝ := fun r₁ ↦
    Real.exp (-(3 * r₁ ^ 2 / Ω₀ 1 ^ 2)) *
      ∏ k ∈ Finset.Icc 2 2,
        (1 - marcumQ 3
          (Real.sqrt (2 * 3 * (μ₀ k) ^ 2 * r₁ ^ 2 / (Ω₀ 1 ^ 2 * (1 - (μ₀ k) ^ 2))))
          (Real.sqrt (2 * 3 * 1 / (Ω₀ k ^ 2 * (1 - (μ₀ k) ^ 2) * 1))))
  have hG3 : Real.Gamma (3 : ℝ) = 2 := by
    have h2 : Real.Gamma ((2 : ℕ) + 1 : ℝ) = ((2 : ℕ).factorial : ℝ) := by
      exact_mod_cast Real.Gamma_nat_eq_factorial 2
    norm_num at h2 ⊢
  have hpref_lit :
      (2 : ℝ) ^ (3 : ℝ) * 3 / (Real.Gamma 3 * (Ω₀ 1) ^ (2 * (3 : ℝ))) = 12 := by
    rw [hG3]
    norm_num [Ω₀]
  have hpref_ex :
      2 * (3 : ℝ) ^ (3 : ℝ) / (Real.Gamma 3 * (Ω₀ 1) ^ (2 * (3 : ℝ))) = 27 := by
    rw [hG3]
    norm_num [Ω₀]
  have hlhs :
      exactOutageProbLiteralEq4 2 3 Ω₀ μ₀ 1 1 =
        12 * ∫ r₁ in (0 : ℝ)..1, r₁ ^ (2 * (3 : ℝ)) * W r₁ := by
    rw [exactOutageProbLiteralEq4_def, hpref_lit]
    have hsqrt1 : Real.sqrt ((1 : ℝ) / 1) = 1 := by simp
    rw [hsqrt1]
    congr 1
    refine intervalIntegral.integral_congr fun r₁ _ ↦ ?_
    dsimp [W]
    ring
  have hrhs :
      exactOutageProb 2 3 Ω₀ μ₀ 1 1 =
        27 * ∫ r₁ in (0 : ℝ)..1, r₁ ^ (2 * (3 : ℝ) - 1) * W r₁ := by
    rw [exactOutageProb_def, hpref_ex]
    have hsqrt1 : Real.sqrt ((1 : ℝ) / 1) = 1 := by simp
    rw [hsqrt1]
    congr 1
    refine intervalIntegral.integral_congr fun r₁ _ ↦ ?_
    dsimp [W]
    ring
  have hint_ex_raw :=
    intervalIntegrable_exactOutageProb_integrand 2 (by norm_num : (0 : ℝ) < 3) Ω₀ μ₀ 1 1 1
      zero_le_one
  have hint_ex : IntervalIntegrable (fun r₁ : ℝ ↦ r₁ ^ (2 * (3 : ℝ) - 1) * W r₁) volume 0 1 := by
    refine hint_ex_raw.congr fun r₁ _ ↦ ?_
    dsimp [W]
    ring
  have hint_lit : IntervalIntegrable (fun r₁ : ℝ ↦ r₁ ^ (2 * (3 : ℝ)) * W r₁) volume 0 1 := by
    refine (hint_ex.mul_continuousOn continuous_id.continuousOn).congr fun r₁ hr₁ ↦ ?_
    rw [uIoc_of_le zero_le_one] at hr₁
    have hr_mul : r₁ ^ (2 * (3 : ℝ) - 1) * r₁ = r₁ ^ (2 * (3 : ℝ)) := by
      rw [← Real.rpow_add_one hr₁.1.ne' (2 * (3 : ℝ) - 1)]
      congr 1
      ring
    dsimp [W] at *
    calc
      (r₁ ^ (2 * (3 : ℝ) - 1) * W r₁) * r₁ = (r₁ ^ (2 * (3 : ℝ) - 1) * r₁) * W r₁ := by ring
      _ = r₁ ^ (2 * (3 : ℝ)) * W r₁ := by rw [hr_mul]
  have hW_nonneg : ∀ r₁ : ℝ, 0 ≤ W r₁ := fun r₁ ↦
    mul_nonneg (Real.exp_pos _).le
      (Finset.prod_nonneg fun _ _ ↦ one_sub_marcumQ_nonneg (by norm_num) _ _)
  have hint_le :
      (∫ r₁ in (0 : ℝ)..1, r₁ ^ (2 * (3 : ℝ)) * W r₁) ≤
        ∫ r₁ in (0 : ℝ)..1, r₁ ^ (2 * (3 : ℝ) - 1) * W r₁ := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_lit hint_ex fun r₁ hr₁ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (hW_nonneg r₁)
    have h5 : (2 * (3 : ℝ) - 1) = ((5 : ℕ) : ℝ) := by norm_num
    have h6 : (2 * (3 : ℝ)) = ((6 : ℕ) : ℝ) := by norm_num
    rw [h5, h6, Real.rpow_natCast, Real.rpow_natCast]
    exact pow_le_pow_of_le_one hr₁.1 hr₁.2 (by omega)
  have hint_ex_pos : 0 < ∫ r₁ in (0 : ℝ)..1, r₁ ^ (2 * (3 : ℝ) - 1) * W r₁ := by
    let b : ℝ := Real.sqrt (2 * 3 * 1 / (Ω₀ 2 ^ 2 * (1 - (μ₀ 2) ^ 2) * 1))
    let c : ℝ :=
      Real.exp (-3) *
        (Real.exp (-(b ^ 2 / 2)) * ((b ^ 2 / 2) ^ (3 : ℝ) / Real.Gamma (3 + 1)) * Real.exp (-1))
    have hb_sq : b ^ 2 / 2 = 4 := by
      dsimp [b, Ω₀, μ₀]
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    have hc_pos : 0 < c := by
      have hG4 : 0 < Real.Gamma (3 + 1 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
      dsimp [c]
      rw [hb_sq]
      positivity
    have hint_c :
        IntervalIntegrable (fun r₁ : ℝ ↦ r₁ ^ (2 * (3 : ℝ) - 1) * c) volume 0 1 := by
      have hp : (-1 : ℝ) < 2 * (3 : ℝ) - 1 := by norm_num
      exact (intervalIntegral.intervalIntegrable_rpow' hp).mul_continuousOn
        continuous_const.continuousOn
    have hc_pos_int : 0 < ∫ r₁ in (0 : ℝ)..1, r₁ ^ (2 * (3 : ℝ) - 1) * c := by
      have h5 : (2 * (3 : ℝ) - 1) = ((5 : ℕ) : ℝ) := by norm_num
      have hcont : ContinuousOn (fun r₁ : ℝ ↦ r₁ ^ (2 * (3 : ℝ) - 1) * c) (Icc 0 1) := by
        have : (fun r₁ : ℝ ↦ r₁ ^ (2 * (3 : ℝ) - 1) * c) = fun r₁ : ℝ ↦ r₁ ^ 5 * c := by
          ext r₁
          rw [h5, Real.rpow_natCast]
        rw [this]
        exact (by fun_prop : Continuous fun r₁ : ℝ ↦ r₁ ^ 5 * c).continuousOn
      refine intervalIntegral.integral_pos zero_lt_one hcont ?_ ?_
      · intro r₁ hr₁
        exact mul_nonneg (Real.rpow_nonneg hr₁.1.le _) hc_pos.le
      · refine ⟨1 / 2, by norm_num, ?_⟩
        exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hc_pos
    have hmono_c :
        (∫ r₁ in (0 : ℝ)..1, r₁ ^ (2 * (3 : ℝ) - 1) * c) ≤
          ∫ r₁ in (0 : ℝ)..1, r₁ ^ (2 * (3 : ℝ) - 1) * W r₁ := by
      refine intervalIntegral.integral_mono_on zero_le_one hint_c hint_ex fun r₁ hr₁ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr₁.1 _)
      have hIcc : Finset.Icc 2 2 = {2} := by rfl
      let a : ℝ := Real.sqrt (2 * 3 * (μ₀ 2) ^ 2 * r₁ ^ 2 / (Ω₀ 1 ^ 2 * (1 - (μ₀ 2) ^ 2)))
      have ha_sq : a ^ 2 / 2 = r₁ ^ 2 := by
        dsimp [a, Ω₀, μ₀]
        rw [Real.sq_sqrt (by positivity)]
        ring
      have hexp1 : Real.exp (-3) ≤ Real.exp (-(3 * r₁ ^ 2 / Ω₀ 1 ^ 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have hr1 : r₁ ^ 2 ≤ 1 := by nlinarith [hr₁.1, hr₁.2]
        dsimp [Ω₀]
        linarith
      have hmarcum_low :
          Real.exp (-(b ^ 2 / 2)) * ((b ^ 2 / 2) ^ (3 : ℝ) / Real.Gamma (3 + 1)) * Real.exp (-1) ≤
            1 - marcumQ 3 a b := by
        have hb : 0 ≤ b := Real.sqrt_nonneg _
        have hbase := exp_neg_mul_le_one_sub_marcumQ (by norm_num : (0 : ℝ) < 3) a hb
        refine le_trans ?_ hbase
        rw [mul_assoc (Real.exp (-(b ^ 2 / 2)))]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hpref : 0 ≤ (b ^ 2 / 2) ^ (3 : ℝ) / Real.Gamma (3 + 1) := by
          have : 0 < Real.Gamma (3 + 1 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
          positivity
        refine mul_le_mul_of_nonneg_left ?_ hpref
        refine Real.exp_le_exp.mpr ?_
        have hr1 : r₁ ^ 2 ≤ 1 := by nlinarith [hr₁.1, hr₁.2]
        rw [show -a ^ 2 / 2 = -(a ^ 2 / 2) by ring, ha_sq]
        linarith
      dsimp [W]
      rw [hIcc, Finset.prod_singleton]
      exact mul_le_mul hexp1 hmarcum_low (by
        have : 0 < Real.Gamma (3 + 1 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
        positivity) (Real.exp_pos _).le
    exact hc_pos_int.trans_le hmono_c
  rw [hlhs, hrhs]
  linarith

theorem exactOutageProbLiteralEq4_ne_exactOutageProb_two_port_m3 :
    exactOutageProbLiteralEq4 2 3 (fun _ ↦ 1) (fun _ ↦ 1 / 2) 1 1 ≠
      exactOutageProb 2 3 (fun _ ↦ 1) (fun _ ↦ 1 / 2) 1 1 :=
  exactOutageProbLiteralEq4_lt_exactOutageProb_two_port_m3.ne

/-! ### Appendix A Equations (9) and (10): Closed-Form Evaluation of $I_1$ -/

/-- Correlation sum factor $1 + \sum_{k=2}^N \frac{\mu_k^2}{1 - \mu_k^2}$ appearing in Appendix A
Equation (10) (`\label{Apeq2}`). -/
def corrSumFactor (N : ℕ) (μ : ℕ → ℝ) : ℝ :=
  1 + ∑ k ∈ Finset.Icc 2 N, (μ k) ^ 2 / (1 - (μ k) ^ 2)

theorem corrSumFactor_def (N : ℕ) (μ : ℕ → ℝ) :
    corrSumFactor N μ = 1 + ∑ k ∈ Finset.Icc 2 N, (μ k) ^ 2 / (1 - (μ k) ^ 2) := by
  unfold corrSumFactor
  rfl

@[simp]
theorem corrSumFactor_one (μ : ℕ → ℝ) :
    corrSumFactor 1 μ = 1 := by
  simp [corrSumFactor]

theorem corrSumFactor_pos {N : ℕ} {μ : ℕ → ℝ}
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1) :
    0 < corrSumFactor N μ := by
  rw [corrSumFactor]
  have hsum : 0 ≤ ∑ k ∈ Finset.Icc 2 N, (μ k) ^ 2 / (1 - (μ k) ^ 2) := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    exact div_nonneg (sq_nonneg (μ k)) (sub_pos.mpr (hμ k hk)).le
  linarith

/-- **Appendix A Equation (9) (`\label{Apeq1}`)**:
Intermediate integral approximation obtained by substituting the small-argument Marcum-$Q$
asymptotic `\cite[Eq.~(3)]{Xianchang}` into Equation (4) (with $\Gamma(m + 1) = m!$ for natural
fading severity $m$). -/
def approxOutageIntegralEq9 (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) (γ_th γ_bar : ℝ) : ℝ :=
  2 * m ^ m / (Real.Gamma m * (Ω 1) ^ (2 * m)) *
    ∫ r₁ in (0 : ℝ)..Real.sqrt (γ_th / γ_bar),
      r₁ ^ (2 * m - 1) * Real.exp (-(m * r₁ ^ 2 / (Ω 1) ^ 2)) *
        ∏ k ∈ Finset.Icc 2 N,
          ((m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) ^ m *
            Real.exp (-(m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2)))) /
            Real.Gamma (m + 1))

theorem approxOutageIntegralEq9_def (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) (γ_th γ_bar : ℝ) :
    approxOutageIntegralEq9 N m Ω μ γ_th γ_bar =
      2 * m ^ m / (Real.Gamma m * (Ω 1) ^ (2 * m)) *
        ∫ r₁ in (0 : ℝ)..Real.sqrt (γ_th / γ_bar),
          r₁ ^ (2 * m - 1) * Real.exp (-(m * r₁ ^ 2 / (Ω 1) ^ 2)) *
            ∏ k ∈ Finset.Icc 2 N,
              ((m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) ^ m *
                Real.exp (-(m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2)))) /
                Real.Gamma (m + 1)) := by
  unfold approxOutageIntegralEq9
  rfl

/-- Natural-order factorial specialization of **Appendix A Equation (9)** with literal $m!$
denominators. -/
theorem approxOutageIntegralEq9_natCast (N m : ℕ) (Ω μ : ℕ → ℝ) (γ_th γ_bar : ℝ) :
    approxOutageIntegralEq9 N (m : ℝ) Ω μ γ_th γ_bar =
      2 * (m : ℝ) ^ m / (Real.Gamma m * (Ω 1) ^ (2 * m)) *
        ∫ r₁ in (0 : ℝ)..Real.sqrt (γ_th / γ_bar),
          r₁ ^ (2 * (m : ℝ) - 1) * Real.exp (-((m : ℝ) * r₁ ^ 2 / (Ω 1) ^ 2)) *
            ∏ k ∈ Finset.Icc 2 N,
              (((m : ℝ) * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) ^ m *
                Real.exp (-((m : ℝ) * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2)))) /
                (m.factorial : ℝ)) := by
  rw [approxOutageIntegralEq9_def]
  have hGamma : Real.Gamma ((m : ℝ) + 1) = (m.factorial : ℝ) := by
    exact_mod_cast Real.Gamma_nat_eq_factorial m
  have hpow2 : (Ω 1) ^ (2 * (m : ℝ)) = (Ω 1) ^ (2 * m) := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, Real.rpow_natCast]
  simp_rw [hGamma, Real.rpow_natCast, hpow2]

/-- **Appendix A Equation (10) (`\label{Apeq2}`)**:
Closed-form evaluation of the integral $I_1$ in Equation (9) via Gradshteyn & Ryzhik
`\cite[Eq.~(3.381.1)]{Gradshteyn}`. -/
def approxOutageClosedFormEq10 (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) (γ_th γ_bar : ℝ) : ℝ :=
  (m * γ_th) ^ m / (Real.Gamma m * (Ω 1) ^ (2 * m) * γ_bar ^ m * Real.Gamma (m + 1) ^ (N - 1)) *
    (m * γ_th * corrSumFactor N μ / ((Ω 1) ^ 2 * γ_bar)) ^ (-m) *
    TauCeti.lowerIncompleteGamma m (m * γ_th * corrSumFactor N μ / ((Ω 1) ^ 2 * γ_bar)) *
    ∏ k ∈ Finset.Icc 2 N, (m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) ^ m

theorem approxOutageClosedFormEq10_def (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) (γ_th γ_bar : ℝ) :
    approxOutageClosedFormEq10 N m Ω μ γ_th γ_bar =
      (m * γ_th) ^ m /
          (Real.Gamma m * (Ω 1) ^ (2 * m) * γ_bar ^ m * Real.Gamma (m + 1) ^ (N - 1)) *
        (m * γ_th * corrSumFactor N μ / ((Ω 1) ^ 2 * γ_bar)) ^ (-m) *
        TauCeti.lowerIncompleteGamma m (m * γ_th * corrSumFactor N μ / ((Ω 1) ^ 2 * γ_bar)) *
        ∏ k ∈ Finset.Icc 2 N, (m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) ^ m := by
  unfold approxOutageClosedFormEq10
  rfl

/-- Natural-order factorial specialization of **Appendix A Equation (10)** with literal
$(m!)^{N-1}$ denominator. -/
theorem approxOutageClosedFormEq10_natCast (N m : ℕ) (Ω μ : ℕ → ℝ) (γ_th γ_bar : ℝ) :
    approxOutageClosedFormEq10 N (m : ℝ) Ω μ γ_th γ_bar =
      ((m : ℝ) * γ_th) ^ m /
          (Real.Gamma m * (Ω 1) ^ (2 * m) * γ_bar ^ m * (m.factorial : ℝ) ^ (N - 1)) *
        ((m : ℝ) * γ_th * corrSumFactor N μ / ((Ω 1) ^ 2 * γ_bar)) ^ (-(m : ℝ)) *
        TauCeti.lowerIncompleteGamma m
          ((m : ℝ) * γ_th * corrSumFactor N μ / ((Ω 1) ^ 2 * γ_bar)) *
        ∏ k ∈ Finset.Icc 2 N, ((m : ℝ) * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) ^ m := by
  unfold approxOutageClosedFormEq10
  have hGamma : Real.Gamma ((m : ℝ) + 1) = (m.factorial : ℝ) := by
    exact_mod_cast Real.Gamma_nat_eq_factorial m
  have hpow2 : (Ω 1) ^ (2 * (m : ℝ)) = (Ω 1) ^ (2 * m) := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, Real.rpow_natCast]
  simp_rw [hGamma, Real.rpow_natCast, hpow2]

/-- Product-of-exponentials factorization inside the integrand $I_1$ of Appendix A Equation (9). -/
private theorem prod_integrand_eq9_factor (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) (γ_th γ_bar r₁ : ℝ)
    (hN : 1 ≤ N) :
    Real.exp (-(m * r₁ ^ 2 / (Ω 1) ^ 2)) *
        ∏ k ∈ Finset.Icc 2 N,
          ((m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) ^ m *
            Real.exp (-(m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2)))) /
            Real.Gamma (m + 1)) =
      ((∏ k ∈ Finset.Icc 2 N, (m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) ^ m) /
          Real.Gamma (m + 1) ^ (N - 1)) *
        Real.exp (-(m * corrSumFactor N μ / (Ω 1) ^ 2 * r₁ ^ 2)) := by
  have hcard : (Finset.Icc 2 N).card = N - 1 := by
    rw [Nat.card_Icc]
    omega
  have hprod_div :
      (∏ k ∈ Finset.Icc 2 N,
        ((m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) ^ m *
          Real.exp (-(m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2)))) /
          Real.Gamma (m + 1))) =
      ((∏ k ∈ Finset.Icc 2 N, (m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) ^ m) *
        ∏ k ∈ Finset.Icc 2 N,
          Real.exp (-(m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2))))) /
        Real.Gamma (m + 1) ^ (N - 1) := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, hcard]
  have hexp_prod :
      Real.exp (-(m * r₁ ^ 2 / (Ω 1) ^ 2)) *
        (∏ k ∈ Finset.Icc 2 N,
          Real.exp (-(m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2))))) =
      Real.exp (-(m * corrSumFactor N μ / (Ω 1) ^ 2 * r₁ ^ 2)) := by
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    have hsum :
        (∑ k ∈ Finset.Icc 2 N, -(m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2)))) =
          -(m * r₁ ^ 2 / (Ω 1) ^ 2) * ∑ k ∈ Finset.Icc 2 N, (μ k) ^ 2 / (1 - (μ k) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [neg_mul, ← div_mul_div_comm]
      congr 1
      ring
    rw [hsum, corrSumFactor]
    ring
  rw [hprod_div]
  calc
    Real.exp (-(m * r₁ ^ 2 / (Ω 1) ^ 2)) *
        (((∏ k ∈ Finset.Icc 2 N, (m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) ^ m) *
          ∏ k ∈ Finset.Icc 2 N,
            Real.exp (-(m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2))))) /
          Real.Gamma (m + 1) ^ (N - 1))
      = ((∏ k ∈ Finset.Icc 2 N, (m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) ^ m) /
          Real.Gamma (m + 1) ^ (N - 1)) *
        (Real.exp (-(m * r₁ ^ 2 / (Ω 1) ^ 2)) *
          ∏ k ∈ Finset.Icc 2 N,
            Real.exp (-(m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2))))) := by ring
    _ = ((∏ k ∈ Finset.Icc 2 N, (m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) ^ m) /
          Real.Gamma (m + 1) ^ (N - 1)) *
        Real.exp (-(m * corrSumFactor N μ / (Ω 1) ^ 2 * r₁ ^ 2)) := by rw [hexp_prod]

/-- **Derivation of Appendix A Equation (10) from Equation (9)**:
For $N \ge 1$, $m > 0$, $\Omega_1 > 0$, $|\mu_k| < 1$ ($2 \le k \le N$), $\gamma_{\mathrm{th}} > 0$,
and $\overline{\gamma} > 0$, the integral in Equation (9) evaluates in exact closed form to
Equation (10). -/
theorem approxOutageIntegralEq9_eq_approxOutageClosedFormEq10
    {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ} {γ_th γ_bar : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1)
    (hγ_th : 0 < γ_th) (hγ_bar : 0 < γ_bar) :
    approxOutageIntegralEq9 N m Ω μ γ_th γ_bar =
      approxOutageClosedFormEq10 N m Ω μ γ_th γ_bar := by
  have hcorr_pos : 0 < corrSumFactor N μ := corrSumFactor_pos hμ
  have hC : 0 < m * corrSumFactor N μ / (Ω 1) ^ 2 :=
    div_pos (mul_pos hm hcorr_pos) (sq_pos_of_pos hΩ₁)
  have hR : 0 ≤ Real.sqrt (γ_th / γ_bar) := Real.sqrt_nonneg _
  have hint_rew :
      (fun r₁ : ℝ ↦
        r₁ ^ (2 * m - 1) * Real.exp (-(m * r₁ ^ 2 / (Ω 1) ^ 2)) *
          ∏ k ∈ Finset.Icc 2 N,
            ((m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) ^ m *
              Real.exp (-(m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2)))) /
              Real.Gamma (m + 1))) =
      fun r₁ : ℝ ↦
        ((1 / 2 : ℝ) *
          ((∏ k ∈ Finset.Icc 2 N, (m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) ^ m) /
            Real.Gamma (m + 1) ^ (N - 1))) *
          (2 * r₁ ^ (2 * m - 1) * Real.exp (-(m * corrSumFactor N μ / (Ω 1) ^ 2 * r₁ ^ 2))) := by
    ext r₁
    rw [mul_assoc (r₁ ^ (2 * m - 1)), prod_integrand_eq9_factor N m Ω μ γ_th γ_bar r₁ hN]
    ring
  unfold approxOutageIntegralEq9 approxOutageClosedFormEq10
  rw [hint_rew, intervalIntegral.integral_const_mul,
    integral_two_mul_rpow_mul_exp_neg_sq hm hC hR,
    Real.sq_sqrt (div_pos hγ_th hγ_bar).le]
  have harg :
      m * corrSumFactor N μ / (Ω 1) ^ 2 * (γ_th / γ_bar) =
        m * γ_th * corrSumFactor N μ / ((Ω 1) ^ 2 * γ_bar) := by ring
  rw [harg]
  have hx_pos : 0 < γ_th / γ_bar := div_pos hγ_th hγ_bar
  have hscale :
      (m * corrSumFactor N μ / (Ω 1) ^ 2) ^ (-m) =
        (m * γ_th) ^ m / (m ^ m * γ_bar ^ m) *
          (m * γ_th * corrSumFactor N μ / ((Ω 1) ^ 2 * γ_bar)) ^ (-m) := by
    have h1 :
        m * γ_th * corrSumFactor N μ / ((Ω 1) ^ 2 * γ_bar) =
          (m * corrSumFactor N μ / (Ω 1) ^ 2) * (γ_th / γ_bar) := by ring
    rw [h1, Real.mul_rpow hC.le hx_pos.le, Real.mul_rpow hm.le hγ_th.le]
    have h2 : (γ_th / γ_bar) ^ (-m) = γ_bar ^ m / γ_th ^ m := by
      rw [Real.rpow_neg hx_pos.le, Real.div_rpow hγ_th.le hγ_bar.le, inv_div]
    rw [h2]
    have hm_ne : m ^ m ≠ 0 := (Real.rpow_pos_of_pos hm m).ne'
    have hth_ne : γ_th ^ m ≠ 0 := (Real.rpow_pos_of_pos hγ_th m).ne'
    have hbar_ne : γ_bar ^ m ≠ 0 := (Real.rpow_pos_of_pos hγ_bar m).ne'
    field_simp
  rw [hscale]
  have hm_ne : m ^ m ≠ 0 := (Real.rpow_pos_of_pos hm m).ne'
  have hcoeff :
      2 * m ^ m / (Real.Gamma m * (Ω 1) ^ (2 * m)) * ((1 / 2 : ℝ) / Real.Gamma (m + 1) ^ (N - 1)) *
        ((m * γ_th) ^ m / (m ^ m * γ_bar ^ m)) =
      (m * γ_th) ^ m /
        (Real.Gamma m * (Ω 1) ^ (2 * m) * γ_bar ^ m * Real.Gamma (m + 1) ^ (N - 1)) := by
    field_simp
  calc
    2 * m ^ m / (Real.Gamma m * (Ω 1) ^ (2 * m)) *
        (1 / 2 *
          ((∏ k ∈ Finset.Icc 2 N, (m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) ^ m) /
            Real.Gamma (m + 1) ^ (N - 1)) *
          ((m * γ_th) ^ m / (m ^ m * γ_bar ^ m) *
            (m * γ_th * corrSumFactor N μ / ((Ω 1) ^ 2 * γ_bar)) ^ (-m) *
            TauCeti.lowerIncompleteGamma m
              (m * γ_th * corrSumFactor N μ / ((Ω 1) ^ 2 * γ_bar))))
      = (2 * m ^ m / (Real.Gamma m * (Ω 1) ^ (2 * m)) *
          ((1 / 2 : ℝ) / Real.Gamma (m + 1) ^ (N - 1)) *
          ((m * γ_th) ^ m / (m ^ m * γ_bar ^ m))) *
        (m * γ_th * corrSumFactor N μ / ((Ω 1) ^ 2 * γ_bar)) ^ (-m) *
        TauCeti.lowerIncompleteGamma m (m * γ_th * corrSumFactor N μ / ((Ω 1) ^ 2 * γ_bar)) *
        ∏ k ∈ Finset.Icc 2 N, (m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) ^ m := by ring
    _ = _ := by rw [hcoeff]

end Papers.arxiv_2309_08423
