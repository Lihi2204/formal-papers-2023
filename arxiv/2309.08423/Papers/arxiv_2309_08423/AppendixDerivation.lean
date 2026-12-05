module

public import PaperLib.Analysis.SpecialFunctions.GammaNeuman
public import Papers.arxiv_2309_08423.ExactOutage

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
# Appendix A Small-Argument CDF Asymptotics and Sandwich Bounds (`arXiv:2309.08423v1`)

This module formalizes Appendix A Equation (11) (`\label{Apeq3}`) and Equation (7b)
(`\label{eq7b}`):
1. The leading asymptotic coefficient $a_0$ (`asymptoticCoeffA0`), exponent $b_0 = m N$
   (`asymptoticExponentB0`), and power-law cumulative distribution function
   $F_{g_{\mathrm{FAS}}}(x) \simeq a_0 x^{m N}$ (`fasAsymptoticCDF`).
2. The small-$x$ asymptotic equivalence
   $\lim_{x \to 0^+} \frac{P_{\mathrm{out}}^{\mathrm{Eq10}}(x \overline{\gamma})}{a_0 x^{m N}} = 1$
   of the closed-form integral evaluation Equation (10).
3. Non-asymptotic lower and upper sandwich bounds between the exact single-integral outage
   probability Equation (4) (`exactOutageProb`) and Equation (9) (`approxOutageIntegralEq9`),
   establishing that the exact outage probability itself satisfies
   $\lim_{x \to 0^+} \frac{P_{\mathrm{out}}^{\mathrm{exact}}(x \overline{\gamma})}
     {a_0 x^{m N}} = 1$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2309_08423

/-! ### Appendix A Equation (11): Small-$x$ Asymptotic Behavior of the FAS CDF -/

/-- **Equation (7b) and Appendix A Equation (11) (`\label{eq7b}`, `\label{Apeq3}`)**:
Leading asymptotic coefficient
$$a_0 = \frac{m^{m-1}}{\Gamma(m)\,\Omega_1^{2m}\,\Gamma(m+1)^{N-1}}
  \prod_{k=2}^N \left(\frac{m}{\Omega_k^2 (1 - \mu_k^2)}\right)^m$$
of the FAS channel gain cumulative distribution function $F_{g_{\mathrm{FAS}}}(x) \simeq a_0 x^{mN}$
as $x \to 0^+$. -/
def asymptoticCoeffA0 (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) : ℝ :=
  m ^ (m - 1) / (Real.Gamma m * (Ω 1) ^ (2 * m) * Real.Gamma (m + 1) ^ (N - 1)) *
    ∏ k ∈ Finset.Icc 2 N, (m / ((Ω k) ^ 2 * (1 - (μ k) ^ 2))) ^ m

theorem asymptoticCoeffA0_def (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) :
    asymptoticCoeffA0 N m Ω μ =
      m ^ (m - 1) / (Real.Gamma m * (Ω 1) ^ (2 * m) * Real.Gamma (m + 1) ^ (N - 1)) *
        ∏ k ∈ Finset.Icc 2 N, (m / ((Ω k) ^ 2 * (1 - (μ k) ^ 2))) ^ m := by
  unfold asymptoticCoeffA0
  rfl

/-- Natural-order factorial specialization of **Equation (7b)** with literal $(m!)^{N-1}$
denominator. -/
theorem asymptoticCoeffA0_natCast (N m : ℕ) (Ω μ : ℕ → ℝ) :
    asymptoticCoeffA0 N (m : ℝ) Ω μ =
      (m : ℝ) ^ ((m : ℝ) - 1) /
          (Real.Gamma m * (Ω 1) ^ (2 * m) * (m.factorial : ℝ) ^ (N - 1)) *
        ∏ k ∈ Finset.Icc 2 N, ((m : ℝ) / ((Ω k) ^ 2 * (1 - (μ k) ^ 2))) ^ m := by
  unfold asymptoticCoeffA0
  have hGamma : Real.Gamma ((m : ℝ) + 1) = (m.factorial : ℝ) := by
    exact_mod_cast Real.Gamma_nat_eq_factorial m
  have hpow2 : (Ω 1) ^ (2 * (m : ℝ)) = (Ω 1) ^ (2 * m) := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, Real.rpow_natCast]
  simp_rw [hGamma, Real.rpow_natCast, hpow2]

theorem asymptoticCoeffA0_pos {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ}
    (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1) :
    0 < asymptoticCoeffA0 N m Ω μ := by
  unfold asymptoticCoeffA0
  have hG : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm
  have hG1 : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hΩ₁_pow : 0 < (Ω 1) ^ (2 * m) := Real.rpow_pos_of_pos hΩ₁ (2 * m)
  have hprod : 0 < ∏ k ∈ Finset.Icc 2 N, (m / ((Ω k) ^ 2 * (1 - (μ k) ^ 2))) ^ m := by
    refine Finset.prod_pos fun k hk ↦ ?_
    refine Real.rpow_pos_of_pos ?_ m
    exact div_pos hm (mul_pos (sq_pos_of_pos (hΩ k hk)) (sub_pos.mpr (hμ k hk)))
  positivity

@[simp]
theorem asymptoticCoeffA0_one_port (m : ℝ) (Ω μ : ℕ → ℝ) :
    asymptoticCoeffA0 1 m Ω μ = m ^ (m - 1) / (Real.Gamma m * (Ω 1) ^ (2 * m)) := by
  simp [asymptoticCoeffA0]

/-- Leading asymptotic exponent $b_0 = m N$ in Appendix A Equation (11) (`\label{Apeq3}`). -/
def asymptoticExponentB0 (N : ℕ) (m : ℝ) : ℝ :=
  m * (N : ℝ)

@[simp]
theorem asymptoticExponentB0_def (N : ℕ) (m : ℝ) :
    asymptoticExponentB0 N m = m * (N : ℝ) := by
  unfold asymptoticExponentB0
  rfl

/-- **Appendix A Equation (11) (`\label{Apeq3}`)**:
Leading small-$x$ asymptotic cumulative distribution function
$F_{g_{\mathrm{FAS}}}^{\mathrm{asymp}}(x) = a_0 x^{m N}$ of the FAS channel gain. -/
def fasAsymptoticCDF (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) (x : ℝ) : ℝ :=
  asymptoticCoeffA0 N m Ω μ * x ^ (m * (N : ℝ))

theorem fasAsymptoticCDF_def (N : ℕ) (m : ℝ) (Ω μ : ℕ → ℝ) (x : ℝ) :
    fasAsymptoticCDF N m Ω μ x = asymptoticCoeffA0 N m Ω μ * x ^ (m * (N : ℝ)) := by
  unfold fasAsymptoticCDF
  rfl

theorem fasAsymptoticCDF_pos {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ} {x : ℝ}
    (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1) (hx : 0 < x) :
    0 < fasAsymptoticCDF N m Ω μ x :=
  mul_pos (asymptoticCoeffA0_pos hm hΩ₁ hΩ hμ) (Real.rpow_pos_of_pos hx _)

/-- Exact algebraic reduction in Appendix A lines 439–445: substituting
$P_{\mathrm{out}}(x \overline{\gamma})$ into Equation (10) separates into `fasAsymptoticCDF`
times the normalized incomplete gamma ratio $\frac{\Upsilon(m, c x)}{(c x)^m / m}$. -/
theorem approxOutageClosedFormEq10_eq_fasAsymptoticCDF_mul_ratio
    {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ} {x γ_bar : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1)
    (hx : 0 < x) (hγ_bar : 0 < γ_bar) :
    approxOutageClosedFormEq10 N m Ω μ (x * γ_bar) γ_bar =
      fasAsymptoticCDF N m Ω μ x *
        (TauCeti.lowerIncompleteGamma m (m * corrSumFactor N μ / (Ω 1) ^ 2 * x) /
          ((m * corrSumFactor N μ / (Ω 1) ^ 2 * x) ^ m / m)) := by
  have hcorr_pos : 0 < corrSumFactor N μ := corrSumFactor_pos hμ
  have hC : 0 < m * corrSumFactor N μ / (Ω 1) ^ 2 :=
    div_pos (mul_pos hm hcorr_pos) (sq_pos_of_pos hΩ₁)
  have hCx : 0 < m * corrSumFactor N μ / (Ω 1) ^ 2 * x := mul_pos hC hx
  have harg :
      m * (x * γ_bar) * corrSumFactor N μ / ((Ω 1) ^ 2 * γ_bar) =
        m * corrSumFactor N μ / (Ω 1) ^ 2 * x := by
    have hbar_ne : γ_bar ≠ 0 := hγ_bar.ne'
    field_simp
  have hprod_x :
      (∏ k ∈ Finset.Icc 2 N, (m * (x * γ_bar) / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) ^ m) =
        (∏ k ∈ Finset.Icc 2 N, (m / ((Ω k) ^ 2 * (1 - (μ k) ^ 2))) ^ m) *
          x ^ (m * ((N : ℝ) - 1)) := by
    have hcard : (Finset.Icc 2 N).card = N - 1 := by
      rw [Nat.card_Icc]
      omega
    have hterm : ∀ k ∈ Finset.Icc 2 N,
        (m * (x * γ_bar) / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) ^ m =
          (m / ((Ω k) ^ 2 * (1 - (μ k) ^ 2))) ^ m * x ^ m := by
      intro k hk
      have hbar_ne : γ_bar ≠ 0 := hγ_bar.ne'
      have h1 :
          m * (x * γ_bar) / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar) =
            (m / ((Ω k) ^ 2 * (1 - (μ k) ^ 2))) * x := by
        field_simp
      have hck : 0 < m / ((Ω k) ^ 2 * (1 - (μ k) ^ 2)) :=
        div_pos hm (mul_pos (sq_pos_of_pos (hΩ k hk)) (sub_pos.mpr (hμ k hk)))
      rw [h1, Real.mul_rpow hck.le hx.le]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, hcard,
      ← Real.rpow_natCast (x ^ m), ← Real.rpow_mul hx.le, Nat.cast_sub hN, Nat.cast_one]
  rw [approxOutageClosedFormEq10_def]
  rw [fasAsymptoticCDF_def, asymptoticCoeffA0_def]
  rw [harg, hprod_x]
  have hmx : (m * (x * γ_bar)) ^ m = m ^ m * x ^ m * γ_bar ^ m := by
    rw [show m * (x * γ_bar) = (m * x) * γ_bar by ring,
      Real.mul_rpow (mul_pos hm hx).le hγ_bar.le, Real.mul_rpow hm.le hx.le]
  have hm_pow : m ^ m = m ^ (m - 1) * m := by
    rw [← Real.rpow_add_one hm.ne' (m - 1)]
    congr 1
    ring
  have hx_pow : x ^ (m * (N : ℝ)) = x ^ m * x ^ (m * ((N : ℝ) - 1)) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hCx_cancel :
      (m * corrSumFactor N μ / (Ω 1) ^ 2 * x) ^ (-m) *
        (m * corrSumFactor N μ / (Ω 1) ^ 2 * x) ^ m = 1 := by
    rw [← Real.rpow_add hCx, neg_add_cancel, Real.rpow_zero]
  rw [hmx, hm_pow, hx_pow]
  have hG_ne : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hΩ_ne : (Ω 1) ^ (2 * m) ≠ 0 := (Real.rpow_pos_of_pos hΩ₁ (2 * m)).ne'
  have hbar_ne : γ_bar ^ m ≠ 0 := (Real.rpow_pos_of_pos hγ_bar m).ne'
  have hfac_ne : Real.Gamma (m + 1) ^ (N - 1) ≠ 0 :=
    pow_ne_zero (N - 1) (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hCx_pos : (m * corrSumFactor N μ / (Ω 1) ^ 2 * x) ^ m ≠ 0 :=
    (Real.rpow_pos_of_pos hCx m).ne'
  have hm_ne : m ≠ 0 := hm.ne'
  calc
    m ^ (m - 1) * m * x ^ m * γ_bar ^ m /
        (Real.Gamma m * (Ω 1) ^ (2 * m) * γ_bar ^ m * Real.Gamma (m + 1) ^ (N - 1)) *
        (m * corrSumFactor N μ / (Ω 1) ^ 2 * x) ^ (-m) *
        TauCeti.lowerIncompleteGamma m (m * corrSumFactor N μ / (Ω 1) ^ 2 * x) *
        ((∏ k ∈ Finset.Icc 2 N, (m / ((Ω k) ^ 2 * (1 - (μ k) ^ 2))) ^ m) *
          x ^ (m * ((N : ℝ) - 1)))
      = (m ^ (m - 1) / (Real.Gamma m * (Ω 1) ^ (2 * m) * Real.Gamma (m + 1) ^ (N - 1)) *
          (∏ k ∈ Finset.Icc 2 N, (m / ((Ω k) ^ 2 * (1 - (μ k) ^ 2))) ^ m) *
          (x ^ m * x ^ (m * ((N : ℝ) - 1)))) *
        ((m * corrSumFactor N μ / (Ω 1) ^ 2 * x) ^ (-m) *
          (m * corrSumFactor N μ / (Ω 1) ^ 2 * x) ^ m) *
        (TauCeti.lowerIncompleteGamma m (m * corrSumFactor N μ / (Ω 1) ^ 2 * x) /
          ((m * corrSumFactor N μ / (Ω 1) ^ 2 * x) ^ m / m)) := by
      field_simp
    _ = _ := by rw [hCx_cancel, mul_one]

/-- **Appendix A Equation (11) Limit for Equation (10)**:
As $x = \gamma_{\mathrm{th}} / \overline{\gamma} \to 0^+$, the closed-form approximation
`approxOutageClosedFormEq10` is asymptotically equivalent to $a_0 x^{m N}$:
$$\lim_{x \to 0^+} \frac{P_{\mathrm{out}}^{\mathrm{Eq10}}(x \overline{\gamma})}
  {a_0 x^{m N}} = 1.$$ -/
theorem tendsto_approxOutageClosedFormEq10_div_fasAsymptoticCDF
    {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ} {γ_bar : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1) (hγ_bar : 0 < γ_bar) :
    Tendsto
      (fun x : ℝ ↦
        approxOutageClosedFormEq10 N m Ω μ (x * γ_bar) γ_bar / fasAsymptoticCDF N m Ω μ x)
      (𝓝[>] 0) (𝓝 1) := by
  let C : ℝ := m * corrSumFactor N μ / (Ω 1) ^ 2
  have hC : 0 < C := div_pos (mul_pos hm (corrSumFactor_pos hμ)) (sq_pos_of_pos hΩ₁)
  have hscale : Tendsto (fun x : ℝ ↦ C * x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous fun x : ℝ ↦ C * x := by fun_prop
      simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact mul_pos hC hx
  have hlim := (Real.tendsto_lowerIncompleteGamma_div_rpow_nhdsGT_zero hm).comp hscale
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  dsimp [Function.comp_apply, C]
  rw [approxOutageClosedFormEq10_eq_fasAsymptoticCDF_mul_ratio hN hm hΩ₁ hΩ hμ hx hγ_bar,
    mul_div_cancel_left₀ _ (fasAsymptoticCDF_pos hm hΩ₁ hΩ hμ hx).ne']

/-- Non-asymptotic lower bound comparing the exact single-integral outage probability Equation (4)
and the intermediate integral Equation (9): for $\gamma_{\mathrm{th}} \ge 0$,
$$\left(\prod_{k=2}^N \exp\!\left(-\frac{m \gamma_{\mathrm{th}}}
  {\Omega_k^2 (1 - \mu_k^2) \overline{\gamma}}\right)\right)
  P_{\mathrm{out}}^{\mathrm{Eq9}}(\gamma_{\mathrm{th}}) \le
  P_{\mathrm{out}}^{\mathrm{exact}}(\gamma_{\mathrm{th}}).$$ -/
theorem mul_approxOutageIntegralEq9_le_exactOutageProb
    {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ} {γ_th γ_bar : ℝ}
    (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1)
    (hγ_th : 0 ≤ γ_th) (hγ_bar : 0 < γ_bar) :
    (∏ k ∈ Finset.Icc 2 N,
        Real.exp (-(m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)))) *
      approxOutageIntegralEq9 N m Ω μ γ_th γ_bar ≤
    exactOutageProb N m Ω μ γ_th γ_bar := by
  have hpref_nonneg : 0 ≤ 2 * m ^ m / (Real.Gamma m * (Ω 1) ^ (2 * m)) := by
    have hG : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm
    have hΩ₁_pow : 0 < (Ω 1) ^ (2 * m) := Real.rpow_pos_of_pos hΩ₁ (2 * m)
    positivity
  rw [approxOutageIntegralEq9_def, exactOutageProb_def, mul_left_comm (∏ k ∈ Finset.Icc 2 N, _)]
  refine mul_le_mul_of_nonneg_left ?_ hpref_nonneg
  rw [← intervalIntegral.integral_const_mul]
  have hR : 0 ≤ Real.sqrt (γ_th / γ_bar) := Real.sqrt_nonneg _
  have hp : (-1 : ℝ) < 2 * m - 1 := by linarith
  have hint_lhs :
      IntervalIntegrable
        (fun r₁ : ℝ ↦
          (∏ k ∈ Finset.Icc 2 N,
              Real.exp (-(m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)))) *
            (r₁ ^ (2 * m - 1) * Real.exp (-(m * r₁ ^ 2 / (Ω 1) ^ 2)) *
              ∏ k ∈ Finset.Icc 2 N,
                ((m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) ^ m *
                  Real.exp (-(m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2)))) /
                  Real.Gamma (m + 1))))
        volume 0 (Real.sqrt (γ_th / γ_bar)) := by
    have hcont :
        Continuous fun r₁ : ℝ ↦
          (∏ k ∈ Finset.Icc 2 N,
              Real.exp (-(m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)))) *
            (Real.exp (-(m * r₁ ^ 2 / (Ω 1) ^ 2)) *
              ∏ k ∈ Finset.Icc 2 N,
                ((m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) ^ m *
                  Real.exp (-(m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2)))) /
                  Real.Gamma (m + 1))) := by fun_prop
    exact ((intervalIntegral.intervalIntegrable_rpow' hp).mul_continuousOn
      hcont.continuousOn).congr fun r₁ _ ↦ by ring
  have hint_rhs :=
    intervalIntegrable_exactOutageProb_integrand N hm Ω μ γ_th γ_bar (Real.sqrt (γ_th / γ_bar)) hR
  refine intervalIntegral.integral_mono_on hR hint_lhs hint_rhs fun r₁ hr₁ ↦ ?_
  rw [mul_comm (∏ k ∈ Finset.Icc 2 N, _), mul_assoc (r₁ ^ (2 * m - 1) * _),
    ← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (Real.rpow_nonneg hr₁.1 _) (Real.exp_pos _).le)
  refine Finset.prod_le_prod₀ (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · have hG1 : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hpow : 0 ≤ (m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) ^ m := by
      refine Real.rpow_nonneg ?_ m
      exact div_nonneg (by positivity)
        (mul_pos (mul_pos (sq_pos_of_pos (hΩ k hk)) (sub_pos.mpr (hμ k hk))) hγ_bar).le
    positivity
  · let a_k : ℝ := Real.sqrt (2 * m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2)))
    let b_k : ℝ := Real.sqrt (2 * m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar))
    have ha_sq : a_k ^ 2 / 2 = m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2)) := by
      dsimp [a_k]
      have hnonneg : 0 ≤ 2 * m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2)) :=
        div_nonneg (by positivity) (mul_pos (sq_pos_of_pos hΩ₁) (sub_pos.mpr (hμ k hk))).le
      rw [Real.sq_sqrt hnonneg]
      ring
    have hb_sq : b_k ^ 2 / 2 = m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar) := by
      dsimp [b_k]
      have hnonneg : 0 ≤ 2 * m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar) :=
        div_nonneg (by positivity)
          (mul_pos (mul_pos (sq_pos_of_pos (hΩ k hk)) (sub_pos.mpr (hμ k hk))) hγ_bar).le
      rw [Real.sq_sqrt hnonneg]
      ring
    have hb_k : 0 ≤ b_k := Real.sqrt_nonneg _
    have hlow := exp_neg_mul_le_one_sub_marcumQ hm a_k hb_k
    have ha_neg : -a_k ^ 2 / 2 = -(a_k ^ 2 / 2) := by ring
    rw [ha_neg, ha_sq, hb_sq] at hlow
    refine le_trans ?_ hlow
    ring_nf
    rfl

/-- Non-asymptotic upper bound comparing the exact single-integral outage probability Equation (4)
and the intermediate integral Equation (9): for $\gamma_{\mathrm{th}} \ge 0$,
$$P_{\mathrm{out}}^{\mathrm{exact}}(\gamma_{\mathrm{th}}) \le
  \left(\prod_{k=2}^N \exp\!\left(\frac{m \mu_k^2 \gamma_{\mathrm{th}}^2}
    {\Omega_1^2 \Omega_k^2 (1 - \mu_k^2)^2 \overline{\gamma}^2}\right)\right)
  P_{\mathrm{out}}^{\mathrm{Eq9}}(\gamma_{\mathrm{th}}).$$ -/
theorem exactOutageProb_le_mul_approxOutageIntegralEq9
    {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ} {γ_th γ_bar : ℝ}
    (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1)
    (hγ_th : 0 ≤ γ_th) (hγ_bar : 0 < γ_bar) :
    exactOutageProb N m Ω μ γ_th γ_bar ≤
      (∏ k ∈ Finset.Icc 2 N,
          Real.exp (m * (μ k) ^ 2 * γ_th ^ 2 /
            ((Ω 1) ^ 2 * (Ω k) ^ 2 * (1 - (μ k) ^ 2) ^ 2 * γ_bar ^ 2))) *
        approxOutageIntegralEq9 N m Ω μ γ_th γ_bar := by
  have hpref_nonneg : 0 ≤ 2 * m ^ m / (Real.Gamma m * (Ω 1) ^ (2 * m)) := by
    have hG : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm
    have hΩ₁_pow : 0 < (Ω 1) ^ (2 * m) := Real.rpow_pos_of_pos hΩ₁ (2 * m)
    positivity
  rw [approxOutageIntegralEq9_def, exactOutageProb_def, mul_left_comm (∏ k ∈ Finset.Icc 2 N, _)]
  refine mul_le_mul_of_nonneg_left ?_ hpref_nonneg
  rw [← intervalIntegral.integral_const_mul]
  have hR : 0 ≤ Real.sqrt (γ_th / γ_bar) := Real.sqrt_nonneg _
  have hp : (-1 : ℝ) < 2 * m - 1 := by linarith
  have hint_rhs :
      IntervalIntegrable
        (fun r₁ : ℝ ↦
          (∏ k ∈ Finset.Icc 2 N,
              Real.exp (m * (μ k) ^ 2 * γ_th ^ 2 /
                ((Ω 1) ^ 2 * (Ω k) ^ 2 * (1 - (μ k) ^ 2) ^ 2 * γ_bar ^ 2))) *
            (r₁ ^ (2 * m - 1) * Real.exp (-(m * r₁ ^ 2 / (Ω 1) ^ 2)) *
              ∏ k ∈ Finset.Icc 2 N,
                ((m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) ^ m *
                  Real.exp (-(m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2)))) /
                  Real.Gamma (m + 1))))
        volume 0 (Real.sqrt (γ_th / γ_bar)) := by
    have hcont :
        Continuous fun r₁ : ℝ ↦
          (∏ k ∈ Finset.Icc 2 N,
              Real.exp (m * (μ k) ^ 2 * γ_th ^ 2 /
                ((Ω 1) ^ 2 * (Ω k) ^ 2 * (1 - (μ k) ^ 2) ^ 2 * γ_bar ^ 2))) *
            (Real.exp (-(m * r₁ ^ 2 / (Ω 1) ^ 2)) *
              ∏ k ∈ Finset.Icc 2 N,
                ((m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) ^ m *
                  Real.exp (-(m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2)))) /
                  Real.Gamma (m + 1))) := by fun_prop
    exact ((intervalIntegral.intervalIntegrable_rpow' hp).mul_continuousOn
      hcont.continuousOn).congr fun r₁ _ ↦ by ring
  have hint_lhs :=
    intervalIntegrable_exactOutageProb_integrand N hm Ω μ γ_th γ_bar (Real.sqrt (γ_th / γ_bar)) hR
  refine intervalIntegral.integral_mono_on hR hint_lhs hint_rhs fun r₁ hr₁ ↦ ?_
  rw [mul_comm (∏ k ∈ Finset.Icc 2 N, _), mul_assoc (r₁ ^ (2 * m - 1) * _),
    ← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (Real.rpow_nonneg hr₁.1 _) (Real.exp_pos _).le)
  refine Finset.prod_le_prod₀ (fun k _ ↦ one_sub_marcumQ_nonneg hm.le _ _) (fun k hk ↦ ?_)
  let a_k : ℝ := Real.sqrt (2 * m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2)))
  let b_k : ℝ := Real.sqrt (2 * m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar))
  have ha_sq2 : a_k ^ 2 = 2 * m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2)) := by
    dsimp [a_k]
    exact Real.sq_sqrt (div_nonneg (by positivity)
      (mul_pos (sq_pos_of_pos hΩ₁) (sub_pos.mpr (hμ k hk))).le)
  have hb_sq2 : b_k ^ 2 = 2 * m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar) := by
    dsimp [b_k]
    exact Real.sq_sqrt (div_nonneg (by positivity)
      (mul_pos (mul_pos (sq_pos_of_pos (hΩ k hk)) (sub_pos.mpr (hμ k hk))) hγ_bar).le)
  have ha_sq : a_k ^ 2 / 2 = m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2)) := by
    rw [ha_sq2]
    ring
  have hb_sq : b_k ^ 2 / 2 = m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar) := by
    rw [hb_sq2]
    ring
  have hb_k : 0 ≤ b_k := Real.sqrt_nonneg _
  have hhigh := one_sub_marcumQ_le_exp_mul hm a_k hb_k
  have ha_neg : -a_k ^ 2 / 2 = -(a_k ^ 2 / 2) := by ring
  rw [ha_neg, ha_sq, hb_sq] at hhigh
  refine hhigh.trans ?_
  have hr₁_sq : r₁ ^ 2 ≤ γ_th / γ_bar := by
    have hsq := mul_self_le_mul_self hr₁.1 hr₁.2
    simpa [sq, Real.mul_self_sqrt (div_nonneg hγ_th hγ_bar.le)] using hsq
  have hexp_le :
      Real.exp (a_k ^ 2 * b_k ^ 2 / (4 * m)) ≤
        Real.exp (m * (μ k) ^ 2 * γ_th ^ 2 /
          ((Ω 1) ^ 2 * (Ω k) ^ 2 * (1 - (μ k) ^ 2) ^ 2 * γ_bar ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [ha_sq2, hb_sq2]
    have h1 :
        (2 * m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2))) *
          (2 * m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) / (4 * m) =
        (m * (μ k) ^ 2 * γ_th / ((Ω 1) ^ 2 * (Ω k) ^ 2 * (1 - (μ k) ^ 2) ^ 2 * γ_bar)) *
          r₁ ^ 2 := by
      have hm_ne : m ≠ 0 := hm.ne'
      field_simp
      ring
    have h2 :
        m * (μ k) ^ 2 * γ_th ^ 2 /
          ((Ω 1) ^ 2 * (Ω k) ^ 2 * (1 - (μ k) ^ 2) ^ 2 * γ_bar ^ 2) =
        (m * (μ k) ^ 2 * γ_th / ((Ω 1) ^ 2 * (Ω k) ^ 2 * (1 - (μ k) ^ 2) ^ 2 * γ_bar)) *
          (γ_th / γ_bar) := by
      rw [div_mul_div_comm]
      congr 1 <;> ring
    rw [h1, h2]
    refine mul_le_mul_of_nonneg_left hr₁_sq ?_
    exact div_nonneg (by positivity)
      (mul_pos (mul_pos (mul_pos (sq_pos_of_pos hΩ₁) (sq_pos_of_pos (hΩ k hk)))
        (sq_pos_of_pos (sub_pos.mpr (hμ k hk)))) hγ_bar).le
  calc
    Real.exp (a_k ^ 2 * b_k ^ 2 / (4 * m)) *
        (((m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) ^ m / Real.Gamma (m + 1)) *
          Real.exp (-(m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2)))))
      ≤ Real.exp (m * (μ k) ^ 2 * γ_th ^ 2 /
          ((Ω 1) ^ 2 * (Ω k) ^ 2 * (1 - (μ k) ^ 2) ^ 2 * γ_bar ^ 2)) *
        (((m * γ_th / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)) ^ m / Real.Gamma (m + 1)) *
          Real.exp (-(m * (μ k) ^ 2 * r₁ ^ 2 / ((Ω 1) ^ 2 * (1 - (μ k) ^ 2))))) := by
      refine mul_le_mul_of_nonneg_right hexp_le ?_
      refine mul_nonneg (div_nonneg (Real.rpow_nonneg ?_ m)
        (Real.Gamma_pos_of_pos (by positivity)).le) (Real.exp_pos _).le
      exact div_nonneg (by positivity)
        (mul_pos (mul_pos (sq_pos_of_pos (hΩ k hk)) (sub_pos.mpr (hμ k hk))) hγ_bar).le
    _ = _ := by ring

/-- **Appendix A Equation (11) Limit for the Exact Outage Probability Equation (4)**:
As $x = \gamma_{\mathrm{th}} / \overline{\gamma} \to 0^+$, the exact single-integral outage
probability `exactOutageProb` is asymptotically equivalent to $a_0 x^{m N}$:
$$\lim_{x \to 0^+} \frac{P_{\mathrm{out}}^{\mathrm{exact}}(x \overline{\gamma})}
  {a_0 x^{m N}} = 1.$$ -/
theorem tendsto_exactOutageProb_div_fasAsymptoticCDF
    {N : ℕ} {m : ℝ} {Ω μ : ℕ → ℝ} {γ_bar : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ₁ : 0 < Ω 1)
    (hΩ : ∀ k ∈ Finset.Icc 2 N, 0 < Ω k)
    (hμ : ∀ k ∈ Finset.Icc 2 N, (μ k) ^ 2 < 1) (hγ_bar : 0 < γ_bar) :
    Tendsto
      (fun x : ℝ ↦
        exactOutageProb N m Ω μ (x * γ_bar) γ_bar / fasAsymptoticCDF N m Ω μ x)
      (𝓝[>] 0) (𝓝 1) := by
  have hEq10 := tendsto_approxOutageClosedFormEq10_div_fasAsymptoticCDF hN hm hΩ₁ hΩ hμ hγ_bar
  have hlow_factor :
      Tendsto
        (fun x : ℝ ↦
          ∏ k ∈ Finset.Icc 2 N,
            Real.exp (-(m * (x * γ_bar) / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar))))
        (𝓝[>] 0) (𝓝 1) := by
    have hcont :
        Continuous fun x : ℝ ↦
          ∏ k ∈ Finset.Icc 2 N,
            Real.exp (-(m * (x * γ_bar) / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar))) := by
      fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hhigh_factor :
      Tendsto
        (fun x : ℝ ↦
          ∏ k ∈ Finset.Icc 2 N,
            Real.exp (m * (μ k) ^ 2 * (x * γ_bar) ^ 2 /
              ((Ω 1) ^ 2 * (Ω k) ^ 2 * (1 - (μ k) ^ 2) ^ 2 * γ_bar ^ 2)))
        (𝓝[>] 0) (𝓝 1) := by
    have hcont :
        Continuous fun x : ℝ ↦
          ∏ k ∈ Finset.Icc 2 N,
            Real.exp (m * (μ k) ^ 2 * (x * γ_bar) ^ 2 /
              ((Ω 1) ^ 2 * (Ω k) ^ 2 * (1 - (μ k) ^ 2) ^ 2 * γ_bar ^ 2)) := by
      fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hlow :
      Tendsto
        (fun x : ℝ ↦
          (∏ k ∈ Finset.Icc 2 N,
            Real.exp (-(m * (x * γ_bar) / ((Ω k) ^ 2 * (1 - (μ k) ^ 2) * γ_bar)))) *
            (approxOutageClosedFormEq10 N m Ω μ (x * γ_bar) γ_bar /
              fasAsymptoticCDF N m Ω μ x))
        (𝓝[>] 0) (𝓝 1) := by
    simpa using hlow_factor.mul hEq10
  have hhigh :
      Tendsto
        (fun x : ℝ ↦
          (∏ k ∈ Finset.Icc 2 N,
            Real.exp (m * (μ k) ^ 2 * (x * γ_bar) ^ 2 /
              ((Ω 1) ^ 2 * (Ω k) ^ 2 * (1 - (μ k) ^ 2) ^ 2 * γ_bar ^ 2))) *
            (approxOutageClosedFormEq10 N m Ω μ (x * γ_bar) γ_bar /
              fasAsymptoticCDF N m Ω μ x))
        (𝓝[>] 0) (𝓝 1) := by
    simpa using hhigh_factor.mul hEq10
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hγ_th : 0 < x * γ_bar := mul_pos hx hγ_bar
    have hfas_pos : 0 < fasAsymptoticCDF N m Ω μ x :=
      fasAsymptoticCDF_pos hm hΩ₁ hΩ hμ hx
    rw [← mul_div_assoc,
      ← approxOutageIntegralEq9_eq_approxOutageClosedFormEq10 hN hm hΩ₁ hμ hγ_th hγ_bar]
    exact div_le_div_of_nonneg_right
      (mul_approxOutageIntegralEq9_le_exactOutageProb hm hΩ₁ hΩ hμ hγ_th.le hγ_bar)
      hfas_pos.le
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hγ_th : 0 < x * γ_bar := mul_pos hx hγ_bar
    have hfas_pos : 0 < fasAsymptoticCDF N m Ω μ x :=
      fasAsymptoticCDF_pos hm hΩ₁ hΩ hμ hx
    rw [← mul_div_assoc,
      ← approxOutageIntegralEq9_eq_approxOutageClosedFormEq10 hN hm hΩ₁ hμ hγ_th hγ_bar]
    exact div_le_div_of_nonneg_right
      (exactOutageProb_le_mul_approxOutageIntegralEq9 hm hΩ₁ hΩ hμ hγ_th.le hγ_bar)
      hfas_pos.le

end Papers.arxiv_2309_08423
