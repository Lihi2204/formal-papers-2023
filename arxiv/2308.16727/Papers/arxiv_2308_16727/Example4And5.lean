module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muneya Matsui, Toshiro Watanabe, "On
   convolution closure properties of subexponentiality approaching from densities",
   arXiv:2308.16727, https://arxiv.org/abs/2308.16727. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.Subexponential.Defs
public import Papers.arxiv_2308_16727.Example2
public import Papers.arxiv_2308_16727.PositiveHalfClosure
public import Papers.arxiv_2308_16727.TwoSidedClosure
public import TauCeti.Probability.Distributions.Weibull.Basic

import PaperLib.Probability.ExtremeValue.Subexponential.DensityChar
import PaperLib.Probability.ExtremeValue.Subexponential.LongTailed
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2308_16727.PiecewiseLinearHelpers

/-!
# Examples 4 and 5 (Weibull Tail-Dominance & Exponential-Tilt Counterexamples)
  for `arXiv:2308.16727`

Formalizes Section 3, Examples 4 and 5 of Muneya Matsui and Toshiro Watanabe, *On convolution
closure properties of subexponentiality approaching from densities* (`arXiv:2308.16727`), giving
counterexamples to Lemmas 2 and 1 of Klüppelberg and Villaseñor (1991), together with a verified
erratum analysis for Example 5.

## Main declarations

* **Example 4** (`0 < ε < 1`, `0 < γ < 1`):
  `ex4Alpha`, `ex4Alpha_def`, `ex4_weibull_div_ex2F_tendsto_zero`,
  `isInsensitive_ex2F_ex4Alpha`, `ex4_middle_integral_tendsto_zero`, `example4`
  (showing $f = \mathrm{ex2F}\,\varepsilon \in \mathcal{L} \cap \mathcal{S}^c$, Weibull
  $g \in \mathcal{S}$ with $g(x) = o(f(x))$, $(f \ast g)(x) \sim f(x) \sim f(x) + g(x)$, and
  $f \ast g \in \mathcal{L} \cap \mathcal{S}^c$).
* **Example 5** (`0 < ε < 1`, `0 < k < 1`, `0 < γ`):
  `example5` (for the Esscher tilts $F(dx) = e^{-\gamma x} f(x)\,dx / \widehat{f}(-\gamma)$ and
  $G(dx) = e^{-\gamma x} g(x)\,dx / \widehat{g}(-\gamma)$: $F, G \in \mathcal{L}_\gamma$,
  $G \in \mathcal{S}_\gamma$, $F \notin \mathcal{S}_\gamma$, $F \ast G \notin \mathcal{S}_\gamma$,
  $\overline{G}(x) = o(\overline{F}(x))$, $\int e^{\gamma x}\,F(dx) < \infty$, and the repaired
  asymptotic $\overline{F \ast G}(x) \sim \widehat{G}(\gamma)\,\overline{F}(x)$).
* **Example 5 erratum** (`main.tex`, lines 1439–1441):
  `not_integrable_exp_mul_ex2F`, `exists_gamma_measureExpMoment_ne`,
  `not_tendsto_ex5_with_F_moment`, `example5_erratum`.

## Source correspondence & errata

Corresponds to Section 3, Examples 4 and 5 (`main.tex`, lines 1348–1443) of `arXiv:2308.16727`.
In Example 5 (`main.tex`, lines 1439–1441), the displayed asymptotic writes
$\overline{F \ast G}(x) \sim \widehat{f}(\gamma) \overline{F}(x)$. In fact
$\widehat{f}(\gamma) = +\infty$ for all $\gamma > 0$ (`not_integrable_exp_mul_ex2F`), and even
if $\widehat{f}(\gamma)$ is replaced by
$\widehat{F}(\gamma) = \int_0^\infty e^{\gamma x}\,F(dx) = 1 / \widehat{f}(-\gamma)$, the
true asymptotic constant is
$\widehat{G}(\gamma) = \int_0^\infty e^{\gamma x}\,G(dx) = 1 / \widehat{g}(-\gamma)$, which
differs from $\widehat{F}(\gamma)$ for sufficiently large $\gamma > 0$
(`exists_gamma_measureExpMoment_ne`, `not_tendsto_ex5_with_F_moment`).
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Filter Set
open scoped Topology Convolution ENNReal MeasureTheory

namespace Papers.arxiv_2308_16727

/-! ### 1. Example 4: Weibull Tail Domination, $\alpha$-Insensitivity, and Middle Integral -/

section Example4

/-- Insensitivity scale `α(x) = (2 * log x)^(1 / γ)` used in Example 4. -/
noncomputable def ex4Alpha (γ x : ℝ) : ℝ :=
  (2 * Real.log x) ^ γ⁻¹

theorem ex4Alpha_def (γ x : ℝ) : ex4Alpha γ x = (2 * Real.log x) ^ γ⁻¹ := by rfl

/-- In Example 4 (`0 ≤ ε`, `0 < γ`), the standard Weibull density `weibullPDFReal γ 1` is
negligible compared to `ex2F ε`: `weibullPDFReal γ 1 x / ex2F ε x → 0` as `x → ∞`. -/
theorem ex4_weibull_div_ex2F_tendsto_zero {ε γ : ℝ} (hε0 : 0 ≤ ε) (hγ0 : 0 < γ) :
    Tendsto (fun x ↦ TauCeti.Probability.weibullPDFReal γ 1 x / ex2F ε x) atTop (𝓝 0) := by
  obtain ⟨c, hc, hlb⟩ := ex2F_ge_lowerEnvelope hε0
  let C : ℝ := (γ / c) * (γ⁻¹) ^ (3 + ε)
  have hlim :
      Tendsto (fun x : ℝ ↦ C * ((x ^ γ) ^ (4 + ε) * Real.exp (-1 * x ^ γ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4 + ε) 1 zero_lt_one).comp
        (tendsto_rpow_atTop hγ0)).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun x ↦
    div_nonneg (TauCeti.Probability.weibullPDFReal_nonneg γ 1 x)
      ((isPosProbDensity_ex2F hε0).isProbDensity.nonneg x)) ?_ hlim
  filter_upwards [eventually_ge_atTop (Real.exp 4)] with x hx
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 4)).trans_le hx
  have hx_pos : 0 < x := zero_lt_one.trans hx1
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  set u : ℝ := x ^ γ
  have hu1 : 1 < u := Real.one_lt_rpow hx1 hγ0
  have hu_pos : 0 < u := zero_lt_one.trans hu1
  have hlog_u : 0 < Real.log u := Real.log_pos hu1
  have hlog_eq : Real.log x = γ⁻¹ * Real.log u := by
    rw [show u = x ^ γ from rfl, Real.log_rpow hx_pos γ, inv_mul_cancel_left₀ hγ0.ne']
  have hlog_le : Real.log x ≤ γ⁻¹ * u := by
    rw [hlog_eq]
    exact mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos hu_pos).trans (sub_le_self u zero_le_one))
      (inv_nonneg.mpr hγ0.le)
  have hpow_log : (Real.log x) ^ (3 + ε) ≤ (γ⁻¹) ^ (3 + ε) * u ^ (3 + ε) := by
    rw [← Real.mul_rpow (inv_nonneg.mpr hγ0.le) hu_pos.le]
    exact Real.rpow_le_rpow hlog_pos.le hlog_le (by linarith)
  have hden_pos : 0 < c * (x⁻¹ * (Real.log x) ^ (-(3 + ε))) := by positivity
  have hdiv_le : TauCeti.Probability.weibullPDFReal γ 1 x / ex2F ε x ≤
      (γ * x ^ (γ - 1) * Real.exp (-x ^ γ)) / (c * (x⁻¹ * (Real.log x) ^ (-(3 + ε)))) := by
    rw [TauCeti.Probability.weibullPDFReal_of_pos hγ0 zero_lt_one hx_pos, div_one, div_one]
    exact div_le_div_of_nonneg_left (by positivity) hden_pos (hlb x hx)
  have hpow_x : x ^ (γ - 1) / x⁻¹ = u := by
    rw [div_eq_mul_inv, inv_inv, show x ^ (γ - 1) * x = x ^ (γ - 1) * x ^ (1 : ℝ) by
        rw [Real.rpow_one],
      ← Real.rpow_add hx_pos]
    congr 1; ring
  have hpow_inv_log : ((Real.log x) ^ (-(3 + ε)))⁻¹ = (Real.log x) ^ (3 + ε) := by
    rw [Real.rpow_neg hlog_pos.le, inv_inv]
  have hpow_u : u * u ^ (3 + ε) = u ^ (4 + ε) := by
    rw [show u * u ^ (3 + ε) = u ^ (1 : ℝ) * u ^ (3 + ε) by rw [Real.rpow_one],
      ← Real.rpow_add hu_pos]
    congr 1; ring
  have hrew : (γ * x ^ (γ - 1) * Real.exp (-x ^ γ)) / (c * (x⁻¹ * (Real.log x) ^ (-(3 + ε)))) =
      (γ / c) * (Real.log x) ^ (3 + ε) * (u * Real.exp (-1 * u)) := by
    have h1 :
        (γ * x ^ (γ - 1) * Real.exp (-x ^ γ)) / (c * (x⁻¹ * (Real.log x) ^ (-(3 + ε)))) =
          (γ / c) * ((Real.log x) ^ (-(3 + ε)))⁻¹ *
            ((x ^ (γ - 1) / x⁻¹) * Real.exp (-x ^ γ)) := by
      have hx_ne : x⁻¹ ≠ 0 := inv_ne_zero hx_pos.ne'
      have hlog_ne : (Real.log x) ^ (-(3 + ε)) ≠ 0 := (Real.rpow_pos_of_pos hlog_pos _).ne'
      field_simp [hc.ne', hx_ne, hlog_ne]
    rw [h1, hpow_inv_log, hpow_x, show -x ^ γ = -1 * u by dsimp only [u]; ring]
  calc TauCeti.Probability.weibullPDFReal γ 1 x / ex2F ε x
      ≤ (γ / c) * (Real.log x) ^ (3 + ε) * (u * Real.exp (-1 * u)) := hdiv_le.trans_eq hrew
    _ ≤ (γ / c) * ((γ⁻¹) ^ (3 + ε) * u ^ (3 + ε)) * (u * Real.exp (-1 * u)) := by gcongr
    _ = C * ((u ^ (4 + ε)) * Real.exp (-1 * u)) := by
        dsimp only [C]; rw [← hpow_u]; ring

private lemma ex4Alpha_tendsto_atTop {γ : ℝ} (hγ0 : 0 < γ) :
    Tendsto (ex4Alpha γ) atTop atTop := by
  have heq : ex4Alpha γ = fun x ↦ (2 * Real.log x) ^ γ⁻¹ := funext (ex4Alpha_def γ)
  rw [heq]
  exact (tendsto_rpow_atTop (inv_pos.mpr hγ0)).comp
    (Real.tendsto_log_atTop.const_mul_atTop two_pos)

private lemma ex4Alpha_lt_half {γ : ℝ} (hγ0 : 0 < γ) :
    ∀ᶠ x in atTop, ex4Alpha γ x < x / 2 := by
  have ho := (isLittleO_log_rpow_atTop hγ0).bound
    (by positivity : (0 : ℝ) < (1 / 4) * (1 / 2) ^ γ)
  filter_upwards [ho, eventually_gt_atTop (1 : ℝ)] with x hbx hx1
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlog_nn : 0 ≤ Real.log x := (Real.log_pos hx1).le
  rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hbx
  have hpow_half : 2 * Real.log x < (x / 2) ^ γ := by
    have h1 : 2 * Real.log x ≤ (1 / 2) * (x / 2) ^ γ := by
      calc 2 * Real.log x ≤ 2 * ((1 / 4) * (1 / 2) ^ γ * x ^ γ) := by linarith
        _ = (1 / 2) * ((1 / 2) ^ γ * x ^ γ) := by ring
        _ = (1 / 2) * (x / 2) ^ γ := by
            rw [← Real.mul_rpow (by norm_num) hx0.le, show (1 / 2 : ℝ) * x = x / 2 by ring]
    exact h1.trans_lt (by linarith [Real.rpow_pos_of_pos (half_pos hx0) γ])
  rw [ex4Alpha_def]
  calc (2 * Real.log x) ^ γ⁻¹
      < ((x / 2) ^ γ) ^ γ⁻¹ :=
        Real.rpow_lt_rpow (mul_nonneg zero_le_two hlog_nn) hpow_half (inv_pos.mpr hγ0)
    _ = x / 2 := by
        rw [← Real.rpow_mul (half_pos hx0).le, mul_inv_cancel₀ hγ0.ne', Real.rpow_one]

private lemma ex4_B_eventually_le_half_exp {γ : ℝ} (hγ0 : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, (2 * ((n + 1 : ℕ) : ℝ)) ^ γ⁻¹ ≤ (1 / 2 : ℝ) * Real.exp (n : ℝ) := by
  have hlim : Tendsto
      (fun n : ℕ ↦ (4 : ℝ) ^ γ⁻¹ * ((n : ℝ) ^ γ⁻¹ * Real.exp (-1 * (n : ℝ)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero γ⁻¹ 1 zero_lt_one).comp
        tendsto_natCast_atTop_atTop).const_mul ((4 : ℝ) ^ γ⁻¹)
  filter_upwards [hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_ge_atTop 1] with n hn h1
  have hcast : 2 * ((n + 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr h1
    push_cast; linarith
  have hrpow : (2 * ((n + 1 : ℕ) : ℝ)) ^ γ⁻¹ ≤ (4 : ℝ) ^ γ⁻¹ * (n : ℝ) ^ γ⁻¹ := by
    rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]
    exact Real.rpow_le_rpow (by positivity) hcast (inv_nonneg.mpr hγ0.le)
  have hmul := mul_le_mul_of_nonneg_right hn (Real.exp_pos (n : ℝ)).le
  have hexp_cancel : Real.exp (-1 * (n : ℝ)) * Real.exp (n : ℝ) = 1 := by
    rw [← Real.exp_add, neg_one_mul, neg_add_cancel, Real.exp_zero]
  rw [mul_assoc ((4 : ℝ) ^ γ⁻¹), mul_assoc ((n : ℝ) ^ γ⁻¹), hexp_cancel, mul_one] at hmul
  exact hrpow.trans hmul

private lemma tendsto_ex4_slope_ratio {ε γ : ℝ} (hε1 : ε < 1) (hγ0 : 0 < γ) :
    Tendsto (fun n : ℕ ↦
      (2 * Real.exp (-((n - 1 : ℕ) : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ))) *
        (2 * ((n + 1 : ℕ) : ℝ)) ^ γ⁻¹ / ex2W ε (n + 1)) atTop (𝓝 0) := by
  let K : ℝ := 2 * Real.exp 2 * 81 * (6 : ℝ) ^ γ⁻¹
  have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt ((n - 1 : ℕ) : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1))).congr
      fun _ ↦ by simp [Real.sqrt_eq_rpow]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
    div_nonneg (mul_nonneg (by positivity) (by positivity)) (ex2W_nonneg ε _)) ?_
    (by simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (8 + 2 * γ⁻¹) 1 zero_lt_one).comp
        hsqrt_top).const_mul K)
  filter_upwards [eventually_ge_atTop 2] with n hn
  set m : ℕ := n - 1
  set t : ℝ := Real.sqrt (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hm_pos
  have hn1_eq : ((n + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by
    rw [show n + 1 = m + 2 by omega]; push_cast; ring
  have hratio_m : (((n + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 4 ≤ 81 := by
    have hle3 : ((n + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 3 := by
      rw [div_le_iff₀ hm_pos, hn1_eq]; linarith [Nat.one_le_cast (α := ℝ).mpr (by omega : 1 ≤ m)]
    exact (pow_le_pow_left₀ (by positivity) hle3 4).trans_eq (by norm_num)
  have ht8 : (m : ℝ) ^ 4 = t ^ (8 : ℝ) := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show t ^ 8 = (t ^ 2) ^ 4 by ring, Real.sq_sqrt hm_pos.le]
  have hB_le : (2 * ((n + 1 : ℕ) : ℝ)) ^ γ⁻¹ ≤ (6 : ℝ) ^ γ⁻¹ * t ^ (2 * γ⁻¹) := by
    have h6 : 2 * ((n + 1 : ℕ) : ℝ) ≤ 6 * (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (by omega)
      rw [hn1_eq]; linarith
    have hm_t2 : (m : ℝ) = t ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt hm_pos.le]
    calc (2 * ((n + 1 : ℕ) : ℝ)) ^ γ⁻¹
        ≤ (6 * (m : ℝ)) ^ γ⁻¹ := Real.rpow_le_rpow (by positivity) h6 (inv_nonneg.mpr hγ0.le)
      _ = (6 : ℝ) ^ γ⁻¹ * (t ^ (2 : ℝ)) ^ γ⁻¹ := by
          rw [Real.mul_rpow (by norm_num) hm_pos.le, hm_t2]
      _ = (6 : ℝ) ^ γ⁻¹ * t ^ (2 * γ⁻¹) := by
          rw [← Real.rpow_mul ht_pos.le]
  have hL_le : (2 * Real.exp (-(m : ℝ) - t)) / ex2W ε (n + 1) ≤
      2 * Real.exp 2 * 81 * (t ^ (8 : ℝ) * Real.exp (-t)) := by
    calc (2 * Real.exp (-(m : ℝ) - t)) / ex2W ε (n + 1)
        = 2 * Real.exp 2 * Real.exp (-t) * ((n + 1 : ℕ) : ℝ) ^ (3 + ε) := by
          rw [ex2W_def, Real.rpow_neg (by positivity)]
          have hexp_eq : Real.exp (-(m : ℝ) - t) / Real.exp (-((n + 1 : ℕ) : ℝ)) =
              Real.exp 2 * Real.exp (-t) := by
            rw [hn1_eq, ← Real.exp_sub, ← Real.exp_add]; congr 1; ring
          rw [div_eq_mul_inv, mul_inv, inv_inv, ← mul_assoc, ← div_eq_mul_inv (2 * _),
            mul_div_assoc, hexp_eq]; ring
      _ ≤ 2 * Real.exp 2 * Real.exp (-t) * ((n + 1 : ℕ) : ℝ) ^ 4 := by
          gcongr; rw [← Real.rpow_natCast _ 4]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n + 1))
            (by push_cast; linarith)
      _ = 2 * Real.exp 2 * ((((n + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 4) *
            ((m : ℝ) ^ 4 * Real.exp (-t)) := by
          rw [div_pow]; field_simp [hm_pos.ne']
      _ ≤ 2 * Real.exp 2 * 81 * ((m : ℝ) ^ 4 * Real.exp (-t)) := by gcongr
      _ = 2 * Real.exp 2 * 81 * (t ^ (8 : ℝ) * Real.exp (-t)) := by rw [ht8]
  have ht_pow : t ^ (8 : ℝ) * t ^ (2 * γ⁻¹) = t ^ (8 + 2 * γ⁻¹) := by
    rw [← Real.rpow_add ht_pos]
  calc (2 * Real.exp (-(m : ℝ) - t)) * (2 * ((n + 1 : ℕ) : ℝ)) ^ γ⁻¹ / ex2W ε (n + 1)
      = ((2 * Real.exp (-(m : ℝ) - t)) / ex2W ε (n + 1)) * (2 * ((n + 1 : ℕ) : ℝ)) ^ γ⁻¹ := by
        ring
    _ ≤ (2 * Real.exp 2 * 81 * (t ^ (8 : ℝ) * Real.exp (-t))) *
          ((6 : ℝ) ^ γ⁻¹ * t ^ (2 * γ⁻¹)) :=
        mul_le_mul hL_le hB_le (by positivity) (by positivity)
    _ = K * ((t ^ (8 : ℝ) * t ^ (2 * γ⁻¹)) * Real.exp (-1 * t)) := by
        dsimp only [K]; rw [neg_one_mul]; ring
    _ = K * (t ^ (8 + 2 * γ⁻¹) * Real.exp (-1 * t)) := by rw [ht_pow]

/-- `ex2F ε` is `ex4Alpha γ`-insensitive for `0 ≤ ε < 1` and `0 < γ`. -/
theorem isInsensitive_ex2F_ex4Alpha {ε γ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hγ0 : 0 < γ) :
    IsInsensitive (ex2F ε) (ex4Alpha γ) := by
  rw [show ex2F ε = normalizeDensity (ex2RawF ε) from funext (ex2F_def ε),
    isInsensitive_normalizeDensity_iff (integral_ex2RawF_pos hε0)]
  let B : ℕ → ℝ := fun n ↦ (2 * ((n + 1 : ℕ) : ℝ)) ^ γ⁻¹
  let L : ℕ → ℝ := fun n ↦ 2 * Real.exp (-((n - 1 : ℕ) : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ))
  let m : ℕ → ℝ := fun n ↦ ex2W ε (n + 1)
  have hexp1_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hexp_neg1_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ zero_lt_two hexp1_gt2
  refine isInsensitive_of_block_lipschitz (α := ex4Alpha γ) (B := B) (L := L) (m := m)
    strictMono_ex2A tendsto_ex2A_atTop (ex4Alpha_tendsto_atTop hγ0) (ex4Alpha_lt_half hγ0)
    ?_ ?_ ?_ (Eventually.of_forall fun n ↦ ex2W_pos ε (Nat.succ_le_succ (Nat.zero_le n)))
    (eventually_atTop.mpr ⟨4, fun _ hn _ hx ↦ ex2RawF_ge_on_block hε0 hn hx⟩)
    (eventually_atTop.mpr ⟨5, fun _ hn ↦ ex2RawF_lipschitz_on_window hε0 hn⟩)
    (tendsto_ex4_slope_ratio hε1 hγ0)
  · filter_upwards [eventually_ge_atTop 1] with n hn x hx
    have han_ge1 : (1 : ℝ) ≤ ex2A n := by
      rw [ex2A_def]; exact Real.one_le_exp (Nat.cast_nonneg n)
    have hx_pos : 0 < x := zero_lt_one.trans (han_ge1.trans_lt hx.1)
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (han_ge1.trans hx.1.le)
    have hlog_le : Real.log x ≤ ((n + 1 : ℕ) : ℝ) :=
      (Real.log_le_iff_le_exp hx_pos).mpr (by simpa only [ex2A_def] using hx.2)
    rw [ex4Alpha_def]
    exact Real.rpow_le_rpow (mul_nonneg zero_le_two hlog_nn) (by linarith) (inv_nonneg.mpr hγ0.le)
  · filter_upwards [ex4_B_eventually_le_half_exp hγ0, eventually_ge_atTop 1] with n hB h1
    have hgap : ex2A n - ex2A (n - 1) = (1 - Real.exp (-1)) * Real.exp (n : ℝ) := by
      rw [ex2A_def, ex2A_def, Nat.cast_sub h1, Nat.cast_one,
        show (n : ℝ) - 1 = -1 + (n : ℝ) by ring, Real.exp_add]; ring
    rw [hgap]
    exact hB.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · filter_upwards [ex4_B_eventually_le_half_exp hγ0, eventually_ge_atTop 1] with n hB _
    have hgap : ex2A (n + 2) - ex2A (n + 1) = (Real.exp 1 - 1) * Real.exp ((n + 1 : ℕ) : ℝ) := by
      rw [ex2A_def, ex2A_def, show ((n + 2 : ℕ) : ℝ) = 1 + ((n + 1 : ℕ) : ℝ) by
        push_cast; ring, Real.exp_add]; ring
    have hexp_le : Real.exp (n : ℝ) ≤ (Real.exp 1 - 1) * Real.exp ((n + 1 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.exp 1 - 1 := by linarith
      have h2 : Real.exp (n : ℝ) ≤ Real.exp ((n + 1 : ℕ) : ℝ) :=
        Real.exp_le_exp.mpr (by push_cast; linarith)
      nlinarith [Real.exp_pos (n : ℝ)]
    rw [hgap]
    exact hB.trans (by linarith [Real.exp_pos (n : ℝ)])

/-- Middle convolution integral negligibility for Example 4 (`0 ≤ ε < 1`, `0 < γ < 1`):
`(∫ y in Icc (ex4Alpha γ x) (x - ex4Alpha γ x), ex2F ε (x - y) * weibullPDFReal γ 1 y) /`
`ex2F ε x → 0` as `x → ∞`. -/
theorem ex4_middle_integral_tendsto_zero {ε γ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (fun x ↦
      (∫ y in Icc (ex4Alpha γ x) (x - ex4Alpha γ x),
        ex2F ε (x - y) * TauCeti.Probability.weibullPDFReal γ 1 y) / ex2F ε x)
      atTop (𝓝 0) := by
  obtain ⟨c, hc, hlb⟩ := ex2F_ge_lowerEnvelope hε0
  let K : ℝ := (γ / c) * (2 : ℝ) ^ (1 - γ⁻¹)
  have hlim : Tendsto (fun x : ℝ ↦ K * x ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).const_mul K
  refine squeeze_zero' (Eventually.of_forall fun x ↦
    div_nonneg (setIntegral_nonneg measurableSet_Icc fun y _ ↦
      mul_nonneg ((isPosProbDensity_ex2F hε0).isProbDensity.nonneg _)
        (TauCeti.Probability.weibullPDFReal_nonneg γ 1 y))
      ((isPosProbDensity_ex2F hε0).isProbDensity.nonneg x)) ?_ hlim
  filter_upwards [eventually_ge_atTop (Real.exp 4),
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).bound zero_lt_one]
    with x hx hlog_ub
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 4)).trans_le hx
  have hx_pos : 0 < x := zero_lt_one.trans hx1
  have hlog_ge4 : 4 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hlog_pos : 0 < Real.log x := by linarith
  have hα_pos : 0 < ex4Alpha γ x := by
    rw [ex4Alpha_def]; exact Real.rpow_pos_of_pos (by linarith) _
  have hf_int : Integrable (fun y ↦
      TauCeti.Probability.weibullPDFReal γ 1 (ex4Alpha γ x) * ex2F ε (x - y)) volume :=
    ((isPosProbDensity_ex2F hε0).isProbDensity.integrable.comp_sub_left x).const_mul _
  have hpt : ∀ y ∈ Icc (ex4Alpha γ x) (x - ex4Alpha γ x),
      ex2F ε (x - y) * TauCeti.Probability.weibullPDFReal γ 1 y ≤
        TauCeti.Probability.weibullPDFReal γ 1 (ex4Alpha γ x) * ex2F ε (x - y) := fun y hy ↦ by
    have hgy := antitoneOn_weibullPDFReal hγ0 hγ1 one_pos hα_pos (hα_pos.trans_le hy.1) hy.1
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hgy ((isPosProbDensity_ex2F hε0).isProbDensity.nonneg (x - y))
  have hint_prod :
      IntegrableOn (fun y ↦ ex2F ε (x - y) * TauCeti.Probability.weibullPDFReal γ 1 y)
        (Icc (ex4Alpha γ x) (x - ex4Alpha γ x)) volume := by
    refine hf_int.integrableOn.mono'
      ((((isPosProbDensity_ex2F hε0).isProbDensity.measurable.comp
        (measurable_const.sub measurable_id)).mul
        (TauCeti.Probability.measurable_weibullPDFReal γ 1)).aestronglyMeasurable).restrict
      (ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg ((isPosProbDensity_ex2F hε0).isProbDensity.nonneg _)
      (TauCeti.Probability.weibullPDFReal_nonneg γ 1 y))]
    exact hpt y hy
  have hint_le :
      ∫ y in Icc (ex4Alpha γ x) (x - ex4Alpha γ x),
        ex2F ε (x - y) * TauCeti.Probability.weibullPDFReal γ 1 y ≤
        TauCeti.Probability.weibullPDFReal γ 1 (ex4Alpha γ x) := by
    calc ∫ y in Icc (ex4Alpha γ x) (x - ex4Alpha γ x),
          ex2F ε (x - y) * TauCeti.Probability.weibullPDFReal γ 1 y
        ≤ ∫ y in Icc (ex4Alpha γ x) (x - ex4Alpha γ x),
            TauCeti.Probability.weibullPDFReal γ 1 (ex4Alpha γ x) * ex2F ε (x - y) :=
          setIntegral_mono_on hint_prod hf_int.integrableOn measurableSet_Icc hpt
      _ ≤ ∫ y, TauCeti.Probability.weibullPDFReal γ 1 (ex4Alpha γ x) * ex2F ε (x - y) :=
          setIntegral_le_integral hf_int (Eventually.of_forall fun _ ↦
            mul_nonneg (TauCeti.Probability.weibullPDFReal_nonneg γ 1 _)
              ((isPosProbDensity_ex2F hε0).isProbDensity.nonneg _))
      _ = TauCeti.Probability.weibullPDFReal γ 1 (ex4Alpha γ x) := by
          rw [integral_const_mul, integral_sub_left_eq_self (ex2F ε) volume x,
            (isPosProbDensity_ex2F hε0).isProbDensity.integral_eq_one, mul_one]
  have hg_α : TauCeti.Probability.weibullPDFReal γ 1 (ex4Alpha γ x) =
      γ * (2 : ℝ) ^ (1 - γ⁻¹) * (Real.log x) ^ (1 - γ⁻¹) * (x * x)⁻¹ := by
    rw [TauCeti.Probability.weibullPDFReal_of_pos hγ0 zero_lt_one hα_pos, div_one, div_one,
      ex4Alpha_def, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      inv_mul_cancel₀ hγ0.ne', Real.rpow_one,
      show γ⁻¹ * (γ - 1) = 1 - γ⁻¹ by field_simp [hγ0.ne'],
      Real.mul_rpow zero_le_two hlog_pos.le]
    have hexp_sq : Real.exp (-(2 * Real.log x)) = (x * x)⁻¹ := by
      rw [Real.exp_neg, show 2 * Real.log x = Real.log x + Real.log x by ring, Real.exp_add,
        Real.exp_log hx_pos]
    rw [hexp_sq]; ring
  have hden_pos : 0 < c * (x⁻¹ * (Real.log x) ^ (-(3 + ε))) := by positivity
  have hlog_pow : (Real.log x) ^ (4 + ε - γ⁻¹) ≤ (Real.log x) ^ (5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [inv_pos.mpr hγ0])
  have hlog_rpow_ub : (Real.log x) ^ (5 : ℝ) ≤ x ^ (5 / 6 : ℝ) := by
    rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _),
      one_mul] at hlog_ub
    calc (Real.log x) ^ (5 : ℝ)
        ≤ (x ^ (1 / 6 : ℝ)) ^ (5 : ℝ) := Real.rpow_le_rpow hlog_pos.le hlog_ub (by norm_num)
      _ = x ^ (5 / 6 : ℝ) := by rw [← Real.rpow_mul hx_pos.le]; norm_num
  have hlog_ratio : (Real.log x) ^ (1 - γ⁻¹) / (Real.log x) ^ (-(3 + ε)) =
      (Real.log x) ^ (4 + ε - γ⁻¹) := by
    rw [← Real.rpow_sub hlog_pos]; congr 1; ring
  have hx_ratio : (x * x)⁻¹ / x⁻¹ = x⁻¹ := by field_simp [hx_pos.ne']
  have hx_pow_neg : x⁻¹ * x ^ (5 / 6 : ℝ) = x ^ (-(1 / 6 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hx_pos]; congr 1; norm_num
  calc (∫ y in Icc (ex4Alpha γ x) (x - ex4Alpha γ x),
        ex2F ε (x - y) * TauCeti.Probability.weibullPDFReal γ 1 y) / ex2F ε x
      ≤ TauCeti.Probability.weibullPDFReal γ 1 (ex4Alpha γ x) /
          (c * (x⁻¹ * (Real.log x) ^ (-(3 + ε)))) :=
        div_le_div₀ (TauCeti.Probability.weibullPDFReal_nonneg γ 1 _) hint_le hden_pos (hlb x hx)
    _ = K * ((x * x)⁻¹ / x⁻¹) * ((Real.log x) ^ (1 - γ⁻¹) / (Real.log x) ^ (-(3 + ε))) := by
        rw [hg_α]; dsimp only [K]; ring
    _ = K * x⁻¹ * (Real.log x) ^ (4 + ε - γ⁻¹) := by rw [hx_ratio, hlog_ratio]
    _ ≤ K * x⁻¹ * (Real.log x) ^ (5 : ℝ) := by gcongr
    _ ≤ K * x⁻¹ * x ^ (5 / 6 : ℝ) := by gcongr
    _ = K * x ^ (-(1 / 6 : ℝ)) := by rw [mul_assoc, hx_pow_neg]

/-- **Example 4 (`arXiv:2308.16727`, Section 3)**: for `0 < ε < 1` and `0 < γ < 1`, taking
`f = ex2F ε ∈ ℒ ∩ 𝒮^c` and the Weibull density `g = weibullPDFReal γ 1 ∈ 𝒮`, one has
`g(x) = o(f(x))`, `(f ⋆ g)(x) ~ f(x) ~ f(x) + g(x)`, and `f ⋆ g ∈ ℒ ∩ 𝒮^c`, giving a
counterexample to Lemma 2 of Klüppelberg and Villaseñor (1991). -/
theorem example4 {ε γ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    IsPosProbDensity (ex2F ε) ∧
      IsPosProbDensity (TauCeti.Probability.weibullPDFReal γ 1) ∧
      IsLongTailedFn (ex2F ε) ∧ ¬ IsSubexpDensity (ex2F ε) ∧
      IsSubexpDensity (TauCeti.Probability.weibullPDFReal γ 1) ∧
      Tendsto (fun x ↦ TauCeti.Probability.weibullPDFReal γ 1 x / ex2F ε x) atTop (𝓝 0) ∧
      IsPosProbDensity (ex2F ε ⋆ TauCeti.Probability.weibullPDFReal γ 1) ∧
      IsLongTailedFn (ex2F ε ⋆ TauCeti.Probability.weibullPDFReal γ 1) ∧
      ¬ IsSubexpDensity (ex2F ε ⋆ TauCeti.Probability.weibullPDFReal γ 1) ∧
      Tendsto (fun x ↦ (ex2F ε ⋆ TauCeti.Probability.weibullPDFReal γ 1) x / ex2F ε x)
        atTop (𝓝 1) ∧
      Tendsto (fun x ↦ (ex2F ε ⋆ TauCeti.Probability.weibullPDFReal γ 1) x /
        (ex2F ε x + TauCeti.Probability.weibullPDFReal γ 1 x)) atTop (𝓝 1) := by
  have hf := isPosProbDensity_ex2F hε0.le
  have hg := isPosProbDensity_weibullPDFReal hγ0 one_pos
  have hfl := isLongTailedFn_ex2F hε0.le hε1
  have hnf := not_isSubexpDensity_ex2F hε0
  have hgs := isSubexpDensity_weibullPDFReal hγ0 hγ1 one_pos
  have hdom := ex4_weibull_div_ex2F_tendsto_zero hε0.le hγ0
  have hins := isInsensitive_ex2F_ex4Alpha hε0.le hε1 hγ0
  have hmid := ex4_middle_integral_tendsto_zero hε0.le hε1 hγ0 hγ1
  obtain ⟨hiff, hasymp_f⟩ := lem_conv_rplus_ii hf hg hfl hdom hins hmid
  obtain ⟨hconv_lt, hconv_ns⟩ := hiff.mp ⟨hfl, hnf⟩
  have hasymp_add : Tendsto
      (fun x ↦ (ex2F ε ⋆ TauCeti.Probability.weibullPDFReal γ 1) x /
        (ex2F ε x + TauCeti.Probability.weibullPDFReal γ 1 x)) atTop (𝓝 1) := by
    have hden : Tendsto (fun x ↦ 1 + TauCeti.Probability.weibullPDFReal γ 1 x / ex2F ε x)
        atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hdom
    have hratio := hasymp_f.div hden one_ne_zero
    rw [div_one] at hratio
    refine hratio.congr' ?_
    filter_upwards [hfl.eventually_pos,
      hden.eventually (Ioi_mem_nhds zero_lt_one)] with x hfx hdx
    have hsum_pos : 0 < ex2F ε x + TauCeti.Probability.weibullPDFReal γ 1 x :=
      add_pos_of_pos_of_nonneg hfx (TauCeti.Probability.weibullPDFReal_nonneg γ 1 x)
    dsimp only [Pi.div_apply]
    field_simp [hfx.ne', hdx.ne', hsum_pos.ne']
  exact ⟨hf, hg, hfl, hnf, hgs, hdom, isPosProbDensity_convolution hf hg, hconv_lt, hconv_ns,
    hasymp_f, hasymp_add⟩

end Example4

/-! ### 2. Example 5: Exponential-Tilt Counterexample and Erratum Analysis -/

section Example5

private lemma expMoment_conv_neg {f g : ℝ → ℝ} {γ : ℝ}
    (hint_f : Integrable (fun x ↦ Real.exp (-γ * x) * f x) volume)
    (hint_g : Integrable (fun x ↦ Real.exp (-γ * x) * g x) volume) :
    expMoment (f ⋆ g) (-γ) = expMoment f (-γ) * expMoment g (-γ) := by
  have hpt : (fun z ↦ Real.exp (-γ * z) * (f ⋆ g) z) =
      ((fun u ↦ Real.exp (-γ * u) * f u) ⋆ (fun v ↦ Real.exp (-γ * v) * g v)) := funext fun z ↦ by
    rw [convolution_eq_integral_sub, convolution_eq_integral_sub, ← integral_const_mul]
    congr 1 with y
    rw [show Real.exp (-γ * z) = Real.exp (-γ * (z - y)) * Real.exp (-γ * y) by
      rw [← Real.exp_add]; congr 1; ring]
    ring
  rw [expMoment_def, hpt, integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hint_f hint_g,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul, ← expMoment_def, ← expMoment_def]

private lemma integrable_exp_neg_mul_ex2F {ε γ : ℝ} (hε : 0 ≤ ε) (hγ : 0 ≤ γ) :
    Integrable (fun x ↦ Real.exp (-γ * x) * ex2F ε x) volume :=
  integrable_exp_neg_mul_of_isPosProbDensity (isPosProbDensity_ex2F hε) hγ

private lemma integrable_exp_neg_mul_weibull {k γ : ℝ} (hk0 : 0 < k) (hγ : 0 ≤ γ) :
    Integrable (fun x ↦ Real.exp (-γ * x) * TauCeti.Probability.weibullPDFReal k 1 x) volume :=
  integrable_exp_neg_mul_of_isPosProbDensity (isPosProbDensity_weibullPDFReal hk0 one_pos) hγ

private lemma measureExpMoment_expTilt_ex2F_eq {ε γ : ℝ} (hε : 0 ≤ ε) (hγ : 0 < γ) :
    measureExpMoment (densityMeasure (expTilt γ (ex2F ε))) γ = (expMoment (ex2F ε) (-γ))⁻¹ := by
  have hf := (isPosProbDensity_ex2F hε).isProbDensity
  rw [measureExpMoment_densityMeasure
      (isProbDensity_expTilt hf (integrable_exp_neg_mul_ex2F hε hγ.le)) γ,
    expMoment_expTilt_eq_inv hf]

private lemma measureExpMoment_expTilt_weibull_eq {k γ : ℝ} (hk0 : 0 < k) (hγ : 0 < γ) :
    measureExpMoment (densityMeasure (expTilt γ (TauCeti.Probability.weibullPDFReal k 1))) γ =
      (expMoment (TauCeti.Probability.weibullPDFReal k 1) (-γ))⁻¹ := by
  have hg := (isPosProbDensity_weibullPDFReal hk0 one_pos).isProbDensity
  rw [measureExpMoment_densityMeasure
      (isProbDensity_expTilt hg (integrable_exp_neg_mul_weibull hk0 hγ.le)) γ,
    expMoment_expTilt_eq_inv hg]

private lemma measureExpMoment_expTilt_ex2F_pos {ε γ : ℝ} (hε : 0 ≤ ε) (hγ : 0 < γ) :
    0 < measureExpMoment (densityMeasure (expTilt γ (ex2F ε))) γ := by
  rw [measureExpMoment_expTilt_ex2F_eq hε hγ]
  exact inv_pos.mpr
    (expMoment_pos_of_isProbDensity (isPosProbDensity_ex2F hε).isProbDensity
      (integrable_exp_neg_mul_ex2F hε hγ.le))

private lemma measureExpMoment_expTilt_weibull_pos {k γ : ℝ} (hk0 : 0 < k) (hγ : 0 < γ) :
    0 < measureExpMoment (densityMeasure (expTilt γ (TauCeti.Probability.weibullPDFReal k 1)))
      γ := by
  rw [measureExpMoment_expTilt_weibull_eq hk0 hγ]
  exact inv_pos.mpr
    (expMoment_pos_of_isProbDensity (isPosProbDensity_weibullPDFReal hk0 one_pos).isProbDensity
      (integrable_exp_neg_mul_weibull hk0 hγ.le))

/-- **Example 5 (`arXiv:2308.16727`, Section 3, repaired)**: for `0 < ε < 1`, `0 < k < 1`, and
`0 < γ`, the exponential tilts `F = densityMeasure (expTilt γ (ex2F ε))` and
`G = densityMeasure (expTilt γ (weibullPDFReal k 1))` satisfy `F, G ∈ ℒ_γ`, `G ∈ 𝒮_γ`,
`F ∉ 𝒮_γ`, `F ∗ G ∉ 𝒮_γ`, `upperTailProb G x / upperTailProb F x → 0`,
`Integrable (fun x ↦ Real.exp (γ * x)) F`, and the repaired tail asymptotic
`upperTailProb (F ∗ G) x / (measureExpMoment G γ * upperTailProb F x) → 1`, giving a
counterexample to Lemma 1 of Klüppelberg and Villaseñor (1991). -/
theorem example5 {ε k γ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hk0 : 0 < k) (hk1 : k < 1)
    (hγ : 0 < γ) :
    let fTilt := expTilt γ (ex2F ε)
    let gTilt := expTilt γ (TauCeti.Probability.weibullPDFReal k 1)
    let F := densityMeasure fTilt
    let G := densityMeasure gTilt
    IsPosProbDensity fTilt ∧ IsPosProbDensity gTilt ∧
      IsProbabilityMeasure F ∧ IsProbabilityMeasure G ∧
      IsLongTailedGamma γ fTilt ∧ IsLongTailedGamma γ (upperTailProb F) ∧
      IsLongTailedGamma γ gTilt ∧ IsLongTailedGamma γ (upperTailProb G) ∧
      IsSubexpDensityGamma γ gTilt ∧ IsSubexpMeasureGamma γ G ∧
      ¬ IsSubexpDensityGamma γ fTilt ∧ ¬ IsSubexpMeasureGamma γ F ∧
      Integrable (fun x ↦ Real.exp (γ * x)) F ∧
      Integrable (fun x ↦ Real.exp (γ * x)) G ∧
      ¬ IsSubexpDensityGamma γ (fTilt ⋆ gTilt) ∧ ¬ IsSubexpMeasureGamma γ (F ∗ G) ∧
      Tendsto (fun x ↦ upperTailProb G x / upperTailProb F x) atTop (𝓝 0) ∧
      Tendsto (fun x ↦ upperTailProb (F ∗ G) x / (measureExpMoment G γ * upperTailProb F x))
        atTop (𝓝 1) := by
  intro fTilt gTilt F G
  have hf := isPosProbDensity_ex2F hε0.le
  have hg := isPosProbDensity_weibullPDFReal hk0 one_pos
  have hint_f := integrable_exp_neg_mul_ex2F hε0.le hγ.le
  have hint_g := integrable_exp_neg_mul_weibull hk0 hγ.le
  have hfTilt := isPosProbDensity_expTilt hf hint_f
  have hgTilt := isPosProbDensity_expTilt hg hint_g
  have hF_prob := isProbabilityMeasure_densityMeasure hfTilt.isProbDensity
  have hG_prob := isProbabilityMeasure_densityMeasure hgTilt.isProbDensity
  have hfTilt_lt : IsLongTailedGamma γ fTilt :=
    (lem_exp_tilt_longTailed hf.isProbDensity hγ hint_f).mpr (isLongTailedFn_ex2F hε0.le hε1)
  have hgTilt_lt : IsLongTailedGamma γ gTilt :=
    (lem_exp_tilt_longTailed hg.isProbDensity hγ hint_g).mpr
      (isLongTailedFn_weibullPDFReal hk0 hk1 one_pos)
  have hF_tail_lt : IsLongTailedGamma γ (upperTailProb F) :=
    hfTilt_lt.upperTailProb_densityMeasure hfTilt.isProbDensity
  have hG_tail_lt : IsLongTailedGamma γ (upperTailProb G) :=
    hgTilt_lt.upperTailProb_densityMeasure hgTilt.isProbDensity
  have hgTilt_sub : IsSubexpDensityGamma γ gTilt :=
    (lem_exp_tilt_subexp hg.isProbDensity hγ hint_g).mpr
      (isSubexpDensity_weibullPDFReal hk0 hk1 one_pos)
  have hG_sub : IsSubexpMeasureGamma γ G := hgTilt_sub.isSubexpMeasureGamma_densityMeasure
  have hfTilt_ns : ¬ IsSubexpDensityGamma γ fTilt := fun h ↦
    not_isSubexpDensity_ex2F hε0 ((lem_exp_tilt_subexp hf.isProbDensity hγ hint_f).mp h)
  have hfTilt_exp : Integrable (fun x ↦ Real.exp (γ * x) * fTilt x) volume :=
    integrable_exp_mul_expTilt hf.isProbDensity γ
  have hF_ns : ¬ IsSubexpMeasureGamma γ F := by
    rwa [isSubexpMeasureGamma_densityMeasure_iff hfTilt.isProbDensity hγ hfTilt_lt hfTilt_exp]
  have hF_exp : Integrable (fun x ↦ Real.exp (γ * x)) F := by
    dsimp only [F]; rw [densityMeasure_def, integrable_withDensity_iff
      hfTilt.isProbDensity.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact hfTilt_exp.congr (Eventually.of_forall fun x ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hfTilt.isProbDensity.nonneg x)])
  have hG_exp : Integrable (fun x ↦ Real.exp (γ * x)) G :=
    (isSubexpMeasureGamma_iff.mp hG_sub).2.2.1
  have hex4 := example4 hε0 hε1 hk0 hk1
  have hfg_ns_density : ¬ IsSubexpDensity (ex2F ε ⋆ TauCeti.Probability.weibullPDFReal k 1) :=
    hex4.2.2.2.2.2.2.2.2.1
  have hfgTilt_ns : ¬ IsSubexpDensityGamma γ (fTilt ⋆ gTilt) := fun h ↦
    hfg_ns_density
      ((lem_exp_tilt_convolution_subexp hf.isProbDensity hg.isProbDensity hγ hint_f hint_g).mpr h)
  have hfg_d : IsProbDensity (ex2F ε ⋆ TauCeti.Probability.weibullPDFReal k 1) :=
    isProbDensity_convolution hf.isProbDensity hg.isProbDensity
  have hfgTilt_eq : fTilt ⋆ gTilt = expTilt γ (ex2F ε ⋆ TauCeti.Probability.weibullPDFReal k 1) :=
    funext (expTilt_convolution_eq hint_f hint_g)
  have hfgTilt_d : IsProbDensity (fTilt ⋆ gTilt) :=
    isProbDensity_convolution hfTilt.isProbDensity hgTilt.isProbDensity
  have hfgTilt_exp : Integrable (fun x ↦ Real.exp (γ * x) * (fTilt ⋆ gTilt) x) volume := by
    rw [hfgTilt_eq]; exact integrable_exp_mul_expTilt hfg_d γ
  have hfgTilt_lt : IsLongTailedGamma γ (fTilt ⋆ gTilt) :=
    hfTilt_lt.convolution hgTilt_lt hfTilt.isProbDensity hgTilt.isProbDensity hfTilt_exp
      (integrable_exp_mul_expTilt hg.isProbDensity γ)
  have hFG_eq : F ∗ G = densityMeasure (fTilt ⋆ gTilt) :=
    densityMeasure_conv hfTilt.isProbDensity hgTilt.isProbDensity
  have hFG_ns : ¬ IsSubexpMeasureGamma γ (F ∗ G) := by
    rw [hFG_eq, isSubexpMeasureGamma_densityMeasure_iff hfgTilt_d hγ hfgTilt_lt hfgTilt_exp]
    exact hfgTilt_ns
  have htail_G : Tendsto (fun x ↦ upperTailProb G x / gTilt x) atTop (𝓝 γ⁻¹) :=
    hgTilt_lt.tendsto_upperTailProb_div hgTilt.isProbDensity hγ
  have htail_F : Tendsto (fun x ↦ upperTailProb F x / fTilt x) atTop (𝓝 γ⁻¹) :=
    hfTilt_lt.tendsto_upperTailProb_div hfTilt.isProbDensity hγ
  have hmom_f_pos : 0 < expMoment (ex2F ε) (-γ) :=
    expMoment_pos_of_isProbDensity hf.isProbDensity hint_f
  have hmom_g_pos : 0 < expMoment (TauCeti.Probability.weibullPDFReal k 1) (-γ) :=
    expMoment_pos_of_isProbDensity hg.isProbDensity hint_g
  have hratio_gf : Tendsto (fun x ↦ gTilt x / fTilt x) atTop (𝓝 0) := by
    have h0 := (ex4_weibull_div_ex2F_tendsto_zero hε0.le hk0).const_mul
      (expMoment (ex2F ε) (-γ) / expMoment (TauCeti.Probability.weibullPDFReal k 1) (-γ))
    rw [mul_zero] at h0
    refine h0.congr fun x ↦ ?_
    dsimp only [gTilt, fTilt]; rw [expTilt_def, expTilt_def]
    have hexp_ne : Real.exp (-γ * x) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hmom_f_pos.ne', hmom_g_pos.ne', hexp_ne]
  have hG_div_F : Tendsto (fun x ↦ upperTailProb G x / upperTailProb F x) atTop (𝓝 0) := by
    have h0 : Tendsto
        (fun x ↦ (upperTailProb G x / gTilt x) * (gTilt x / fTilt x) /
          (upperTailProb F x / fTilt x)) atTop (𝓝 (γ⁻¹ * 0 / γ⁻¹)) :=
      (htail_G.mul hratio_gf).div htail_F (inv_ne_zero hγ.ne')
    rw [mul_zero, zero_div] at h0
    refine h0.congr' ?_
    filter_upwards [hfTilt_lt.eventually_pos, hgTilt_lt.eventually_pos] with x hfx hgx
    have hFx_pos : 0 < upperTailProb F x :=
      upperTailProb_densityMeasure_pos_of_isLongTailedGamma hfTilt.isProbDensity hfTilt_lt x
    field_simp [hfx.ne', hgx.ne', hFx_pos.ne']
  have htail_FG :
      Tendsto (fun x ↦ upperTailProb (F ∗ G) x / (fTilt ⋆ gTilt) x) atTop (𝓝 γ⁻¹) := by
    simpa only [hFG_eq] using hfgTilt_lt.tendsto_upperTailProb_div hfgTilt_d hγ
  have hmom_G_eq :
      measureExpMoment G γ = (expMoment (TauCeti.Probability.weibullPDFReal k 1) (-γ))⁻¹ :=
    measureExpMoment_expTilt_weibull_eq hk0 hγ
  have hmom_G_pos : 0 < measureExpMoment G γ := measureExpMoment_expTilt_weibull_pos hk0 hγ
  have hratio_conv :
      Tendsto (fun x ↦ (fTilt ⋆ gTilt) x / fTilt x) atTop (𝓝 (measureExpMoment G γ)) := by
    have h1 := hex4.2.2.2.2.2.2.2.2.2.1.const_mul (measureExpMoment G γ)
    rw [mul_one] at h1
    refine h1.congr fun x ↦ ?_
    have hfTilt_eq : fTilt x = Real.exp (-γ * x) * ex2F ε x / expMoment (ex2F ε) (-γ) :=
      expTilt_def γ (ex2F ε) x
    rw [hfgTilt_eq, expTilt_def, hfTilt_eq, expMoment_conv_neg hint_f hint_g, hmom_G_eq]
    have hexp_ne : Real.exp (-γ * x) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hmom_f_pos.ne', hmom_g_pos.ne', hexp_ne]
  have hFG_div_F :
      Tendsto (fun x ↦ upperTailProb (F ∗ G) x / (measureExpMoment G γ * upperTailProb F x))
        atTop (𝓝 1) := by
    have h1 : Tendsto
        (fun x ↦ ((upperTailProb (F ∗ G) x / (fTilt ⋆ gTilt) x) * ((fTilt ⋆ gTilt) x / fTilt x)) /
          (measureExpMoment G γ * (upperTailProb F x / fTilt x)))
        atTop (𝓝 ((γ⁻¹ * measureExpMoment G γ) / (measureExpMoment G γ * γ⁻¹))) :=
      (htail_FG.mul hratio_conv).div (htail_F.const_mul (measureExpMoment G γ))
        (mul_pos hmom_G_pos (inv_pos.mpr hγ)).ne'
    have hlim_eq : (γ⁻¹ * measureExpMoment G γ) / (measureExpMoment G γ * γ⁻¹) = 1 := by
      field_simp [hγ.ne', hmom_G_pos.ne']
    rw [hlim_eq] at h1
    refine h1.congr' ?_
    filter_upwards [hfTilt_lt.eventually_pos, hfgTilt_lt.eventually_pos] with x hfx hfgx
    have hFx_pos : 0 < upperTailProb F x :=
      upperTailProb_densityMeasure_pos_of_isLongTailedGamma hfTilt.isProbDensity hfTilt_lt x
    field_simp [hfx.ne', hfgx.ne', hFx_pos.ne', hmom_G_pos.ne']
  exact ⟨hfTilt, hgTilt, hF_prob, hG_prob, hfTilt_lt, hF_tail_lt, hgTilt_lt, hG_tail_lt,
    hgTilt_sub, hG_sub, hfTilt_ns, hF_ns, hF_exp, hG_exp, hfgTilt_ns, hFG_ns, hG_div_F, hFG_div_F⟩

/-- Erratum witness 1 (`main.tex`, line 1440): for every `γ > 0` and `0 ≤ ε`,
`x ↦ exp(γ * x) * ex2F ε x` is not Lebesgue integrable on `ℝ` (so `f̂(γ) = +∞`). -/
theorem not_integrable_exp_mul_ex2F {ε γ : ℝ} (hε : 0 ≤ ε) (hγ : 0 < γ) :
    ¬ Integrable (fun x ↦ Real.exp (γ * x) * ex2F ε x) volume := by
  intro hint
  obtain ⟨c, hc, hlb⟩ := ex2F_ge_lowerEnvelope hε
  have hsmall : ∀ᶠ x : ℝ in atTop, x ^ (4 + ε) * Real.exp (-γ * x) < c :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4 + ε) γ hγ).eventually (Iio_mem_nhds hc)
  have hge1 : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.exp (γ * x) * ex2F ε x := by
    filter_upwards [eventually_ge_atTop (Real.exp 4), hsmall] with x hx hsm
    have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 4)).trans_le hx
    have hx_pos : 0 < x := zero_lt_one.trans hx1
    have hlog_pos : 0 < Real.log x := Real.log_pos hx1
    have hlog_le : Real.log x ≤ x :=
      (Real.log_le_sub_one_of_pos hx_pos).trans (sub_le_self x zero_le_one)
    have hrpow_log : x ^ (-(3 + ε)) ≤ (Real.log x) ^ (-(3 + ε)) := by
      rw [Real.rpow_neg hx_pos.le, Real.rpow_neg hlog_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hlog_pos _)
        (Real.rpow_le_rpow hlog_pos.le hlog_le (by linarith))
    have hx_pow : x⁻¹ * x ^ (-(3 + ε)) = x ^ (-(4 + ε)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx_pos]; congr 1; ring
    have h1_le : 1 ≤ Real.exp (γ * x) * (c * x ^ (-(4 + ε))) := by
      have hpos : 0 < x ^ (4 + ε) * Real.exp (-γ * x) :=
        mul_pos (Real.rpow_pos_of_pos hx_pos _) (Real.exp_pos _)
      have hdiv : 1 ≤ c / (x ^ (4 + ε) * Real.exp (-γ * x)) := (one_le_div hpos).mpr hsm.le
      refine hdiv.trans_eq ?_
      rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hx_pos.le, ← Real.exp_neg, neg_mul, neg_neg]
      ring
    calc (1 : ℝ) ≤ Real.exp (γ * x) * (c * x ^ (-(4 + ε))) := h1_le
      _ = Real.exp (γ * x) * (c * (x⁻¹ * x ^ (-(3 + ε)))) := by rw [hx_pow]
      _ ≤ Real.exp (γ * x) * (c * (x⁻¹ * (Real.log x) ^ (-(3 + ε)))) := by gcongr
      _ ≤ Real.exp (γ * x) * ex2F ε x := by gcongr; exact hlb x hx
  obtain ⟨M, hM⟩ := eventually_atTop.mp hge1
  obtain ⟨N, hN⟩ := exists_nat_gt (∫ x, Real.exp (γ * x) * ex2F ε x)
  have hle_N : (N : ℝ) ≤ ∫ x in Icc M (M + (N : ℝ)), Real.exp (γ * x) * ex2F ε x := by
    have hconst : (N : ℝ) = ∫ _ in Icc M (M + (N : ℝ)), (1 : ℝ) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, add_sub_cancel_left,
        ENNReal.toReal_ofReal (Nat.cast_nonneg N), smul_eq_mul, mul_one]
    conv_lhs => rw [hconst]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hint.integrableOn measurableSet_Icc fun x hx ↦ hM x hx.1
  have hle_tot : ∫ x in Icc M (M + (N : ℝ)), Real.exp (γ * x) * ex2F ε x ≤
      ∫ x, Real.exp (γ * x) * ex2F ε x :=
    setIntegral_le_integral hint (Eventually.of_forall fun x ↦
      mul_nonneg (Real.exp_pos _).le ((isPosProbDensity_ex2F hε).isProbDensity.nonneg x))
  linarith

private lemma expMoment_ex2F_neg_le {ε γ : ℝ} (hε : 0 ≤ ε) (hγ : 0 < γ) :
    let C₀ := (∫ t, ex2RawF ε t)⁻¹ * ex2W ε 4
    expMoment (ex2F ε) (-γ) ≤ (C₀ + 1) * γ⁻¹ := by
  intro C₀
  have hf := isPosProbDensity_ex2F hε
  have hint : Integrable (fun x ↦ Real.exp (-γ * x) * ex2F ε x) volume :=
    integrable_exp_neg_mul_of_isPosProbDensity hf hγ.le
  have hsplit : expMoment (ex2F ε) (-γ) =
      (∫ x in Iic 0, Real.exp (-γ * x) * ex2F ε x) +
        (∫ x in Ioc 0 (ex2A 4), Real.exp (-γ * x) * ex2F ε x) +
        (∫ x in Ioi (ex2A 4), Real.exp (-γ * x) * ex2F ε x) := by
    have hunion : Ioc 0 (ex2A 4) ∪ Ioi (ex2A 4) = Ioi 0 := by
      rw [Ioc_union_Ioi (le_max_right 0 (ex2A 4)), min_eq_left (ex2A_pos 4).le]
    rw [expMoment_def,
      ← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn, ← hunion,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        hint.integrableOn hint.integrableOn,
      add_assoc]
  have h0 : ∫ x in Iic 0, Real.exp (-γ * x) * ex2F ε x = 0 := by
    rw [integral_Iic_eq_integral_Iio]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hf.eq_zero_of_neg hx, mul_zero]
  have h1 : ∫ x in Ioc 0 (ex2A 4), Real.exp (-γ * x) * ex2F ε x ≤ C₀ * γ⁻¹ := by
    have hconst : ∀ x ∈ Ioc 0 (ex2A 4), Real.exp (-γ * x) * ex2F ε x = Real.exp (-γ * x) * C₀ :=
      fun x hx ↦ by
        rw [ex2F_def, normalizeDensity_def, ex2RawF_def, ite_eq_right (not_lt.mpr hx.1.le),
          ite_eq_left hx.2]
    have hC₀_nn : 0 ≤ C₀ :=
      mul_nonneg (inv_nonneg.mpr (integral_ex2RawF_pos hε).le) (ex2W_nonneg ε 4)
    rw [setIntegral_congr_fun measurableSet_Ioc hconst, integral_mul_const, mul_comm _ C₀]
    refine mul_le_mul_of_nonneg_left ?_ hC₀_nn
    calc ∫ x in Ioc 0 (ex2A 4), Real.exp (-γ * x)
        ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-γ * x) :=
          setIntegral_mono_set (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hγ) 0)
            (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
            (Eventually.of_forall fun _ hy ↦ hy.1)
      _ = γ⁻¹ := by
          rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hγ) 0, mul_zero, Real.exp_zero,
            neg_div_neg_eq, one_div]
  have h2 : ∫ x in Ioi (ex2A 4), Real.exp (-γ * x) * ex2F ε x ≤ γ⁻¹ := by
    have hpt : ∀ x ∈ Ioi (ex2A 4), Real.exp (-γ * x) * ex2F ε x ≤ Real.exp (-γ) * ex2F ε x :=
      fun x hx ↦ by
        have h1x : 1 ≤ x :=
          (by rw [ex2A_def]; exact Real.one_le_exp (by norm_num) : (1 : ℝ) ≤ ex2A 4).trans hx.le
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith)) (hf.isProbDensity.nonneg x)
    have hexp_inv : Real.exp (-γ) ≤ γ⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hγ (by linarith [Real.add_one_le_exp γ])
    calc ∫ x in Ioi (ex2A 4), Real.exp (-γ * x) * ex2F ε x
        ≤ ∫ x in Ioi (ex2A 4), Real.exp (-γ) * ex2F ε x :=
          setIntegral_mono_on hint.integrableOn
            (hf.isProbDensity.integrable.const_mul _).integrableOn measurableSet_Ioi hpt
      _ = Real.exp (-γ) * ∫ x in Ioi (ex2A 4), ex2F ε x := integral_const_mul _ _
      _ ≤ Real.exp (-γ) * ∫ x, ex2F ε x :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hf.isProbDensity.integrable
              (Eventually.of_forall hf.isProbDensity.nonneg))
            (Real.exp_pos _).le
      _ = Real.exp (-γ) := by rw [hf.isProbDensity.integral_eq_one, mul_one]
      _ ≤ γ⁻¹ := hexp_inv
  rw [hsplit, h0, zero_add]
  linarith

private lemma expMoment_weibull_neg_ge {k γ : ℝ} (hk0 : 0 < k) (hγ : 1 ≤ γ) :
    Real.exp (-2) * γ ^ (-k) ≤ expMoment (TauCeti.Probability.weibullPDFReal k 1) (-γ) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  have hγ_inv_pos : 0 < γ⁻¹ := inv_pos.mpr hγ_pos
  have hγ_inv_le1 : γ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hγ
  have hg := isPosProbDensity_weibullPDFReal hk0 one_pos
  have hint_g : Integrable (fun x ↦ Real.exp (-γ * x) * TauCeti.Probability.weibullPDFReal k 1 x)
      volume := integrable_exp_neg_mul_of_isPosProbDensity hg hγ_pos.le
  have hint_rpow : IntegrableOn (fun x : ℝ ↦ (Real.exp (-2) * k) * x ^ (k - 1))
      (Ioc 0 γ⁻¹) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hγ_inv_pos.le).mp
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < k - 1)).const_mul
        (Real.exp (-2) * k)))
  have hpt : ∀ x ∈ Ioc 0 γ⁻¹, (Real.exp (-2) * k) * x ^ (k - 1) ≤
      Real.exp (-γ * x) * TauCeti.Probability.weibullPDFReal k 1 x := fun x hx ↦ by
    have hx_le1 : x ≤ 1 := hx.2.trans hγ_inv_le1
    have hγx : γ * x ≤ 1 := by
      calc γ * x ≤ γ * γ⁻¹ := mul_le_mul_of_nonneg_left hx.2 hγ_pos.le
        _ = 1 := mul_inv_cancel₀ hγ_pos.ne'
    have h1 : Real.exp (-1) ≤ Real.exp (-γ * x) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-1) ≤ Real.exp (-x ^ k) :=
      Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_one hx.1.le hx_le1 hk0.le))
    rw [TauCeti.Probability.weibullPDFReal_of_pos hk0 zero_lt_one hx.1, div_one, div_one]
    have hbase : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
      rw [← Real.exp_add]; norm_num
    calc (Real.exp (-2) * k) * x ^ (k - 1)
        = (Real.exp (-1) * Real.exp (-1)) * (k * x ^ (k - 1)) := by rw [hbase]; ring
      _ ≤ (Real.exp (-γ * x) * Real.exp (-x ^ k)) * (k * x ^ (k - 1)) := by
          gcongr
          exact mul_nonneg hk0.le (Real.rpow_nonneg hx.1.le _)
      _ = Real.exp (-γ * x) * (k * x ^ (k - 1) * Real.exp (-x ^ k)) := by ring
  have heval : ∫ x in Ioc 0 γ⁻¹, (Real.exp (-2) * k) * x ^ (k - 1) =
      Real.exp (-2) * γ ^ (-k) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hγ_inv_pos.le,
      integral_rpow (Or.inl (by linarith : -1 < k - 1)), sub_add_cancel,
      Real.zero_rpow hk0.ne', sub_zero, Real.inv_rpow hγ_pos.le, ← Real.rpow_neg hγ_pos.le]
    field_simp [hk0.ne']
  calc Real.exp (-2) * γ ^ (-k)
      = ∫ x in Ioc 0 γ⁻¹, (Real.exp (-2) * k) * x ^ (k - 1) := heval.symm
    _ ≤ ∫ x in Ioc 0 γ⁻¹, Real.exp (-γ * x) * TauCeti.Probability.weibullPDFReal k 1 x :=
        setIntegral_mono_on hint_rpow hint_g.integrableOn measurableSet_Ioc hpt
    _ ≤ expMoment (TauCeti.Probability.weibullPDFReal k 1) (-γ) := by
        rw [expMoment_def]
        exact setIntegral_le_integral hint_g (Eventually.of_forall fun _ ↦
          mul_nonneg (Real.exp_pos _).le (hg.isProbDensity.nonneg _))

/-- Erratum witness 2 (`main.tex`, lines 1439–1441): there exists `γ > 0` for which
`measureExpMoment G γ < measureExpMoment F γ`. -/
theorem exists_gamma_measureExpMoment_ne {ε k : ℝ} (hε : 0 ≤ ε) (hk0 : 0 < k) (hk1 : k < 1) :
    ∃ γ > 0,
      measureExpMoment (densityMeasure (expTilt γ (TauCeti.Probability.weibullPDFReal k 1))) γ <
        measureExpMoment (densityMeasure (expTilt γ (ex2F ε))) γ := by
  let C₀ : ℝ := (∫ t, ex2RawF ε t)⁻¹ * ex2W ε 4
  have hlim : Tendsto (fun γ : ℝ ↦ ((C₀ + 1) * Real.exp 2) * γ ^ (-(1 - k))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.mpr hk1)).const_mul
      ((C₀ + 1) * Real.exp 2)
  obtain ⟨γ, hγ1, hlt⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (hlim.eventually (Iio_mem_nhds one_pos))).exists
  have hγ : 0 < γ := zero_lt_one.trans_le hγ1
  have hgap : (C₀ + 1) * γ⁻¹ < Real.exp (-2) * γ ^ (-k) := by
    have hmul := mul_lt_mul_of_pos_right hlt
      (mul_pos (Real.exp_pos (-2)) (Real.rpow_pos_of_pos hγ (-k)))
    rw [one_mul] at hmul
    have hexp_2 : Real.exp 2 * Real.exp (-2) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hrpow_k : γ ^ (-(1 - k)) * γ ^ (-k) = γ⁻¹ := by
      rw [← Real.rpow_add hγ, ← Real.rpow_neg_one]; congr 1; ring
    calc (C₀ + 1) * γ⁻¹
        = ((C₀ + 1) * (Real.exp 2 * Real.exp (-2))) * (γ ^ (-(1 - k)) * γ ^ (-k)) := by
          rw [hexp_2, mul_one, hrpow_k]
      _ = ((C₀ + 1) * Real.exp 2 * γ ^ (-(1 - k))) * (Real.exp (-2) * γ ^ (-k)) := by ring
      _ < Real.exp (-2) * γ ^ (-k) := hmul
  have hlt_neg : expMoment (ex2F ε) (-γ) <
      expMoment (TauCeti.Probability.weibullPDFReal k 1) (-γ) :=
    (expMoment_ex2F_neg_le hε hγ).trans_lt (hgap.trans_le (expMoment_weibull_neg_ge hk0 hγ1))
  refine ⟨γ, hγ, ?_⟩
  rw [measureExpMoment_expTilt_weibull_eq hk0 hγ, measureExpMoment_expTilt_ex2F_eq hε hγ]
  exact inv_strictAnti₀ (expMoment_pos_of_isProbDensity (isPosProbDensity_ex2F hε).isProbDensity
    (integrable_exp_neg_mul_ex2F hε hγ.le)) hlt_neg

/-- Erratum witness 3 (`main.tex`, lines 1439–1441): whenever `measureExpMoment G γ ≠
measureExpMoment F γ`, the asymptotic `upperTailProb (F ∗ G) x / (measureExpMoment F γ *
upperTailProb F x) → 1` fails. -/
theorem not_tendsto_ex5_with_F_moment {ε k γ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hk0 : 0 < k) (hk1 : k < 1) (hγ : 0 < γ)
    (hne :
      measureExpMoment (densityMeasure (expTilt γ (TauCeti.Probability.weibullPDFReal k 1))) γ ≠
        measureExpMoment (densityMeasure (expTilt γ (ex2F ε))) γ) :
    let F := densityMeasure (expTilt γ (ex2F ε))
    let G := densityMeasure (expTilt γ (TauCeti.Probability.weibullPDFReal k 1))
    ¬ Tendsto (fun x ↦ upperTailProb (F ∗ G) x / (measureExpMoment F γ * upperTailProb F x))
        atTop (𝓝 1) := by
  intro F G hbad
  have hgood := (example5 hε0 hε1 hk0 hk1 hγ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hmom_F_pos : 0 < measureExpMoment F γ := measureExpMoment_expTilt_ex2F_pos hε0.le hγ
  have hmom_G_pos : 0 < measureExpMoment G γ := measureExpMoment_expTilt_weibull_pos hk0 hγ
  have hlim_ratio :
      Tendsto (fun x ↦ upperTailProb (F ∗ G) x / (measureExpMoment F γ * upperTailProb F x))
        atTop (𝓝 (measureExpMoment G γ / measureExpMoment F γ)) := by
    have hmul := hgood.const_mul (measureExpMoment G γ / measureExpMoment F γ)
    rw [mul_one] at hmul
    refine hmul.congr fun x ↦ ?_
    dsimp only [F, G]
    calc (measureExpMoment G γ / measureExpMoment F γ) *
          (upperTailProb (F ∗ G) x / (measureExpMoment G γ * upperTailProb F x))
        = (measureExpMoment G γ * upperTailProb (F ∗ G) x) /
            (measureExpMoment G γ * (measureExpMoment F γ * upperTailProb F x)) := by ring
      _ = upperTailProb (F ∗ G) x / (measureExpMoment F γ * upperTailProb F x) :=
          mul_div_mul_left _ _ hmom_G_pos.ne'
  have heq : measureExpMoment G γ / measureExpMoment F γ = 1 :=
    tendsto_nhds_unique hlim_ratio hbad
  exact hne ((div_eq_one_iff_eq hmom_F_pos.ne').mp heq)

/-- Combined Example 5 erratum theorem (`main.tex`, lines 1439–1441): `x ↦ exp(γ * x) * ex2F ε x`
is never integrable for any `γ > 0`, and there exists `γ > 0` with `measureExpMoment G γ <
measureExpMoment F γ` for which the printed constant `measureExpMoment F γ` fails to give ratio
limit `1`. -/
theorem example5_erratum {ε k : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hk0 : 0 < k) (hk1 : k < 1) :
    (∀ γ > 0, ¬ Integrable (fun x ↦ Real.exp (γ * x) * ex2F ε x) volume) ∧
      ∃ γ > 0,
        let F := densityMeasure (expTilt γ (ex2F ε))
        let G := densityMeasure (expTilt γ (TauCeti.Probability.weibullPDFReal k 1))
        measureExpMoment G γ < measureExpMoment F γ ∧
          ¬ Tendsto (fun x ↦ upperTailProb (F ∗ G) x / (measureExpMoment F γ * upperTailProb F x))
            atTop (𝓝 1) := by
  refine ⟨fun _ hγ ↦ not_integrable_exp_mul_ex2F hε0.le hγ, ?_⟩
  obtain ⟨γ, hγ, hlt⟩ := exists_gamma_measureExpMoment_ne hε0.le hk0 hk1
  exact ⟨γ, hγ, hlt, not_tendsto_ex5_with_F_moment hε0 hε1 hk0 hk1 hγ hlt.ne⟩

end Example5

end Papers.arxiv_2308_16727
