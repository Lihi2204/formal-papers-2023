module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxun Li, Yanni Xiao, "Analysis of a
   stochastic SIR model with media effects", arXiv:2309.08126 (v1),
   https://arxiv.org/abs/2309.08126v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08126.PathwiseCalculus

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Disease Extinction Thresholds for the Stochastic SIR Model with Media Effects

This module formalizes Section 2.2 of Li and Xiao (`arXiv:2309.08126v1`):
1. **Theorem 2.3**: When `R₀ˢ < 1` and `σ² < μ β / Λ`, for any initial
   value `(S₀, I₀, R₀) ∈ Γ`, the infected class `I(t)`, recovered class `R(t)`, and susceptible
   deficit `Λ / μ - S(t)` decay exponentially almost surely:
   * `limsup_{t → ∞} (1 / t) ln I(t) ≤ (μ + γ) (R₀ˢ - 1) < 0` `P`-a.s.,
   * `limsup_{t → ∞} (1 / t) ln R(t) ≤ max {(μ + γ) (R₀ˢ - 1), -μ} < 0` `P`-a.s.,
   * `limsup_{t → ∞} (1 / t) ln (Λ / μ - S(t)) ≤ max {(μ + γ) (R₀ˢ - 1), -μ} < 0` `P`-a.s.
2. **Theorem 2.4**: When `σ² > β² / (2 (μ + γ))` (large environmental
   noise), for any `(S₀, I₀, R₀) ∈ Γ`,
   * `limsup_{t → ∞} (1 / t) ln I(t) ≤ β² / (2 σ²) - μ - γ < 0` `P`-a.s.,
   * `limsup_{t → ∞} (1 / t) ln R(t) ≤ max {β² / (2 σ²) - μ - γ, -μ} < 0` `P`-a.s.,
   * `limsup_{t → ∞} (1 / t) ln (Λ / μ - S(t)) ≤ max {β² / (2 σ²) - μ - γ, -μ} < 0` `P`-a.s.
3. **Remark 2 (`LiXiao0131.tex:292-294`)**: Extension of the exponential extinction bounds for
   `I(t)` and `R(t)` in Theorems 2.3 and 2.4 to arbitrary initial values `(S₀, I₀, R₀) ∈ ℝ₊³`.

## Main declarations

* `Papers.arxiv_2309_08126.StochasticSIRParams.quadG_le_global_max`,
  `Papers.arxiv_2309_08126.StochasticSIRParams.quadG_le_of_le_threshold`.
* `Papers.arxiv_2309_08126.IsStochasticSIRSolution.thm_extinction_small_noise`.
* `Papers.arxiv_2309_08126.IsStochasticSIRSolution.thm_extinction_large_noise`.
* `Papers.arxiv_2309_08126.IsStochasticSIRSolution.remark_extinction_positive_octant`.

## Source correspondence

* `LiXiao0131.tex` (`arXiv:2309.08126v1`, Section 2.2):
  * Theorem 2.3: `thm_extinction_small_noise`.
  * Theorem 2.4: `thm_extinction_large_noise`.
  * Remark (`LiXiao0131.tex:292-294`): `remark_extinction_positive_octant`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Interval

namespace Papers.arxiv_2309_08126

namespace StochasticSIRParams

variable (p : StochasticSIRParams)

/-- Global quadratic upper bound `g(x) ≤ β² / (2 σ²) - μ - γ` for all `x ∈ ℝ`. -/
theorem quadG_le_global_max (x : ℝ) :
    p.quadG x ≤ p.β ^ 2 / (2 * p.σ ^ 2) - p.μ - p.γ := by
  rw [quadG_apply]
  have hσ : p.σ ≠ 0 := p.hσ.ne'
  have hsq : 0 ≤ (1 / 2) * (p.σ * x - p.β / p.σ) ^ 2 := by
    have := sq_nonneg (p.σ * x - p.β / p.σ); linarith
  have hid : p.β ^ 2 / (2 * p.σ ^ 2) - p.μ - p.γ -
      (-(1 / 2) * p.σ ^ 2 * x ^ 2 + p.β * x - p.μ - p.γ) =
      (1 / 2) * (p.σ * x - p.β / p.σ) ^ 2 := by
    field_simp
    ring
  linarith

/-- Monotonicity bound on `g`: if `x ≤ M` and `σ² * M ≤ β`, then `g(x) ≤ g(M)`. -/
theorem quadG_le_of_le_threshold {x M : ℝ} (hxM : x ≤ M) (hvert : p.σ ^ 2 * M ≤ p.β) :
    p.quadG x ≤ p.quadG M := by
  rw [quadG_apply, quadG_apply]
  have hdiff :
      (-(1 / 2) * p.σ ^ 2 * M ^ 2 + p.β * M - p.μ - p.γ) -
        (-(1 / 2) * p.σ ^ 2 * x ^ 2 + p.β * x - p.μ - p.γ) =
      (M - x) * (p.β - (1 / 2) * p.σ ^ 2 * (M + x)) := by ring
  have h1 : 0 ≤ M - x := sub_nonneg.mpr hxM
  have h2 : 0 ≤ p.β - (1 / 2) * p.σ ^ 2 * (M + x) := by
    have hσ2 : 0 ≤ (1 / 2) * p.σ ^ 2 := by have := sq_nonneg p.σ; linarith
    have hMx : M + x ≤ 2 * M := by linarith
    nlinarith
  have hprod : 0 ≤ (M - x) * (p.β - (1 / 2) * p.σ ^ 2 * (M + x)) := mul_nonneg h1 h2
  linarith

end StochasticSIRParams

section ExtinctionPathwise

private lemma continuous_quadG (p : StochasticSIRParams) : Continuous p.quadG := by
  have hq : p.quadG = fun x ↦ -(1 / 2) * p.σ ^ 2 * x ^ 2 + p.β * x - p.μ - p.γ :=
    funext p.quadG_apply
  rw [hq]
  exact (((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id)).sub
    continuous_const).sub continuous_const

private lemma continuous_driftLogI_comp (p : StochasticSIRParams) {s i : ℝ≥0 → ℝ}
    (hs : Continuous s) (hi : Continuous i) :
    Continuous (fun u : ℝ ↦ p.driftLogI (s u.toNNReal) (i u.toNNReal)) := by
  have h1 : p.driftLogI = fun x y ↦ p.β * Real.exp (-p.α * y) * x - (p.μ + p.γ) -
      (1 / 2) * p.σ ^ 2 * Real.exp (-2 * p.α * y) * x ^ 2 := funext₂ p.driftLogI_apply
  rw [h1]
  have hs' : Continuous (fun u : ℝ ↦ s u.toNNReal) := hs.comp continuous_real_toNNReal
  have hi' : Continuous (fun u : ℝ ↦ i u.toNNReal) := hi.comp continuous_real_toNNReal
  have he1 : Continuous (fun u : ℝ ↦ Real.exp (-p.α * i u.toNNReal)) :=
    Real.continuous_exp.comp (continuous_const.mul hi')
  have he2 : Continuous (fun u : ℝ ↦ Real.exp (-2 * p.α * i u.toNNReal)) :=
    Real.continuous_exp.comp (continuous_const.mul hi')
  exact (((continuous_const.mul he1).mul hs').sub continuous_const).sub
    ((continuous_const.mul he2).mul (hs'.pow 2))

private lemma integral_exp_mul_Ioc {a T₀ t : ℝ} (ha : a ≠ 0) (hTt : T₀ ≤ t) :
    ∫ s in Set.Ioc T₀ t, Real.exp (a * s) = (Real.exp (a * t) - Real.exp (a * T₀)) / a := by
  rw [← intervalIntegral.integral_of_le hTt]
  have hderiv : ∀ x ∈ Set.uIcc T₀ t,
      HasDerivAt (fun u ↦ Real.exp (a * u) / a) (Real.exp (a * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun u ↦ Real.exp (a * u)) (Real.exp (a * x) * a) x := by
      simpa using (HasDerivAt.const_mul a (hasDerivAt_id x)).exp
    simpa [mul_div_cancel_right₀ _ ha] using h1.div_const a
  have hcont : Continuous (fun u ↦ Real.exp (a * u)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable hcont T₀ t)]
  ring

private lemma limsup_log_I_le_of_drift_le {c c_lo : ℝ} {i : ℝ≥0 → ℝ} {l : ℝ → ℝ} {M : ℝ≥0 → ℝ}
    (hdecomp : ∀ t : ℝ≥0,
      Real.log (i t) = Real.log (i 0) + (∫ s in Set.Ioc (0 : ℝ) (t : ℝ), l s) + M t)
    (hM_lim : Tendsto (fun t : ℝ ↦ (1 / t) * M t.toNNReal) atTop (𝓝 0))
    {T₀ : ℝ}
    (hl_int : ∀ t : ℝ, 0 ≤ t → IntegrableOn l (Set.Ioc 0 t))
    (hl_le : ∀ s : ℝ, T₀ < s → l s ≤ c)
    (hl_ge : ∀ s : ℝ, T₀ < s → c_lo ≤ l s) :
    limsup (fun t : ℝ ↦ (1 / t) * Real.log (i t.toNNReal)) atTop ≤ c ∧
      atTop.IsBoundedUnder (· ≤ ·) (fun t : ℝ ↦ (1 / t) * Real.log (i t.toNNReal)) := by
  let T₁ : ℝ := max T₀ 1
  have hT₁_pos : 0 < T₁ := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
  let C₀ : ℝ := Real.log (i 0) + (∫ s in Set.Ioc 0 T₁, l s) - T₁ * c
  let C₀_lo : ℝ := Real.log (i 0) + (∫ s in Set.Ioc 0 T₁, l s) - T₁ * c_lo
  have hev_upper : ∀ L : ℝ, c < L →
      ∀ᶠ t : ℝ in atTop, (1 / t) * Real.log (i t.toNNReal) ≤ L := by
    intro L hL
    let δ : ℝ := (L - c) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hL)
    have hM_ev : ∀ᶠ t : ℝ in atTop, |(1 / t) * M t.toNNReal| < δ / 2 := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hM_lim (δ / 2) (half_pos hδ)
      refine eventually_atTop.mpr ⟨N, fun t ht ↦ ?_⟩
      simpa [Real.dist_eq] using hN t ht
    filter_upwards [eventually_ge_atTop (max T₁ ((2 * (|C₀| + 1)) / δ)), hM_ev] with t ht hMt
    have ht_T₁ : T₁ ≤ t := (le_max_left _ _).trans ht
    have ht_pos : 0 < t := lt_of_lt_of_le hT₁_pos ht_T₁
    have hlog := hdecomp t.toNNReal
    rw [Real.coe_toNNReal t ht_pos.le] at hlog
    have hsplit : ∫ s in Set.Ioc 0 t, l s =
        (∫ s in Set.Ioc 0 T₁, l s) + (∫ s in Set.Ioc T₁ t, l s) := by
      have hunion : Set.Ioc 0 T₁ ∪ Set.Ioc T₁ t = Set.Ioc 0 t :=
        Set.Ioc_union_Ioc_eq_Ioc hT₁_pos.le ht_T₁
      rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hl_int T₁ hT₁_pos.le)
        ((hl_int t ht_pos.le).mono_set (Set.Ioc_subset_Ioc_left hT₁_pos.le))]
    have hint_le : ∫ s in Set.Ioc T₁ t, l s ≤ (t - T₁) * c := by
      have hconst : ∫ _ in Set.Ioc T₁ t, c = (t - T₁) * c := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht_T₁]
      rw [← hconst]
      refine setIntegral_mono_on
        ((hl_int t ht_pos.le).mono_set (Set.Ioc_subset_Ioc_left hT₁_pos.le))
        (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
        measurableSet_Ioc fun s hs ↦ hl_le s (lt_of_le_of_lt (le_max_left T₀ 1) hs.1)
    have hM_bound : (1 / t) * M t.toNNReal < δ / 2 := (abs_lt.mp hMt).2
    have hC₀_bound : (1 / t) * C₀ ≤ δ / 2 := by
      have h1 : C₀ ≤ |C₀| + 1 := by linarith [le_abs_self C₀]
      have h2 : (2 * (|C₀| + 1)) / δ ≤ t := (le_max_right _ _).trans ht
      have h3 : (|C₀| + 1) / t ≤ δ / 2 := by
        rw [div_le_iff₀ ht_pos]
        have h4 : 2 * (|C₀| + 1) ≤ t * δ := (div_le_iff₀ hδ).mp h2
        linarith
      calc
        (1 / t) * C₀ = C₀ / t := one_div_mul_eq_div t C₀
        _ ≤ (|C₀| + 1) / t := div_le_div_of_nonneg_right h1 ht_pos.le
        _ ≤ δ / 2 := h3
    have hlog_le : Real.log (i t.toNNReal) ≤ C₀ + t * c + M t.toNNReal := by
      have : C₀ + t * c = Real.log (i 0) + (∫ s in Set.Ioc 0 T₁, l s) + (t - T₁) * c := by
        dsimp [C₀]; ring
      linarith [hlog, hsplit, hint_le]
    have hstep : (1 / t) * Real.log (i t.toNNReal) < L := by
      have hlin : (1 / t) * (C₀ + t * c + M t.toNNReal) =
          (1 / t) * C₀ + c + (1 / t) * M t.toNNReal := by
        field_simp
      have hsum_lt : (1 / t) * C₀ + c + (1 / t) * M t.toNNReal < L := by
        dsimp [δ] at hM_bound hC₀_bound
        linarith
      calc
        (1 / t) * Real.log (i t.toNNReal)
          ≤ (1 / t) * (C₀ + t * c + M t.toNNReal) :=
            mul_le_mul_of_nonneg_left hlog_le (one_div_nonneg.mpr ht_pos.le)
        _ = (1 / t) * C₀ + c + (1 / t) * M t.toNNReal := hlin
        _ < L := hsum_lt
    exact hstep.le
  have hcobdd : atTop.IsCoboundedUnder (· ≤ ·)
      (fun t : ℝ ↦ (1 / t) * Real.log (i t.toNNReal)) := by
    refine isCoboundedUnder_le_of_eventually_le atTop (x := c_lo - 1) ?_
    have hM_ev : ∀ᶠ t : ℝ in atTop, |(1 / t) * M t.toNNReal| < 1 / 2 := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hM_lim (1 / 2) (by norm_num)
      refine eventually_atTop.mpr ⟨N, fun t ht ↦ ?_⟩
      simpa [Real.dist_eq] using hN t ht
    filter_upwards [eventually_ge_atTop (max T₁ (2 * (|C₀_lo| + 1))), hM_ev] with t ht hMt
    have ht_T₁ : T₁ ≤ t := (le_max_left _ _).trans ht
    have ht_pos : 0 < t := lt_of_lt_of_le hT₁_pos ht_T₁
    have hlog := hdecomp t.toNNReal
    rw [Real.coe_toNNReal t ht_pos.le] at hlog
    have hsplit : ∫ s in Set.Ioc 0 t, l s =
        (∫ s in Set.Ioc 0 T₁, l s) + (∫ s in Set.Ioc T₁ t, l s) := by
      have hunion : Set.Ioc 0 T₁ ∪ Set.Ioc T₁ t = Set.Ioc 0 t :=
        Set.Ioc_union_Ioc_eq_Ioc hT₁_pos.le ht_T₁
      rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hl_int T₁ hT₁_pos.le)
        ((hl_int t ht_pos.le).mono_set (Set.Ioc_subset_Ioc_left hT₁_pos.le))]
    have hint_ge : (t - T₁) * c_lo ≤ ∫ s in Set.Ioc T₁ t, l s := by
      have hconst : ∫ _ in Set.Ioc T₁ t, c_lo = (t - T₁) * c_lo := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht_T₁]
      rw [← hconst]
      refine setIntegral_mono_on
        (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
        ((hl_int t ht_pos.le).mono_set (Set.Ioc_subset_Ioc_left hT₁_pos.le))
        measurableSet_Ioc fun s hs ↦ hl_ge s (lt_of_le_of_lt (le_max_left T₀ 1) hs.1)
    have hM_bound : -(1 / 2) < (1 / t) * M t.toNNReal := (abs_lt.mp hMt).1
    have hC₀_bound : -(1 / 2) ≤ (1 / t) * C₀_lo := by
      have h1 : -(|C₀_lo| + 1) ≤ C₀_lo := by linarith [neg_abs_le C₀_lo]
      have h2 : 2 * (|C₀_lo| + 1) ≤ t := (le_max_right _ _).trans ht
      have h3 : (|C₀_lo| + 1) / t ≤ 1 / 2 := by
        rw [div_le_iff₀ ht_pos]; linarith
      calc
        -(1 / 2) ≤ -((|C₀_lo| + 1) / t) := neg_le_neg h3
        _ = (-(|C₀_lo| + 1)) / t := by ring
        _ ≤ C₀_lo / t := div_le_div_of_nonneg_right h1 ht_pos.le
        _ = (1 / t) * C₀_lo := (one_div_mul_eq_div t C₀_lo).symm
    have hlog_ge : C₀_lo + t * c_lo + M t.toNNReal ≤ Real.log (i t.toNNReal) := by
      calc
        C₀_lo + t * c_lo + M t.toNNReal
          = Real.log (i 0) + (∫ s in Set.Ioc 0 T₁, l s) + (t - T₁) * c_lo + M t.toNNReal := by
              dsimp [C₀_lo]; ring
        _ ≤ Real.log (i 0) + (∫ s in Set.Ioc 0 T₁, l s) + (∫ s in Set.Ioc T₁ t, l s) +
              M t.toNNReal := by linarith [hint_ge]
        _ = Real.log (i t.toNNReal) := by linarith [hlog, hsplit]
    have hlin : (1 / t) * C₀_lo + c_lo + (1 / t) * M t.toNNReal =
        (1 / t) * (C₀_lo + t * c_lo + M t.toNNReal) := by
      field_simp
    calc
      c_lo - 1 ≤ -(1 / 2) + c_lo + -(1 / 2) := by linarith
      _ ≤ (1 / t) * C₀_lo + c_lo + (1 / t) * M t.toNNReal := by linarith
      _ = (1 / t) * (C₀_lo + t * c_lo + M t.toNNReal) := hlin
      _ ≤ (1 / t) * Real.log (i t.toNNReal) :=
          mul_le_mul_of_nonneg_left hlog_ge (one_div_nonneg.mpr ht_pos.le)
  have hlimsup_le : limsup (fun t : ℝ ↦ (1 / t) * Real.log (i t.toNNReal)) atTop ≤ c := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    exact lt_of_le_of_lt
      (limsup_le_of_le hcobdd (hev_upper (c + ε / 2) (by linarith))) (by linarith)
  exact ⟨hlimsup_le, isBoundedUnder_of_eventually_le (hev_upper (c + 1) (by linarith))⟩

private lemma limsup_log_R_le_of_limsup_log_I_le {μ γ R₀ m : ℝ}
    (hγ : 0 < γ) (hR₀ : 0 < R₀) {i r : ℝ≥0 → ℝ}
    (hi_cont : Continuous i) (hi_pos : ∀ t : ℝ≥0, 0 < i t) (hr_pos : ∀ t : ℝ≥0, 0 < r t)
    (hr_ode : ∀ t : ℝ≥0, Real.exp (μ * (t : ℝ)) * r t =
      R₀ + γ * ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), Real.exp (μ * s) * i s.toNNReal)
    (hi_lim : limsup (fun t : ℝ ↦ (1 / t) * Real.log (i t.toNNReal)) atTop ≤ -m)
    (hi_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun t : ℝ ↦ (1 / t) * Real.log (i t.toNNReal))) :
    limsup (fun t : ℝ ↦ (1 / t) * Real.log (r t.toNNReal)) atTop ≤ max (-m) (-μ) ∧
      atTop.IsBoundedUnder (· ≤ ·) (fun t : ℝ ↦ (1 / t) * Real.log (r t.toNNReal)) := by
  have hint_cont : Continuous (fun s : ℝ ↦ Real.exp (μ * s) * i s.toNNReal) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hi_cont.comp continuous_real_toNNReal)
  have hcobdd : atTop.IsCoboundedUnder (· ≤ ·)
      (fun t : ℝ ↦ (1 / t) * Real.log (r t.toNNReal)) := by
    refine isCoboundedUnder_le_of_eventually_le atTop (x := -|Real.log R₀| - μ) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hode_t := hr_ode t.toNNReal
    rw [Real.coe_toNNReal t ht_pos.le] at hode_t
    have hint_nn : 0 ≤ ∫ s in Set.Ioc 0 t, Real.exp (μ * s) * i s.toNNReal :=
      setIntegral_nonneg measurableSet_Ioc fun s _ ↦
        mul_nonneg (Real.exp_pos _).le (hi_pos _).le
    have hr_ge : R₀ * Real.exp (-μ * t) ≤ r t.toNNReal := by
      have hexp_mul : Real.exp (-μ * t) * Real.exp (μ * t) = 1 := by
        rw [← Real.exp_add]; simp
      calc
        R₀ * Real.exp (-μ * t) = Real.exp (-μ * t) * R₀ := by ring
        _ ≤ Real.exp (-μ * t) * (Real.exp (μ * t) * r t.toNNReal) :=
            mul_le_mul_of_nonneg_left (by nlinarith [hode_t, hint_nn, hγ]) (Real.exp_pos _).le
        _ = r t.toNNReal := by rw [← mul_assoc, hexp_mul, one_mul]
    have hlog_ge : Real.log R₀ - μ * t ≤ Real.log (r t.toNNReal) := by
      calc
        Real.log R₀ - μ * t = Real.log (R₀ * Real.exp (-μ * t)) := by
          rw [Real.log_mul hR₀.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
        _ ≤ Real.log (r t.toNNReal) :=
          Real.log_le_log (mul_pos hR₀ (Real.exp_pos _)) hr_ge
    have h1 : -|Real.log R₀| ≤ Real.log R₀ := neg_abs_le _
    have h2 : -|Real.log R₀| ≤ (1 / t) * Real.log R₀ := by
      have hdiv : -(|Real.log R₀| / t) ≥ -|Real.log R₀| := by
        have : |Real.log R₀| / t ≤ |Real.log R₀| :=
          div_le_self (abs_nonneg _) ht1
        linarith
      calc
        -|Real.log R₀| ≤ -(|Real.log R₀| / t) := hdiv
        _ = (1 / t) * (-|Real.log R₀|) := by ring
        _ ≤ (1 / t) * Real.log R₀ := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr ht_pos.le)
    calc
      -|Real.log R₀| - μ ≤ (1 / t) * Real.log R₀ - μ := by linarith
      _ = (1 / t) * (Real.log R₀ - μ * t) := by field_simp
      _ ≤ (1 / t) * Real.log (r t.toNNReal) :=
          mul_le_mul_of_nonneg_left hlog_ge (one_div_nonneg.mpr ht_pos.le)
  have hev_upper : ∀ L : ℝ, max (-m) (-μ) < L →
      ∀ᶠ t : ℝ in atTop, (1 / t) * Real.log (r t.toNNReal) ≤ L := by
    intro L hL
    have hmL : -m < L := lt_of_le_of_lt (le_max_left _ _) hL
    have hμL : -μ < L := lt_of_le_of_lt (le_max_right _ _) hL
    let δ₀ : ℝ := (L - (-m)) / 2
    have hδ₀ : 0 < δ₀ := half_pos (sub_pos.mpr hmL)
    let δ : ℝ := if -m + δ₀ = -μ then δ₀ / 2 else δ₀
    have hδ : 0 < δ := by dsimp [δ, δ₀]; split_ifs <;> linarith
    have hmδ_lt : -m + δ < L := by dsimp [δ, δ₀]; split_ifs <;> linarith
    have hmδ_ne : -m + δ + μ ≠ 0 := by
      dsimp [δ]; split_ifs with h
      · intro heq; linarith
      · intro heq; apply h; linarith
    have hi_ev : ∀ᶠ t : ℝ in atTop, (1 / t) * Real.log (i t.toNNReal) < -m + δ :=
      eventually_lt_of_limsup_lt (lt_of_le_of_lt hi_lim (by linarith)) hi_bdd
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℝ)).and hi_ev)
    have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one (hT₀ T₀ le_rfl).1
    have hi_exp : ∀ s : ℝ, T₀ ≤ s → i s.toNNReal ≤ Real.exp ((-m + δ) * s) := by
      intro s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hT₀_pos hs
      have hlog_lt := (hT₀ s hs).2
      have hlog_le : Real.log (i s.toNNReal) ≤ (-m + δ) * s := by
        have : s * ((1 / s) * Real.log (i s.toNNReal)) ≤ s * (-m + δ) :=
          mul_le_mul_of_nonneg_left hlog_lt.le hs_pos.le
        have hcancel : s * ((1 / s) * Real.log (i s.toNNReal)) = Real.log (i s.toNNReal) := by
          field_simp
        linarith
      exact (Real.log_le_iff_le_exp (hi_pos _)).mp hlog_le
    let Mexp : ℝ := max (-m + δ) (-μ)
    have hMexp_lt : Mexp < L := max_lt hmδ_lt hμL
    let K₀ : ℝ := ∫ s in Set.Ioc 0 T₀, Real.exp (μ * s) * i s.toNNReal
    let C₁ : ℝ := |R₀| + γ * |K₀| + γ * Real.exp ((-m + δ + μ) * T₀) / |-m + δ + μ|
    let C₂ : ℝ := γ / |-m + δ + μ|
    have hC12_pos : 0 < C₁ + C₂ + 1 := by
      have : 0 ≤ C₁ := by positivity
      have : 0 ≤ C₂ := by positivity
      linarith
    let eps_c : ℝ := (L - Mexp) / 2
    have heps_c : 0 < eps_c := half_pos (sub_pos.mpr hMexp_lt)
    filter_upwards [eventually_ge_atTop (max T₀ (|Real.log (C₁ + C₂ + 1)| / eps_c))] with t ht
    have ht_T₀ : T₀ ≤ t := (le_max_left _ _).trans ht
    have ht_pos : 0 < t := lt_of_lt_of_le hT₀_pos ht_T₀
    have hsplit : ∫ s in Set.Ioc 0 t, Real.exp (μ * s) * i s.toNNReal =
        K₀ + ∫ s in Set.Ioc T₀ t, Real.exp (μ * s) * i s.toNNReal := by
      have hunion : Set.Ioc 0 T₀ ∪ Set.Ioc T₀ t = Set.Ioc 0 t :=
        Set.Ioc_union_Ioc_eq_Ioc hT₀_pos.le ht_T₀
      rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (hint_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)]
    have hint_tail : ∫ s in Set.Ioc T₀ t, Real.exp (μ * s) * i s.toNNReal ≤
        (Real.exp ((-m + δ + μ) * t) - Real.exp ((-m + δ + μ) * T₀)) / (-m + δ + μ) := by
      rw [← integral_exp_mul_Ioc hmδ_ne ht_T₀]
      have hcont2 : Continuous (fun s : ℝ ↦ Real.exp ((-m + δ + μ) * s)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      refine setIntegral_mono_on
        (hint_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (hcont2.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        measurableSet_Ioc fun s hs ↦ ?_
      calc
        Real.exp (μ * s) * i s.toNNReal
          ≤ Real.exp (μ * s) * Real.exp ((-m + δ) * s) :=
            mul_le_mul_of_nonneg_left (hi_exp s hs.1.le) (Real.exp_pos _).le
        _ = Real.exp ((-m + δ + μ) * s) := by
            rw [← Real.exp_add]; congr 1; ring
    have hode_t := hr_ode t.toNNReal
    rw [Real.coe_toNNReal t ht_pos.le] at hode_t
    have hfrac_le :
        (Real.exp ((-m + δ + μ) * t) - Real.exp ((-m + δ + μ) * T₀)) / (-m + δ + μ) ≤
          (Real.exp ((-m + δ + μ) * t) + Real.exp ((-m + δ + μ) * T₀)) / |-m + δ + μ| := by
      have hnum_le : |Real.exp ((-m + δ + μ) * t) - Real.exp ((-m + δ + μ) * T₀)| ≤
          Real.exp ((-m + δ + μ) * t) + Real.exp ((-m + δ + μ) * T₀) := by
        calc
          |Real.exp ((-m + δ + μ) * t) - Real.exp ((-m + δ + μ) * T₀)|
            ≤ |Real.exp ((-m + δ + μ) * t)| + |Real.exp ((-m + δ + μ) * T₀)| := abs_sub _ _
          _ = Real.exp ((-m + δ + μ) * t) + Real.exp ((-m + δ + μ) * T₀) := by
            rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      calc
        (Real.exp ((-m + δ + μ) * t) - Real.exp ((-m + δ + μ) * T₀)) / (-m + δ + μ)
          ≤ |(Real.exp ((-m + δ + μ) * t) - Real.exp ((-m + δ + μ) * T₀)) / (-m + δ + μ)| :=
            le_abs_self _
        _ = |Real.exp ((-m + δ + μ) * t) - Real.exp ((-m + δ + μ) * T₀)| / |-m + δ + μ| :=
            abs_div _ _
        _ ≤ (Real.exp ((-m + δ + μ) * t) + Real.exp ((-m + δ + μ) * T₀)) / |-m + δ + μ| :=
            div_le_div_of_nonneg_right hnum_le (abs_nonneg _)
    have hrt_le : r t.toNNReal ≤ (C₁ + C₂ + 1) * Real.exp (Mexp * t) := by
      have hexp_mul_1 : Real.exp (-μ * t) * Real.exp (μ * t) = 1 := by
        rw [← Real.exp_add]; simp
      have hexp_mul_2 :
          Real.exp (-μ * t) * Real.exp ((-m + δ + μ) * t) = Real.exp ((-m + δ) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have h1 : Real.exp (μ * t) * r t.toNNReal ≤
          C₁ + C₂ * Real.exp ((-m + δ + μ) * t) := by
        have hR0 : R₀ ≤ |R₀| := le_abs_self R₀
        have hK0 : γ * K₀ ≤ γ * |K₀| := mul_le_mul_of_nonneg_left (le_abs_self K₀) hγ.le
        have hstep1 : R₀ + γ * (K₀ +
            (Real.exp ((-m + δ + μ) * t) + Real.exp ((-m + δ + μ) * T₀)) / |-m + δ + μ|) ≤
            C₁ + C₂ * Real.exp ((-m + δ + μ) * t) := by
          have hrew : R₀ + γ * (K₀ +
              (Real.exp ((-m + δ + μ) * t) + Real.exp ((-m + δ + μ) * T₀)) / |-m + δ + μ|) =
              R₀ + γ * K₀ + γ * Real.exp ((-m + δ + μ) * T₀) / |-m + δ + μ| +
              (γ / |-m + δ + μ|) * Real.exp ((-m + δ + μ) * t) := by ring
          rw [hrew]
          change R₀ + γ * K₀ + γ * Real.exp ((-m + δ + μ) * T₀) / |-m + δ + μ| +
              (γ / |-m + δ + μ|) * Real.exp ((-m + δ + μ) * t) ≤
              (|R₀| + γ * |K₀| + γ * Real.exp ((-m + δ + μ) * T₀) / |-m + δ + μ|) +
              (γ / |-m + δ + μ|) * Real.exp ((-m + δ + μ) * t)
          linarith
        have hstep2 : Real.exp (μ * t) * r t.toNNReal ≤
            R₀ + γ * (K₀ +
              (Real.exp ((-m + δ + μ) * t) + Real.exp ((-m + δ + μ) * T₀)) / |-m + δ + μ|) := by
          nlinarith [hode_t, hsplit, hint_tail, hfrac_le, hγ]
        linarith
      have h2 : r t.toNNReal ≤ C₁ * Real.exp (-μ * t) + C₂ * Real.exp ((-m + δ) * t) := by
        calc
          r t.toNNReal = Real.exp (-μ * t) * (Real.exp (μ * t) * r t.toNNReal) := by
            rw [← mul_assoc, hexp_mul_1, one_mul]
          _ ≤ Real.exp (-μ * t) * (C₁ + C₂ * Real.exp ((-m + δ + μ) * t)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = C₁ * Real.exp (-μ * t) + C₂ * (Real.exp (-μ * t) * Real.exp ((-m + δ + μ) * t)) := by
            ring
          _ = C₁ * Real.exp (-μ * t) + C₂ * Real.exp ((-m + δ) * t) := by rw [hexp_mul_2]
      have hM1 : Real.exp (-μ * t) ≤ Real.exp (Mexp * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) ht_pos.le)
      have hM2 : Real.exp ((-m + δ) * t) ≤ Real.exp (Mexp * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) ht_pos.le)
      have hC1_nn : 0 ≤ C₁ := by positivity
      have hC2_nn : 0 ≤ C₂ := by positivity
      nlinarith [Real.exp_pos (Mexp * t)]
    have hlog_r : Real.log (r t.toNNReal) ≤ Real.log (C₁ + C₂ + 1) + Mexp * t := by
      calc
        Real.log (r t.toNNReal) ≤ Real.log ((C₁ + C₂ + 1) * Real.exp (Mexp * t)) :=
          Real.log_le_log (hr_pos _) hrt_le
        _ = Real.log (C₁ + C₂ + 1) + Real.log (Real.exp (Mexp * t)) :=
          Real.log_mul hC12_pos.ne' (Real.exp_pos _).ne'
        _ = Real.log (C₁ + C₂ + 1) + Mexp * t := by rw [Real.log_exp]
    have hlog_c_bound : (1 / t) * Real.log (C₁ + C₂ + 1) ≤ eps_c := by
      have h1 : Real.log (C₁ + C₂ + 1) ≤ |Real.log (C₁ + C₂ + 1)| := le_abs_self _
      have h2 : |Real.log (C₁ + C₂ + 1)| / eps_c ≤ t := (le_max_right _ _).trans ht
      have h3 : |Real.log (C₁ + C₂ + 1)| / t ≤ eps_c := by
        rw [div_le_iff₀ ht_pos]
        have h4 : |Real.log (C₁ + C₂ + 1)| ≤ t * eps_c := (div_le_iff₀ heps_c).mp h2
        linarith
      calc
        (1 / t) * Real.log (C₁ + C₂ + 1) = Real.log (C₁ + C₂ + 1) / t := one_div_mul_eq_div _ _
        _ ≤ |Real.log (C₁ + C₂ + 1)| / t := div_le_div_of_nonneg_right h1 ht_pos.le
        _ ≤ eps_c := h3
    have hstep : (1 / t) * Real.log (r t.toNNReal) < L := by
      have hsum_lt : (1 / t) * Real.log (C₁ + C₂ + 1) + Mexp < L := by
        dsimp [eps_c] at hlog_c_bound
        linarith
      calc
        (1 / t) * Real.log (r t.toNNReal)
          ≤ (1 / t) * (Real.log (C₁ + C₂ + 1) + Mexp * t) :=
            mul_le_mul_of_nonneg_left hlog_r (one_div_nonneg.mpr ht_pos.le)
        _ = (1 / t) * Real.log (C₁ + C₂ + 1) + Mexp := by field_simp
        _ < L := hsum_lt
    exact hstep.le
  have hlimsup_le :
      limsup (fun t : ℝ ↦ (1 / t) * Real.log (r t.toNNReal)) atTop ≤ max (-m) (-μ) := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    exact lt_of_le_of_lt (limsup_le_of_le hcobdd (hev_upper (max (-m) (-μ) + ε / 2) (by linarith)))
      (by linarith)
  exact ⟨hlimsup_le, isBoundedUnder_of_eventually_le (hev_upper (max (-m) (-μ) + 1) (by linarith))⟩

private lemma limsup_log_deficit_le_of_limsup_log_IR_le {μ c₀ m : ℝ}
    (hc₀ : 0 < c₀) {i r q : ℝ≥0 → ℝ}
    (hi_pos : ∀ t : ℝ≥0, 0 < i t) (hr_pos : ∀ t : ℝ≥0, 0 < r t)
    (hq_eq : ∀ t : ℝ≥0, q t = i t + r t + c₀ * Real.exp (-μ * (t : ℝ)))
    (hi_lim : limsup (fun t : ℝ ↦ (1 / t) * Real.log (i t.toNNReal)) atTop ≤ -m)
    (hi_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun t : ℝ ↦ (1 / t) * Real.log (i t.toNNReal)))
    (hr_lim : limsup (fun t : ℝ ↦ (1 / t) * Real.log (r t.toNNReal)) atTop ≤ max (-m) (-μ))
    (hr_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun t : ℝ ↦ (1 / t) * Real.log (r t.toNNReal))) :
    limsup (fun t : ℝ ↦ (1 / t) * Real.log (q t.toNNReal)) atTop ≤ max (-m) (-μ) := by
  have hcobdd : atTop.IsCoboundedUnder (· ≤ ·)
      (fun t : ℝ ↦ (1 / t) * Real.log (q t.toNNReal)) := by
    refine isCoboundedUnder_le_of_eventually_le atTop (x := -|Real.log c₀| - μ) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hq_ge : c₀ * Real.exp (-μ * t) ≤ q t.toNNReal := by
      rw [hq_eq, Real.coe_toNNReal t ht_pos.le]
      linarith [hi_pos t.toNNReal, hr_pos t.toNNReal]
    have hlog_ge : Real.log c₀ - μ * t ≤ Real.log (q t.toNNReal) := by
      calc
        Real.log c₀ - μ * t = Real.log (c₀ * Real.exp (-μ * t)) := by
          rw [Real.log_mul hc₀.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
        _ ≤ Real.log (q t.toNNReal) :=
          Real.log_le_log (mul_pos hc₀ (Real.exp_pos _)) hq_ge
    have h1 : -|Real.log c₀| ≤ Real.log c₀ := neg_abs_le _
    have h2 : -|Real.log c₀| ≤ (1 / t) * Real.log c₀ := by
      have hdiv : -(|Real.log c₀| / t) ≥ -|Real.log c₀| := by
        have : |Real.log c₀| / t ≤ |Real.log c₀| := div_le_self (abs_nonneg _) ht1
        linarith
      calc
        -|Real.log c₀| ≤ -(|Real.log c₀| / t) := hdiv
        _ = (1 / t) * (-|Real.log c₀|) := by ring
        _ ≤ (1 / t) * Real.log c₀ := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr ht_pos.le)
    calc
      -|Real.log c₀| - μ ≤ (1 / t) * Real.log c₀ - μ := by linarith
      _ = (1 / t) * (Real.log c₀ - μ * t) := by field_simp
      _ ≤ (1 / t) * Real.log (q t.toNNReal) :=
          mul_le_mul_of_nonneg_left hlog_ge (one_div_nonneg.mpr ht_pos.le)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let L : ℝ := max (-m) (-μ) + ε / 2
  have hL : max (-m) (-μ) < L := by dsimp [L]; linarith
  have hstep_lim : limsup (fun t : ℝ ↦ (1 / t) * Real.log (q t.toNNReal)) atTop ≤ L := by
    refine limsup_le_of_le hcobdd ?_
    let Mexp : ℝ := (max (-m) (-μ) + L) / 2
    have hM_gt : max (-m) (-μ) < Mexp := by dsimp [Mexp]; linarith
    have hM_lt : Mexp < L := by dsimp [Mexp]; linarith
    have hi_ev : ∀ᶠ t : ℝ in atTop, (1 / t) * Real.log (i t.toNNReal) < Mexp :=
      eventually_lt_of_limsup_lt (lt_of_le_of_lt hi_lim (lt_of_le_of_lt (le_max_left _ _) hM_gt))
        hi_bdd
    have hr_ev : ∀ᶠ t : ℝ in atTop, (1 / t) * Real.log (r t.toNNReal) < Mexp :=
      eventually_lt_of_limsup_lt (lt_of_le_of_lt hr_lim hM_gt) hr_bdd
    let eps_c : ℝ := (L - Mexp) / 2
    have heps_c : 0 < eps_c := half_pos (sub_pos.mpr hM_lt)
    filter_upwards [eventually_ge_atTop (max 1 (|Real.log (2 + c₀)| / eps_c)), hi_ev, hr_ev]
      with t ht hit hrt
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hi_le : i t.toNNReal ≤ Real.exp (Mexp * t) := by
      have hlog : Real.log (i t.toNNReal) ≤ Mexp * t := by
        have : t * ((1 / t) * Real.log (i t.toNNReal)) ≤ t * Mexp :=
          mul_le_mul_of_nonneg_left hit.le ht_pos.le
        have hcancel : t * ((1 / t) * Real.log (i t.toNNReal)) = Real.log (i t.toNNReal) := by
          field_simp
        linarith
      exact (Real.log_le_iff_le_exp (hi_pos _)).mp hlog
    have hr_le : r t.toNNReal ≤ Real.exp (Mexp * t) := by
      have hlog : Real.log (r t.toNNReal) ≤ Mexp * t := by
        have : t * ((1 / t) * Real.log (r t.toNNReal)) ≤ t * Mexp :=
          mul_le_mul_of_nonneg_left hrt.le ht_pos.le
        have hcancel : t * ((1 / t) * Real.log (r t.toNNReal)) = Real.log (r t.toNNReal) := by
          field_simp
        linarith
      exact (Real.log_le_iff_le_exp (hr_pos _)).mp hlog
    have hq_pos : 0 < q t.toNNReal := by
      rw [hq_eq]
      have := hi_pos t.toNNReal
      have := hr_pos t.toNNReal
      have := mul_pos hc₀ (Real.exp_pos (-μ * (t.toNNReal : ℝ)))
      linarith
    have hq_le : q t.toNNReal ≤ (2 + c₀) * Real.exp (Mexp * t) := by
      rw [hq_eq, Real.coe_toNNReal t ht_pos.le]
      have hexp_le : Real.exp (-μ * t) ≤ Real.exp (Mexp * t) :=
        Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right ((le_max_right (-m) (-μ)).trans hM_gt.le) ht_pos.le)
      nlinarith [hc₀]
    have hlog_q : Real.log (q t.toNNReal) ≤ Real.log (2 + c₀) + Mexp * t := by
      calc
        Real.log (q t.toNNReal) ≤ Real.log ((2 + c₀) * Real.exp (Mexp * t)) :=
          Real.log_le_log hq_pos hq_le
        _ = Real.log (2 + c₀) + Mexp * t := by
          rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
    have hlog_c_bound : (1 / t) * Real.log (2 + c₀) ≤ eps_c := by
      have h1 : Real.log (2 + c₀) ≤ |Real.log (2 + c₀)| := le_abs_self _
      have h2 : |Real.log (2 + c₀)| / eps_c ≤ t := (le_max_right _ _).trans ht
      have h3 : |Real.log (2 + c₀)| / t ≤ eps_c := by
        rw [div_le_iff₀ ht_pos]
        have h4 : |Real.log (2 + c₀)| ≤ t * eps_c := (div_le_iff₀ heps_c).mp h2
        linarith
      calc
        (1 / t) * Real.log (2 + c₀) = Real.log (2 + c₀) / t := one_div_mul_eq_div _ _
        _ ≤ |Real.log (2 + c₀)| / t := div_le_div_of_nonneg_right h1 ht_pos.le
        _ ≤ eps_c := h3
    have hstep : (1 / t) * Real.log (q t.toNNReal) < L := by
      have hsum_lt : (1 / t) * Real.log (2 + c₀) + Mexp < L := by
        dsimp [eps_c] at hlog_c_bound
        linarith
      calc
        (1 / t) * Real.log (q t.toNNReal)
          ≤ (1 / t) * (Real.log (2 + c₀) + Mexp * t) :=
            mul_le_mul_of_nonneg_left hlog_q (one_div_nonneg.mpr ht_pos.le)
        _ = (1 / t) * Real.log (2 + c₀) + Mexp := by field_simp
        _ < L := hsum_lt
    exact hstep.le
  exact lt_of_le_of_lt hstep_lim (by dsimp [L]; linarith)

private lemma driftLogI_ge_of_le (p : StochasticSIRParams) {B s i : ℝ}
    (hB : 0 < B) (hs0 : 0 < s) (hi0 : 0 < i) (hsB : s ≤ B) :
    -(1 / 2) * p.σ ^ 2 * B ^ 2 - p.μ - p.γ ≤ p.driftLogI s i := by
  rw [p.driftLogI_eq_quadG, p.quadG_apply]
  have hexp : Real.exp (-p.α * i) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [p.hα, hi0])
  have hx_nn : 0 ≤ Real.exp (-p.α * i) * s := mul_nonneg (Real.exp_pos _).le hs0.le
  have hx_le : Real.exp (-p.α * i) * s ≤ B := by
    nlinarith [Real.exp_pos (-p.α * i)]
  have hsq : (Real.exp (-p.α * i) * s) ^ 2 ≤ B ^ 2 := by
    nlinarith
  have hσ2 : 0 ≤ (1 / 2) * p.σ ^ 2 := by have := sq_nonneg p.σ; linarith
  nlinarith [p.hβ]

private lemma pathwise_S_le_of_totalPopulation_eq {p : StochasticSIRParams}
    {S₀ I₀ R₀ : ℝ} {S I R : ℝ≥0 → ℝ}
    (hpos : ∀ t : ℝ≥0, (S t, I t, R t) ∈ positiveOctant)
    (htot : ∀ t : ℝ≥0, S t + I t + R t =
      p.Λ / p.μ + (S₀ + I₀ + R₀ - p.Λ / p.μ) * Real.exp (-p.μ * (t : ℝ)))
    (t : ℝ≥0) : S t ≤ max (S₀ + I₀ + R₀) (p.Λ / p.μ) + 1 := by
  have ⟨_, hIt, hRt⟩ := hpos t
  have hNt := htot t
  have hexp_le : (S₀ + I₀ + R₀ - p.Λ / p.μ) * Real.exp (-p.μ * (t : ℝ)) ≤
      max (S₀ + I₀ + R₀ - p.Λ / p.μ) 0 := by
    rcases le_total (S₀ + I₀ + R₀ - p.Λ / p.μ) 0 with hle | hge
    · exact (mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos _).le).trans (le_max_right _ _)
    · have hneg_prod : -p.μ * (t : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.hμ.le) t.2
      have hexp1 : Real.exp (-p.μ * (t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr hneg_prod
      exact (show (S₀ + I₀ + R₀ - p.Λ / p.μ) * Real.exp (-p.μ * (t : ℝ)) ≤
        S₀ + I₀ + R₀ - p.Λ / p.μ by nlinarith).trans (le_max_left _ _)
  have hmax1 :
      p.Λ / p.μ + max (S₀ + I₀ + R₀ - p.Λ / p.μ) 0 ≤ max (S₀ + I₀ + R₀) (p.Λ / p.μ) := by
    rcases le_total (S₀ + I₀ + R₀ - p.Λ / p.μ) 0 with hle | hge
    · rw [max_eq_right hle]; linarith [le_max_right (S₀ + I₀ + R₀) (p.Λ / p.μ)]
    · rw [max_eq_left hge]; linarith [le_max_left (S₀ + I₀ + R₀) (p.Λ / p.μ)]
  linarith

private lemma pathwise_R_and_deficit_limsup {p : StochasticSIRParams}
    {S₀ I₀ R₀ m : ℝ} (h0 : (S₀, I₀, R₀) ∈ p.invariantSimplex)
    {S I R : ℝ≥0 → ℝ} (hpos : ∀ t : ℝ≥0, (S t, I t, R t) ∈ positiveOctant) (hcI : Continuous I)
    (htot : ∀ t : ℝ≥0, S t + I t + R t =
      p.Λ / p.μ + (S₀ + I₀ + R₀ - p.Λ / p.μ) * Real.exp (-p.μ * (t : ℝ)))
    (hrode : ∀ t : ℝ≥0, Real.exp (p.μ * (t : ℝ)) * R t =
      R₀ + p.γ * ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), Real.exp (p.μ * s) * I s.toNNReal)
    (hI_lim : limsup (fun t : ℝ ↦ (1 / t) * Real.log (I t.toNNReal)) atTop ≤ -m)
    (hI_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun t : ℝ ↦ (1 / t) * Real.log (I t.toNNReal))) :
    limsup (fun t : ℝ ↦ (1 / t) * Real.log (R t.toNNReal)) atTop ≤ max (-m) (-p.μ) ∧
    limsup (fun t : ℝ ↦ (1 / t) * Real.log (p.Λ / p.μ - S t.toNNReal)) atTop ≤ max (-m) (-p.μ) := by
  rw [p.mem_invariantSimplex_iff] at h0
  have hR_both : limsup (fun t : ℝ ↦ (1 / t) * Real.log (R t.toNNReal)) atTop ≤ max (-m) (-p.μ) ∧
      atTop.IsBoundedUnder (· ≤ ·) (fun t : ℝ ↦ (1 / t) * Real.log (R t.toNNReal)) :=
    limsup_log_R_le_of_limsup_log_I_le p.hγ h0.1.2.2 hcI
      (fun t ↦ (hpos t).2.1) (fun t ↦ (hpos t).2.2) hrode hI_lim hI_bdd
  have hQ_lim : limsup (fun t : ℝ ↦ (1 / t) * Real.log (p.Λ / p.μ - S t.toNNReal)) atTop ≤
      max (-m) (-p.μ) :=
    limsup_log_deficit_le_of_limsup_log_IR_le (μ := p.μ) (q := fun t ↦ p.Λ / p.μ - S t)
      (sub_pos.mpr h0.2) (fun t ↦ (hpos t).2.1) (fun t ↦ (hpos t).2.2) (fun t ↦ by
        have h1 := htot t
        calc
          p.Λ / p.μ - S t
            = (S t + I t + R t - (S₀ + I₀ + R₀ - p.Λ / p.μ) * Real.exp (-p.μ * (t : ℝ))) -
                S t := by rw [h1]; ring
          _ = I t + R t + (p.Λ / p.μ - (S₀ + I₀ + R₀)) * Real.exp (-p.μ * (t : ℝ)) := by ring)
      hI_lim hI_bdd hR_both.1 hR_both.2
  exact ⟨hR_both.1, hQ_lim⟩

private lemma pathwise_large_noise_I_bound {p : StochasticSIRParams}
    {M : ℝ≥0 → ℝ} {S I : ℝ≥0 → ℝ} {I₀ K_S : ℝ}
    (hKS : 0 < K_S) (hcS : Continuous S) (hcI : Continuous I)
    (hpos : ∀ t : ℝ≥0, 0 < S t ∧ 0 < I t) (hS_le : ∀ t : ℝ≥0, S t ≤ K_S)
    (hito : ∀ t : ℝ≥0, Real.log (I t) = Real.log I₀ +
      (∫ s in Set.Ioc (0 : ℝ) (t : ℝ), p.driftLogI (S s.toNNReal) (I s.toNNReal)) + M t)
    (hM_lim : Tendsto (fun t : ℝ ↦ (1 / t) * M t.toNNReal) atTop (𝓝 0)) (hI0 : I 0 = I₀) :
    limsup (fun t : ℝ ↦ (1 / t) * Real.log (I t.toNNReal)) atTop ≤
      p.β ^ 2 / (2 * p.σ ^ 2) - p.μ - p.γ ∧
    atTop.IsBoundedUnder (· ≤ ·) (fun t : ℝ ↦ (1 / t) * Real.log (I t.toNNReal)) :=
  limsup_log_I_le_of_drift_le (T₀ := 0) (i := I)
    (c := p.β ^ 2 / (2 * p.σ ^ 2) - p.μ - p.γ)
    (c_lo := -(1 / 2) * p.σ ^ 2 * K_S ^ 2 - p.μ - p.γ) (M := M)
    (fun t ↦ by rw [hI0]; exact hito t) hM_lim
    (fun t _ ↦ ((continuous_driftLogI_comp p hcS hcI).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self)
    (fun _ _ ↦ by rw [p.driftLogI_eq_quadG]; exact p.quadG_le_global_max _)
    (fun s _ ↦ driftLogI_ge_of_le p hKS (hpos s.toNNReal).1 (hpos s.toNNReal).2 (hS_le s.toNNReal))

end ExtinctionPathwise

namespace IsStochasticSIRSolution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {p : StochasticSIRParams}
  {S₀ I₀ R₀ : ℝ} {S I R : ℝ≥0 → Ω → ℝ}

private lemma ae_extinction_invariantSimplex_of_drift_le
    (sol : IsStochasticSIRSolution ℱ B P p S₀ I₀ R₀ S I R)
    (h0 : (S₀, I₀, R₀) ∈ p.invariantSimplex)
    (hpos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S t ω, I t ω, R t ω) ∈ positiveOctant)
    {c : ℝ}
    (hdrift : ∀ s i r : ℝ, (s, i, r) ∈ p.invariantSimplex → p.driftLogI s i ≤ c) :
    ∀ᵐ ω ∂P,
      limsup (fun t : ℝ ↦ (1 / t) * Real.log (I t.toNNReal ω)) atTop ≤ c ∧
      limsup (fun t : ℝ ↦ (1 / t) * Real.log (R t.toNNReal ω)) atTop ≤ max c (-p.μ) ∧
      limsup (fun t : ℝ ↦ (1 / t) * Real.log (p.Λ / p.μ - S t.toNNReal ω)) atTop ≤
        max c (-p.μ) := by
  have hinv := sol.ae_mem_invariantSimplex_of_ae_pos h0 hpos
  have hito := sol.ae_ito_log_I (hpos.mono fun ω hω t ↦ (hω t).2.1)
  have hslln := sol.ae_tendsto_martingale_log_I_zero hpos
  have htot := sol.ae_totalPopulation_eq
  have hrode := sol.ae_recovered_ode_eq
  have hinit := sol.1
  have hcS := sol.2.1.ae_continuous_X
  have hcI := sol.2.2.1.ae_continuous_X
  filter_upwards [hinit, hpos, hinv, hito, hslln, htot, hrode, hcS, hcI]
    with ω ⟨_, hI0, _⟩ hposω hinvω hitoω hsllnω htotω hrodeω hcSω hcIω
  have hI_both := limsup_log_I_le_of_drift_le (T₀ := 0) (i := fun t ↦ I t ω) (c := c)
    (c_lo := -(1 / 2) * p.σ ^ 2 * (p.Λ / p.μ) ^ 2 - p.μ - p.γ)
    (M := fun t ↦ sol.2.1.isFilteredPreBrownian.localItoIntegral
      (fun s ω' ↦ p.σ * Real.exp (-p.α * I s ω') * S s ω') t ω)
    (fun t ↦ by rw [hI0]; exact hitoω t) hsllnω
    (fun t _ ↦ ((continuous_driftLogI_comp p hcSω hcIω).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self)
    (fun s _ ↦ hdrift _ _ _ (hinvω s.toNNReal))
    (fun s _ ↦ by
      have ⟨⟨hSs, hIs, _⟩, hsum⟩ := hinvω s.toNNReal
      exact driftLogI_ge_of_le p p.div_pos_carrying hSs hIs (by linarith))
  have hRQ := pathwise_R_and_deficit_limsup (m := -c) h0 hposω hcIω htotω hrodeω
    (by simpa only [neg_neg] using hI_both.1) hI_both.2
  simp only [neg_neg] at hRQ
  exact ⟨hI_both.1, hRQ.1, hRQ.2⟩

/-- **Theorem 2.3**: If `R₀ˢ < 1` and `σ² < μ β / Λ`, then for any initial value
`(S₀, I₀, R₀) ∈ Γ`, any positive solution `(S, I, R)` satisfies almost surely:
* `limsup_{t → ∞} (1 / t) ln I(t) ≤ (μ + γ) (R₀ˢ - 1) < 0`,
* `limsup_{t → ∞} (1 / t) ln R(t) ≤ max {(μ + γ) (R₀ˢ - 1), -μ} < 0`,
* `limsup_{t → ∞} (1 / t) ln (Λ / μ - S(t)) ≤ max {(μ + γ) (R₀ˢ - 1), -μ} < 0`. -/
theorem thm_extinction_small_noise
    (sol : IsStochasticSIRSolution ℱ B P p S₀ I₀ R₀ S I R)
    (h0 : (S₀, I₀, R₀) ∈ p.invariantSimplex)
    (hpos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S t ω, I t ω, R t ω) ∈ positiveOctant)
    (hR : p.stochasticR0 < 1)
    (hnoise : p.σ ^ 2 < p.μ * p.β / p.Λ) :
    ((p.μ + p.γ) * (p.stochasticR0 - 1) < 0 ∧
      max ((p.μ + p.γ) * (p.stochasticR0 - 1)) (-p.μ) < 0) ∧
    ∀ᵐ ω ∂P,
      limsup (fun t : ℝ ↦ (1 / t) * Real.log (I t.toNNReal ω)) atTop ≤
        (p.μ + p.γ) * (p.stochasticR0 - 1) ∧
      limsup (fun t : ℝ ↦ (1 / t) * Real.log (R t.toNNReal ω)) atTop ≤
        max ((p.μ + p.γ) * (p.stochasticR0 - 1)) (-p.μ) ∧
      limsup (fun t : ℝ ↦ (1 / t) * Real.log (p.Λ / p.μ - S t.toNNReal ω)) atTop ≤
        max ((p.μ + p.γ) * (p.stochasticR0 - 1)) (-p.μ) := by
  have hm_neg : (p.μ + p.γ) * (p.stochasticR0 - 1) < 0 :=
    mul_neg_of_pos_of_neg p.add_pos_rates (sub_neg.mpr hR)
  have hmax_neg : max ((p.μ + p.γ) * (p.stochasticR0 - 1)) (-p.μ) < 0 :=
    max_lt hm_neg (neg_lt_zero.mpr p.hμ)
  have hvert : p.σ ^ 2 * (p.Λ / p.μ) ≤ p.β := by
    have h1 : p.σ ^ 2 * p.Λ < p.μ * p.β := (lt_div_iff₀ p.hΛ).mp hnoise
    rw [← mul_div_assoc, div_le_iff₀ p.hμ]
    calc
      p.σ ^ 2 * p.Λ ≤ p.μ * p.β := h1.le
      _ = p.β * p.μ := by ring
  refine ⟨⟨hm_neg, hmax_neg⟩,
    ae_extinction_invariantSimplex_of_drift_le sol h0 hpos fun s i r hmem ↦ ?_⟩
  rw [p.mem_invariantSimplex_iff] at hmem
  rw [p.driftLogI_eq_quadG, ← p.quadG_carrying]
  refine p.quadG_le_of_le_threshold ?_ hvert
  have hexp : Real.exp (-p.α * i) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [p.hα, hmem.1.2.1])
  nlinarith [hmem.1.1, hmem.1.2.2, hmem.2, Real.exp_pos (-p.α * i)]

/-- **Theorem 2.4**: If `σ² > β² / (2 (μ + γ))`, then for any initial value
`(S₀, I₀, R₀) ∈ Γ`, any positive solution `(S, I, R)` satisfies almost surely:
* `limsup_{t → ∞} (1 / t) ln I(t) ≤ β² / (2 σ²) - μ - γ < 0`,
* `limsup_{t → ∞} (1 / t) ln R(t) ≤ max {β² / (2 σ²) - μ - γ, -μ} < 0`,
* `limsup_{t → ∞} (1 / t) ln (Λ / μ - S(t)) ≤ max {β² / (2 σ²) - μ - γ, -μ} < 0`. -/
theorem thm_extinction_large_noise
    (sol : IsStochasticSIRSolution ℱ B P p S₀ I₀ R₀ S I R)
    (h0 : (S₀, I₀, R₀) ∈ p.invariantSimplex)
    (hpos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S t ω, I t ω, R t ω) ∈ positiveOctant)
    (hnoise : p.σ ^ 2 > p.β ^ 2 / (2 * (p.μ + p.γ))) :
    (p.β ^ 2 / (2 * p.σ ^ 2) - p.μ - p.γ < 0 ∧
      max (p.β ^ 2 / (2 * p.σ ^ 2) - p.μ - p.γ) (-p.μ) < 0) ∧
    ∀ᵐ ω ∂P,
      limsup (fun t : ℝ ↦ (1 / t) * Real.log (I t.toNNReal ω)) atTop ≤
        p.β ^ 2 / (2 * p.σ ^ 2) - p.μ - p.γ ∧
      limsup (fun t : ℝ ↦ (1 / t) * Real.log (R t.toNNReal ω)) atTop ≤
        max (p.β ^ 2 / (2 * p.σ ^ 2) - p.μ - p.γ) (-p.μ) ∧
      limsup (fun t : ℝ ↦ (1 / t) * Real.log (p.Λ / p.μ - S t.toNNReal ω)) atTop ≤
        max (p.β ^ 2 / (2 * p.σ ^ 2) - p.μ - p.γ) (-p.μ) := by
  have hrate_neg : p.β ^ 2 / (2 * p.σ ^ 2) - p.μ - p.γ < 0 := by
    have h1 : p.β ^ 2 < p.σ ^ 2 * (2 * (p.μ + p.γ)) :=
      (div_lt_iff₀ (mul_pos zero_lt_two p.add_pos_rates)).mp hnoise
    have h2 : p.β ^ 2 / (2 * p.σ ^ 2) < p.μ + p.γ := by
      rw [div_lt_iff₀ (mul_pos zero_lt_two (sq_pos_of_pos p.hσ))]
      linarith
    linarith
  have hmax_neg : max (p.β ^ 2 / (2 * p.σ ^ 2) - p.μ - p.γ) (-p.μ) < 0 :=
    max_lt hrate_neg (neg_lt_zero.mpr p.hμ)
  refine ⟨⟨hrate_neg, hmax_neg⟩, ae_extinction_invariantSimplex_of_drift_le sol h0 hpos ?_⟩
  intro s i _ _
  rw [p.driftLogI_eq_quadG]
  exact p.quadG_le_global_max _

/-- **Remark 2** (`LiXiao0131.tex:292-294`): Theorems 2.3 and 2.4 remain valid for `I(t)` and
`R(t)` under any initial condition `(S₀, I₀, R₀) ∈ ℝ₊³` (without assuming `S₀ + I₀ + R₀ < Λ / μ`),
because `N(t) → Λ / μ` as `t → ∞` so `S(t) < Λ / μ + ε` eventually for every `ε > 0`. -/
theorem remark_extinction_positive_octant
    (sol : IsStochasticSIRSolution ℱ B P p S₀ I₀ R₀ S I R)
    (hpos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S t ω, I t ω, R t ω) ∈ positiveOctant) :
    ((p.stochasticR0 < 1 ∧ p.σ ^ 2 < p.μ * p.β / p.Λ) →
      ∀ᵐ ω ∂P,
        limsup (fun t : ℝ ↦ (1 / t) * Real.log (I t.toNNReal ω)) atTop ≤
          (p.μ + p.γ) * (p.stochasticR0 - 1) ∧
        limsup (fun t : ℝ ↦ (1 / t) * Real.log (R t.toNNReal ω)) atTop ≤
          max ((p.μ + p.γ) * (p.stochasticR0 - 1)) (-p.μ)) ∧
    (p.σ ^ 2 > p.β ^ 2 / (2 * (p.μ + p.γ)) →
      ∀ᵐ ω ∂P,
        limsup (fun t : ℝ ↦ (1 / t) * Real.log (I t.toNNReal ω)) atTop ≤
          p.β ^ 2 / (2 * p.σ ^ 2) - p.μ - p.γ ∧
        limsup (fun t : ℝ ↦ (1 / t) * Real.log (R t.toNNReal ω)) atTop ≤
          max (p.β ^ 2 / (2 * p.σ ^ 2) - p.μ - p.γ) (-p.μ)) := by
  have hito := sol.ae_ito_log_I (hpos.mono fun ω hω t ↦ (hω t).2.1)
  have hslln := sol.ae_tendsto_martingale_log_I_zero hpos
  have htot := sol.ae_totalPopulation_eq
  have hrode := sol.ae_recovered_ode_eq
  have hinit := sol.1
  have hcS := sol.2.1.ae_continuous_X
  have hcI := sol.2.2.1.ae_continuous_X
  let K_S : ℝ := max (S₀ + I₀ + R₀) (p.Λ / p.μ) + 1
  have hKS_pos : 0 < K_S := lt_of_lt_of_le p.div_pos_carrying
    (by dsimp [K_S]; linarith [le_max_right (S₀ + I₀ + R₀) (p.Λ / p.μ)])
  refine ⟨?_, ?_⟩
  · rintro ⟨_, hnoise⟩
    have hvert_strict : p.σ ^ 2 * (p.Λ / p.μ) < p.β := by
      have h1 : p.σ ^ 2 * p.Λ < p.μ * p.β := (lt_div_iff₀ p.hΛ).mp hnoise
      rw [← mul_div_assoc, div_lt_iff₀ p.hμ]
      calc
        p.σ ^ 2 * p.Λ < p.μ * p.β := h1
        _ = p.β * p.μ := by ring
    filter_upwards [hinit, hpos, hito, hslln, htot, hrode, hcS, hcI]
      with ω ⟨_, hI0, _⟩ hposω hitoω hsllnω htotω hrodeω hcSω hcIω
    have hR0_pos : 0 < R₀ := by have := (hposω 0).2.2; linarith
    have hS_le_KS : ∀ t : ℝ≥0, S t ω ≤ K_S :=
      pathwise_S_le_of_totalPopulation_eq hposω htotω
    have hI_large := pathwise_large_noise_I_bound hKS_pos hcSω hcIω
      (fun t ↦ ⟨(hposω t).1, (hposω t).2.1⟩) hS_le_KS hitoω hsllnω hI0
    have hI_lim : limsup (fun t : ℝ ↦ (1 / t) * Real.log (I t.toNNReal ω)) atTop ≤
        (p.μ + p.γ) * (p.stochasticR0 - 1) := by
      rw [← p.quadG_carrying]
      refine le_of_forall_pos_lt_add fun η hη ↦ ?_
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
        Metric.continuous_iff.mp (continuous_quadG p) (p.Λ / p.μ) η hη
      let ε : ℝ := min (δ₁ / 2) ((p.β - p.σ ^ 2 * (p.Λ / p.μ)) / (2 * p.σ ^ 2))
      have hε_pos : 0 < ε := lt_min (half_pos hδ₁_pos)
        (div_pos (sub_pos.mpr hvert_strict) (mul_pos zero_lt_two (sq_pos_of_pos p.hσ)))
      have hvert_ε : p.σ ^ 2 * (p.Λ / p.μ + ε) ≤ p.β := by
        have hε_le : ε ≤ (p.β - p.σ ^ 2 * (p.Λ / p.μ)) / (2 * p.σ ^ 2) := min_le_right _ _
        have hmul : p.σ ^ 2 * ε ≤ (p.β - p.σ ^ 2 * (p.Λ / p.μ)) / 2 := by
          have := (le_div_iff₀ (mul_pos zero_lt_two (sq_pos_of_pos p.hσ))).mp hε_le
          linarith
        linarith [sub_pos.mpr hvert_strict]
      have hg_ε_lt : p.quadG (p.Λ / p.μ + ε) < p.quadG (p.Λ / p.μ) + η := by
        have hdist : dist (p.Λ / p.μ + ε) (p.Λ / p.μ) < δ₁ := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁_pos)
        have hdist_g := hδ₁ (p.Λ / p.μ + ε) hdist
        rw [Real.dist_eq] at hdist_g
        linarith [(abs_lt.mp hdist_g).2]
      have hexp_lim : Tendsto (fun s : ℝ ↦ (S₀ + I₀ + R₀ - p.Λ / p.μ) * Real.exp (-p.μ * s))
          atTop (𝓝 0) := by
        have hneg : Tendsto (fun s : ℝ ↦ -p.μ * s) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr p.hμ) tendsto_id
        simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hneg)
      obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hexp_lim ε hε_pos
      have hstep := limsup_log_I_le_of_drift_le (T₀ := max T₀ 0)
        (i := fun t ↦ I t ω) (c := p.quadG (p.Λ / p.μ + ε))
        (c_lo := -(1 / 2) * p.σ ^ 2 * K_S ^ 2 - p.μ - p.γ)
        (M := fun t ↦ sol.2.1.isFilteredPreBrownian.localItoIntegral
          (fun s ω' ↦ p.σ * Real.exp (-p.α * I s ω') * S s ω') t ω)
        (fun t ↦ by rw [hI0]; exact hitoω t) hsllnω
        (fun t _ ↦
          ((continuous_driftLogI_comp p hcSω hcIω).continuousOn.integrableOn_Icc).mono_set
            Set.Ioc_subset_Icc_self)
        (fun s hs ↦ by
          rw [p.driftLogI_eq_quadG]
          refine p.quadG_le_of_le_threshold ?_ hvert_ε
          have hs_pos : 0 < s := lt_of_le_of_lt (le_max_right T₀ 0) hs
          have hTs : T₀ ≤ s := (le_max_left T₀ 0).trans hs.le
          have ⟨hSs, hIs, hRs⟩ := hposω s.toNNReal
          have hNs := htotω s.toNNReal
          rw [Real.coe_toNNReal s hs_pos.le] at hNs
          have hdiff_s := hT₀ s hTs
          rw [Real.dist_eq, sub_zero] at hdiff_s
          have hS_lt : S s.toNNReal ω < p.Λ / p.μ + ε := by linarith [(abs_lt.mp hdiff_s).2]
          have hexp : Real.exp (-p.α * I s.toNNReal ω) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [p.hα, hIs])
          nlinarith [Real.exp_pos (-p.α * I s.toNNReal ω)])
        (fun s _ ↦ driftLogI_ge_of_le p hKS_pos (hposω s.toNNReal).1 (hposω s.toNNReal).2.1
          (hS_le_KS s.toNNReal))
      exact lt_of_le_of_lt hstep.1 hg_ε_lt
    have hrew : (p.μ + p.γ) * (p.stochasticR0 - 1) =
        -(-((p.μ + p.γ) * (p.stochasticR0 - 1))) := by ring
    refine ⟨hI_lim, ?_⟩
    rw [hrew]
    exact (limsup_log_R_le_of_limsup_log_I_le p.hγ hR0_pos hcIω
      (fun t ↦ (hposω t).2.1) (fun t ↦ (hposω t).2.2) hrodeω (by linarith) hI_large.2).1
  · intro _
    filter_upwards [hinit, hpos, hito, hslln, htot, hrode, hcS, hcI]
      with ω ⟨_, hI0, _⟩ hposω hitoω hsllnω htotω hrodeω hcSω hcIω
    have hR0_pos : 0 < R₀ := by have := (hposω 0).2.2; linarith
    have hS_le_KS : ∀ t : ℝ≥0, S t ω ≤ K_S :=
      pathwise_S_le_of_totalPopulation_eq hposω htotω
    have hI_both := pathwise_large_noise_I_bound hKS_pos hcSω hcIω
      (fun t ↦ ⟨(hposω t).1, (hposω t).2.1⟩) hS_le_KS hitoω hsllnω hI0
    have hrew : p.β ^ 2 / (2 * p.σ ^ 2) - p.μ - p.γ =
        -(-(p.β ^ 2 / (2 * p.σ ^ 2) - p.μ - p.γ)) := by ring
    refine ⟨hI_both.1, ?_⟩
    rw [hrew]
    exact (limsup_log_R_le_of_limsup_log_I_le p.hγ hR0_pos hcIω
      (fun t ↦ (hposω t).2.1) (fun t ↦ (hposω t).2.2) hrodeω (by linarith [hI_both.1])
      hI_both.2).1

end IsStochasticSIRSolution
end Papers.arxiv_2309_08126
end
