module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, "On the solution of the
   Kolmogorov-Feller equation arising in the model of biological evolution", arXiv:2305.16010
   (v2), https://arxiv.org/abs/2305.16010v2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16010.CauchyProblem

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Discontinuity Propagation and Closed-Form Section 3 Cauchy Solutions

This module formalizes discontinuity propagation along characteristic curves, Erratum #3 jump-decay
counterexamples, and closed-form Section 3 solutions at `α = 1` from Olga S. Rozanova, *"On the
solution of the Kolmogorov-Feller equation arising in the model of biological evolution"*,
`arXiv:2305.16010v2` (`Vestnik_eng.tex`, lines 224–226), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_16010.cauchySol_jump_at_charCurve`: exact propagation of an initial jump
  discontinuity at `x₀ > 0` along `charCurve p x₀ t = x₀ e^{-β t}` with amplitude
  `e^{(1 - α) β t} |L_pos - L_neg|`.
* `Papers.arxiv_2305_16010.paper_discontinuity_decay_counterexample`,
  `Papers.arxiv_2305_16010.paper_discontinuity_blowup_alpha_lt_one`: counterexamples at `α = 1`
  (constant unit jump) and `α = 1 / 2 < 1` (exponentially growing jump `e^{t / 2}`) refuting the
  unrestricted claim (`Vestnik_eng.tex`, lines 225–226) that jump amplitudes always tend to `0`.
* `Papers.arxiv_2305_16010.cauchySol_indicator_Ioc_alpha_one`,
  `Papers.arxiv_2305_16010.cauchySol_gammaDensity_zero_alpha_one`: explicit closed-form Cauchy
  solutions for piecewise-constant and exponential initial data when `α = 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_16010

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped Real

/-! ### 4. Discontinuity Propagation and Erratum #3 Counterexamples -/

/-- Exact propagation of an initial jump discontinuity at `x₀ > 0` along the characteristic
`charCurve p x₀ t = x₀ e^{-β t}` (`Vestnik_eng.tex`, lines 225–226). -/
theorem cauchySol_jump_at_charCurve (p : KFRates) {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Ioi 0))
    {x₀ L_pos L_neg : ℝ} (hx₀ : 0 < x₀) (hR : Tendsto φ (𝓝[>] x₀) (𝓝 L_pos))
    (hL : Tendsto φ (𝓝[<] x₀) (𝓝 L_neg)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (cauchySol p φ t) (𝓝[>] charCurve p x₀ t)
        (𝓝 (Real.exp ((1 - p.α) * p.β * t) * L_pos +
          cauchySolReg p φ t (charCurve p x₀ t))) ∧
      Tendsto (cauchySol p φ t) (𝓝[<] charCurve p x₀ t)
        (𝓝 (Real.exp ((1 - p.α) * p.β * t) * L_neg +
          cauchySolReg p φ t (charCurve p x₀ t))) := by
  set c : ℝ := charCurve p x₀ t
  have hc_pos : 0 < c := by dsimp [c]; rw [charCurve_def]; exact mul_pos hx₀ (Real.exp_pos _)
  have hce : c * Real.exp (p.β * t) = x₀ := by
    dsimp [c]; rw [charCurve_def, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hreg_cont : ContinuousAt (cauchySolReg p φ t) c :=
    (continuousOn_cauchySolReg p hφ ht).continuousAt (Ici_mem_nhds hc_pos)
  have hcont_mul : Continuous fun x : ℝ ↦ x * Real.exp (p.β * t) := by fun_prop
  have hR_map : Tendsto (fun x ↦ x * Real.exp (p.β * t)) (𝓝[>] c) (𝓝[>] x₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have h := (hcont_mul.continuousAt (x := c)).tendsto.mono_left (nhdsWithin_le_nhds (s :=
        Ioi c))
      rwa [hce] at h, by
      filter_upwards [self_mem_nhdsWithin] with x (hx : c < x)
      have h1 := mul_lt_mul_of_pos_right hx (Real.exp_pos (p.β * t)); rwa [hce] at h1⟩
  have hL_map : Tendsto (fun x ↦ x * Real.exp (p.β * t)) (𝓝[<] c) (𝓝[<] x₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have h := (hcont_mul.continuousAt (x := c)).tendsto.mono_left (nhdsWithin_le_nhds (s :=
        Iio c))
      rwa [hce] at h, by
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < c)
      have h1 := mul_lt_mul_of_pos_right hx (Real.exp_pos (p.β * t)); rwa [hce] at h1⟩
  have hsing_R : Tendsto (cauchySolSing p φ t) (𝓝[>] c)
      (𝓝 (Real.exp ((1 - p.α) * p.β * t) * L_pos)) := by
    refine (tendsto_const_nhds.mul (hR.comp hR_map)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : c < x); dsimp only [Function.comp_apply]
    rw [cauchySolSing_def, ite_eq_left_iff.mpr fun h ↦ absurd (hc_pos.trans hx).le h]
  have hsing_L : Tendsto (cauchySolSing p φ t) (𝓝[<] c)
      (𝓝 (Real.exp ((1 - p.α) * p.β * t) * L_neg)) := by
    refine (tendsto_const_nhds.mul (hL.comp hL_map)).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hc_pos)] with x (hx : 0 < x)
    dsimp only [Function.comp_apply]
    rw [cauchySolSing_def, ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]
  rw [show cauchySol p φ t = fun x ↦ cauchySolSing p φ t x + cauchySolReg p φ t x from
    funext fun x ↦ cauchySol_def p φ t x]
  exact ⟨hsing_R.add (hreg_cont.tendsto.mono_left nhdsWithin_le_nhds),
    hsing_L.add (hreg_cont.tendsto.mono_left nhdsWithin_le_nhds)⟩

private lemma indicator_Icc_zero_one_props :
    let φ : ℝ → ℝ := Set.indicator (Icc (0 : ℝ) 1) (fun _ ↦ 1)
    (∀ x, 0 ≤ φ x) ∧ (∀ x, |φ x| ≤ 1) ∧ IntegrableOn φ (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), φ x = 1 ∧
      Tendsto φ (𝓝[>] 1) (𝓝 0) ∧ Tendsto φ (𝓝[<] 1) (𝓝 1) := by
  intro φ
  refine ⟨fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x,
    fun x ↦ by dsimp [φ, Set.indicator]; split_ifs <;> norm_num,
    ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const isCompact_Icc.measure_ne_top)).integrableOn, ?_, ?_, ?_⟩
  · rw [← integral_indicator measurableSet_Ioi]
    have hind : Set.indicator (Ioi (0 : ℝ)) φ = Set.indicator (Ioc (0 : ℝ) 1) (fun _ ↦ 1) := by
      ext x; by_cases hx0 : 0 < x
      · simp [φ, Set.indicator, hx0, hx0.le]
      · simp [φ, Set.indicator, hx0]
    rw [hind, integral_indicator measurableSet_Ioc, setIntegral_const,
      Real.volume_real_Ioc_of_le zero_le_one, sub_zero, smul_eq_mul, mul_one]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    dsimp [φ]; rw [Set.indicator_of_notMem (fun h : x ∈ Icc (0 : ℝ) 1 ↦ (not_le.mpr hx) h.2)]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds one_pos))]
      with x ⟨(hx1 : x < 1), (hx0 : 0 < x)⟩
    dsimp [φ]; rw [Set.indicator_of_mem (show x ∈ Icc (0 : ℝ) 1 from ⟨hx0.le, hx1.le⟩)]

/-- Erratum #3 counterexample at `α = 1` (`Vestnik_eng.tex`, lines 225–226): for
`(β, λ, k) = (1, 1, 1)` and `φ = 1_{[0, 1]}`, the jump amplitude at `charCurve p 1 t = e^{-t}`
equals `1` for every `t ≥ 0` and therefore does not tend to `0` as `t → ∞`. -/
theorem paper_discontinuity_decay_counterexample :
    ∃ p : KFRates, p.β = 1 ∧ p.rate = 1 ∧ p.k = 1 ∧ p.α = 1 ∧
      let φ : ℝ → ℝ := Set.indicator (Icc (0 : ℝ) 1) (fun _ ↦ 1)
      (∀ x, 0 ≤ φ x) ∧ (∀ x, |φ x| ≤ 1) ∧ IntegrableOn φ (Ioi 0) ∧
        ∫ x in Ioi (0 : ℝ), φ x = 1 ∧
        (∀ t ≥ (0 : ℝ),
          Tendsto (cauchySol p φ t) (𝓝[>] charCurve p 1 t)
            (𝓝 (cauchySolReg p φ t (charCurve p 1 t))) ∧
          Tendsto (cauchySol p φ t) (𝓝[<] charCurve p 1 t)
            (𝓝 (1 + cauchySolReg p φ t (charCurve p 1 t)))) ∧
        ∀ J : ℝ → ℝ,
          (∀ t ≥ (0 : ℝ), ∃ L_pos L_neg : ℝ,
            Tendsto (cauchySol p φ t) (𝓝[>] charCurve p 1 t) (𝓝 L_pos) ∧
            Tendsto (cauchySol p φ t) (𝓝[<] charCurve p 1 t) (𝓝 L_neg) ∧
            J t = |L_pos - L_neg|) →
          (∀ t ≥ (0 : ℝ), J t = 1) ∧ ¬ Tendsto J atTop (𝓝 0) := by
  let p : KFRates :=
    { β := 1, rate := 1, k := 1, β_pos := one_pos, rate_pos := one_pos, k_pos := one_pos }
  have hα : p.α = 1 := by rw [KFRates.α_def]; norm_num [p]
  obtain ⟨hnn, hbd, hint, hunit, hR, hL⟩ := indicator_Icc_zero_one_props
  refine ⟨p, rfl, rfl, rfl, hα, hnn, hbd, hint, hunit,
    fun t ht ↦ by simpa [hα] using cauchySol_jump_at_charCurve p hint one_pos hR hL ht, ?_⟩
  intro J hJ
  have hJ1 : ∀ t ≥ (0 : ℝ), J t = 1 := fun t ht ↦ by
    obtain ⟨Lp, Ln, hLp, hLn, hJeq⟩ := hJ t ht
    have hj := cauchySol_jump_at_charCurve p hint one_pos hR hL ht
    simp only [hα, sub_self, zero_mul, Real.exp_zero, mul_zero, zero_add, one_mul] at hj
    rw [hJeq, tendsto_nhds_unique hLp hj.1, tendsto_nhds_unique hLn hj.2]; norm_num
  refine ⟨hJ1, fun htend ↦ one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) htend)⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hJ1 t ht).symm

/-- Erratum #3 blowup example at `α = 1 / 2 < 1` (`Vestnik_eng.tex`, lines 225–226): for
`(β, λ, k) = (1, 1 / 2, 1)` and `φ = 1_{[0, 1]}`, the jump magnitude at `charCurve p 1 t` equals
`e^{t / 2}` for all `t ≥ 0` and tends to `∞` as `t → ∞`. -/
theorem paper_discontinuity_blowup_alpha_lt_one :
    ∃ p : KFRates, p.β = 1 ∧ p.rate = 1 / 2 ∧ p.k = 1 ∧ p.α = 1 / 2 ∧
      let φ : ℝ → ℝ := Set.indicator (Icc (0 : ℝ) 1) (fun _ ↦ 1)
      (∀ x, 0 ≤ φ x) ∧ (∀ x, |φ x| ≤ 1) ∧ IntegrableOn φ (Ioi 0) ∧
        ∫ x in Ioi (0 : ℝ), φ x = 1 ∧
        ∀ J : ℝ → ℝ,
          (∀ t ≥ (0 : ℝ), ∃ L_pos L_neg : ℝ,
            Tendsto (cauchySol p φ t) (𝓝[>] charCurve p 1 t) (𝓝 L_pos) ∧
            Tendsto (cauchySol p φ t) (𝓝[<] charCurve p 1 t) (𝓝 L_neg) ∧
            J t = |L_pos - L_neg|) →
          (∀ t ≥ (0 : ℝ), J t = Real.exp (t / 2)) ∧ Tendsto J atTop atTop := by
  let p : KFRates :=
    { β := 1, rate := 1 / 2, k := 1, β_pos := one_pos, rate_pos := by norm_num, k_pos := one_pos }
  have hα : p.α = 1 / 2 := by rw [KFRates.α_def]; norm_num [p]
  obtain ⟨hnn, hbd, hint, hunit, hR, hL⟩ := indicator_Icc_zero_one_props
  refine ⟨p, rfl, rfl, rfl, hα, hnn, hbd, hint, hunit, fun J hJ ↦ ?_⟩
  have hJ_eq : ∀ t ≥ (0 : ℝ), J t = Real.exp (t / 2) := fun t ht ↦ by
    obtain ⟨Lp, Ln, hLp, hLn, hJeq⟩ := hJ t ht
    have hj := cauchySol_jump_at_charCurve p hint one_pos hR hL ht
    rw [show (1 - p.α) * p.β * t = t / 2 by
      rw [hα]; change (1 - 1 / 2) * 1 * t = t / 2; ring] at hj
    simp only [mul_zero, zero_add, mul_one] at hj
    rw [hJeq, tendsto_nhds_unique hLp hj.1, tendsto_nhds_unique hLn hj.2,
      sub_add_cancel_right, abs_neg, abs_of_pos (Real.exp_pos _)]
  refine ⟨hJ_eq, (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hJ_eq t ht).symm

/-! ### 5. Explicit Closed-Form Section 3 Cauchy Solutions at `α = 1` -/

private lemma integral_Ioc_exp_mul (a b c : ℝ) (hab : a ≤ b) (hc : c ≠ 0) :
    ∫ y in Ioc a b, Real.exp (c * y) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ y ∈ Set.uIcc a b,
      HasDerivAt (fun y ↦ Real.exp (c * y) / c) (Real.exp (c * y)) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ c * z) c y := by simpa using (hasDerivAt_id y).const_mul c
    simpa [mul_div_cancel_right₀ _ hc] using h1.exp.div_const c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) a b)]
  ring

private lemma integral_Ioc_exp_neg_mul (Y μ : ℝ) (hY : 0 ≤ Y) (hμ : μ ≠ 0) :
    ∫ y in Ioc (0 : ℝ) Y, Real.exp (-(μ * y)) = (1 - Real.exp (-(μ * Y))) / μ := by
  have h := integral_Ioc_exp_mul 0 Y (-μ) hY (neg_ne_zero.mpr hμ)
  simp_rw [neg_mul] at h; rw [h, mul_zero, neg_zero, Real.exp_zero]; ring

/-- Explicit closed-form evaluation of `cauchySol p (Set.indicator (Ioc a b) (fun _ ↦ c)) t x`
when `α = 1`, `0 ≤ a ≤ b`, `t ≥ 0`, and `x ≥ 0` (`Vestnik_eng.tex`, line 225). -/
theorem cauchySol_indicator_Ioc_alpha_one {p : KFRates} (hα : p.α = 1) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (c : ℝ) {t x : ℝ} (_ht : 0 ≤ t) (hx : 0 ≤ x) :
    cauchySol p (Set.indicator (Ioc a b) (fun _ ↦ c)) t x =
      if x ≤ a * Real.exp (-(p.β * t)) then 0
      else if x ≤ b * Real.exp (-(p.β * t)) then
        c + c * (Real.exp (p.β * t) - 1) *
          (1 - Real.exp (-(p.k * (x - a * Real.exp (-(p.β * t))))))
      else
        c * (Real.exp (p.β * t) - 1) *
          (Real.exp (-(p.k * (x - b * Real.exp (-(p.β * t))))) -
            Real.exp (-(p.k * (x - a * Real.exp (-(p.β * t)))))) := by
  set e := Real.exp (-(p.β * t)); set E := Real.exp (p.β * t); set Y := x * E
  have heE : e * E = 1 := by dsimp [e, E]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hEe : E * e = 1 := by rw [mul_comm, heE]
  have hYe : Y * e = x := by dsimp [Y]; rw [mul_assoc, hEe, mul_one]
  have he_inv : e⁻¹ = E := by dsimp [e, E]; rw [Real.exp_neg, inv_inv]
  have hx_iff : ∀ r : ℝ, x ≤ r * e ↔ Y ≤ r := fun r ↦ ⟨fun h ↦ by
    have h1 := mul_le_mul_of_nonneg_right h (Real.exp_pos (p.β * t)).le
    rwa [mul_assoc, heE, mul_one] at h1, fun h ↦ by
    have h1 := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(p.β * t))).le; rwa [hYe] at h1⟩
  let φ : ℝ → ℝ := Set.indicator (Ioc a b) (fun _ ↦ c)
  have hsing : cauchySolSing p φ t x = if a < Y ∧ Y ≤ b then c else 0 := by
    rw [cauchySolSing_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h, hα, sub_self, zero_mul,
      zero_mul, Real.exp_zero, one_mul]
    by_cases hY : a < Y ∧ Y ≤ b
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hY h]
      exact Set.indicator_of_mem (mem_Ioc.mpr hY) _
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hY]
      exact Set.indicator_of_notMem (fun (h : Y ∈ Ioc a b) ↦ hY h) _
  have hreg_eq : cauchySolReg p φ t x =
      if Y ≤ a then 0
      else if Y ≤ b then c * (E - 1) * (1 - Real.exp (-(p.k * (x - a * e))))
      else c * (E - 1) * (Real.exp (-(p.k * (x - b * e))) - Real.exp (-(p.k * (x - a * e)))) := by
    rw [cauchySolReg_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    change ∫ y in Ioc (0 : ℝ) Y, greenReg p t x y * φ y = _
    by_cases hYa : Y ≤ a
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hYa h]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y (hy : y ∈ Ioc 0 Y) ↦ ?_
      have hnot : y ∉ Ioc a b := fun h ↦ absurd (h.1.trans_le (hy.2.trans hYa)) (lt_irrefl a)
      dsimp [φ]; rw [Set.indicator_of_notMem hnot, mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hYa]; set u := min b Y
      have hind_eq : Set.indicator (Ioc (0 : ℝ) Y) (fun y ↦ greenReg p t x y * φ y) =
          Set.indicator (Ioc a u) (fun y ↦ (p.k * (1 - e) * Real.exp (-(p.k * x)) * c) *
            Real.exp (p.k * e * y)) := by
        ext y; by_cases hy : y ∈ Ioc a u
        · have hy0Y : y ∈ Ioc (0 : ℝ) Y := ⟨ha.trans_lt hy.1, hy.2.trans (min_le_right _ _)⟩
          have hshift : 0 ≤ shiftedCoord p.β t x y := by
            rw [shiftedCoord_apply]
            have h1 := mul_le_mul_of_nonneg_right hy0Y.2 (Real.exp_pos (-(p.β * t))).le
            change y * e ≤ Y * e at h1; rw [hYe] at h1; linarith
          rw [Set.indicator_of_mem hy0Y, Set.indicator_of_mem hy]
          dsimp [φ]; rw [Set.indicator_of_mem (s := Ioc a b) ⟨hy.1, hy.2.trans (min_le_left _ _)⟩,
            greenReg_def, greenRegKernel_alpha_one hα t hshift, shiftedCoord_apply]
          have hexp : Real.exp (-(p.k * (x - y * e))) =
              Real.exp (-(p.k * x)) * Real.exp (p.k * e * y) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; ring
        · rw [Set.indicator_of_notMem hy]; by_cases hy0Y : y ∈ Ioc (0 : ℝ) Y
          · rw [Set.indicator_of_mem hy0Y]; dsimp [φ]
            rw [Set.indicator_of_notMem (fun (h : y ∈ Ioc a b) ↦ hy ⟨h.1, le_min h.2 hy0Y.2⟩),
              mul_zero]
          · rw [Set.indicator_of_notMem hy0Y]
      rw [← integral_indicator measurableSet_Ioc, hind_eq, integral_indicator measurableSet_Ioc,
        integral_const_mul, integral_Ioc_exp_mul a u (p.k * e) (le_min hab (not_le.mp hYa).le)
          (mul_pos p.k_pos (Real.exp_pos _)).ne']
      have hk_ne : p.k ≠ 0 := p.k_pos.ne'; have he_ne : e ≠ 0 := (Real.exp_pos _).ne'
      have h1e : (1 - e) / e = E - 1 := by rw [sub_div, div_self he_ne, one_div, he_inv]
      have hexp : ∀ r : ℝ, Real.exp (-(p.k * x)) * Real.exp (p.k * e * r) =
          Real.exp (-(p.k * (x - r * e))) := fun r ↦ by rw [← Real.exp_add]; congr 1; ring
      have hcoef : p.k * (1 - e) * Real.exp (-(p.k * x)) * c *
          ((Real.exp (p.k * e * u) - Real.exp (p.k * e * a)) / (p.k * e)) =
          c * (E - 1) * (Real.exp (-(p.k * (x - u * e))) - Real.exp (-(p.k * (x - a * e)))) :=
        calc p.k * (1 - e) * Real.exp (-(p.k * x)) * c *
              ((Real.exp (p.k * e * u) - Real.exp (p.k * e * a)) / (p.k * e))
            = c * ((1 - e) / e) * (Real.exp (-(p.k * x)) * Real.exp (p.k * e * u) -
                Real.exp (-(p.k * x)) * Real.exp (p.k * e * a)) := by field_simp [hk_ne, he_ne]
          _ = c * (E - 1) * (Real.exp (-(p.k * (x - u * e))) -
                Real.exp (-(p.k * (x - a * e)))) := by rw [h1e, hexp u, hexp a]
      rw [hcoef]; by_cases hYb : Y ≤ b
      · dsimp only [u]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hYb h, min_eq_right hYb, hYe,
          sub_self, mul_zero, neg_zero, Real.exp_zero]
      · dsimp only [u]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hYb,
          min_eq_left (not_le.mp hYb).le]
  rw [cauchySol_def, hsing, hreg_eq]; dsimp only [e, E] at *
  by_cases hxa : x ≤ a * e
  · have hYa : Y ≤ a := (hx_iff a).mp hxa
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hxa h, ite_eq_left_iff.mpr fun h ↦ absurd hYa h,
      ite_eq_right_iff.mpr fun h ↦ absurd hYa (not_le.mpr h.1), add_zero]
  · have hYa : ¬ Y ≤ a := fun h ↦ hxa ((hx_iff a).mpr h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxa, ite_eq_right_iff.mpr fun h ↦ absurd h hYa]
    by_cases hxb : x ≤ b * e
    · have hYb : Y ≤ b := (hx_iff b).mp hxb
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hxb h, ite_eq_left_iff.mpr fun h ↦ absurd hYb h,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨not_le.mp hYa, hYb⟩ h]
    · have hYb : ¬ Y ≤ b := fun h ↦ hxb ((hx_iff b).mpr h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxb, ite_eq_right_iff.mpr fun h ↦ absurd h hYb,
        ite_eq_right_iff.mpr fun h ↦ absurd h.2 hYb, zero_add]

/-- Explicit closed-form evaluation of `cauchySol p (gammaDensity 0 b) t x` when `α = 1`,
`b > 0`, `b ≠ k e^{-β t}`, `t ≥ 0`, and `x ≥ 0` (`Vestnik_eng.tex`, lines 224–225). -/
theorem cauchySol_gammaDensity_zero_alpha_one {p : KFRates} (hα : p.α = 1) {b : ℝ}
    (_hb : 0 < b) {t : ℝ} (_ht : 0 ≤ t) (hμ : b ≠ p.k * Real.exp (-(p.β * t))) {x : ℝ}
    (hx : 0 ≤ x) :
    cauchySol p (gammaDensity 0 b) t x =
      p.k * b * (1 - Real.exp (-(p.β * t))) / (b - p.k * Real.exp (-(p.β * t))) *
          Real.exp (-(p.k * x)) +
        b * (b - p.k) / (b - p.k * Real.exp (-(p.β * t))) *
          Real.exp (-(b * x * Real.exp (p.β * t))) := by
  set e := Real.exp (-(p.β * t)); set E := Real.exp (p.β * t)
  set Y := x * E; set μ := b - p.k * e
  have hμ_ne : μ ≠ 0 := sub_ne_zero.mpr hμ
  have hY : 0 ≤ Y := mul_nonneg hx (Real.exp_pos _).le
  have hEe : E * e = 1 := by dsimp [e, E]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hYe : Y * e = x := by dsimp [Y]; rw [mul_assoc, hEe, mul_one]
  have hgamma : ∀ y ≥ (0 : ℝ), gammaDensity 0 b y = b * Real.exp (-(b * y)) := fun y hy ↦ by
    rw [gammaDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd hy h, zero_add, Real.rpow_one,
      Real.Gamma_one, div_one, Real.rpow_zero, mul_one]
  have hsing : cauchySolSing p (gammaDensity 0 b) t x = b * Real.exp (-(b * x * E)) := by
    rw [cauchySolSing_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h, hα, sub_self, zero_mul,
      zero_mul, Real.exp_zero, one_mul, hgamma Y hY]; dsimp [Y]; ring_nf
  have hcongr : EqOn (fun y ↦ greenReg p t x y * gammaDensity 0 b y)
      (fun y ↦ (p.k * b * (1 - e) * Real.exp (-(p.k * x))) * Real.exp (-(μ * y))) (Ioc 0 Y) := by
    intro y hy
    have hshift : 0 ≤ shiftedCoord p.β t x y := by
      rw [shiftedCoord_apply]
      have h1 := mul_le_mul_of_nonneg_right hy.2 (Real.exp_pos (-(p.β * t))).le
      change y * e ≤ Y * e at h1; rw [hYe] at h1; linarith
    dsimp only
    rw [greenReg_def, greenRegKernel_alpha_one hα t hshift, shiftedCoord_apply, hgamma y hy.1.le]
    change p.k * (1 - e) * Real.exp (-(p.k * (x - y * e))) * (b * Real.exp (-(b * y))) = _
    have hexp : Real.exp (-(p.k * (x - y * e))) * Real.exp (-(b * y)) =
        Real.exp (-(p.k * x)) * Real.exp (-(μ * y)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [μ]; ring
    linear_combination p.k * b * (1 - e) * hexp
  have hreg : cauchySolReg p (gammaDensity 0 b) t x =
      p.k * b * (1 - e) / μ * (Real.exp (-(p.k * x)) - Real.exp (-(b * x * E))) := by
    rw [cauchySolReg_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    change ∫ y in Ioc (0 : ℝ) Y, greenReg p t x y * gammaDensity 0 b y = _
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul,
      integral_Ioc_exp_neg_mul Y μ hY hμ_ne]
    have hprod : Real.exp (-(p.k * x)) * Real.exp (-(μ * Y)) = Real.exp (-(b * x * E)) := by
      rw [← Real.exp_add]; congr 1; dsimp [μ, Y]; linear_combination p.k * x * hEe
    calc p.k * b * (1 - e) * Real.exp (-(p.k * x)) * ((1 - Real.exp (-(μ * Y))) / μ)
        = p.k * b * (1 - e) / μ * (Real.exp (-(p.k * x)) -
            Real.exp (-(p.k * x)) * Real.exp (-(μ * Y))) := by ring
      _ = p.k * b * (1 - e) / μ * (Real.exp (-(p.k * x)) - Real.exp (-(b * x * E))) := by
          rw [hprod]
  rw [cauchySol_def, hsing, hreg]
  have hcomb : b - p.k * b * (1 - e) / μ = b * (b - p.k) / μ := by
    field_simp [hμ_ne]; dsimp [μ]; ring
  calc b * Real.exp (-(b * x * E)) +
        p.k * b * (1 - e) / μ * (Real.exp (-(p.k * x)) - Real.exp (-(b * x * E)))
      = p.k * b * (1 - e) / μ * Real.exp (-(p.k * x)) +
          (b - p.k * b * (1 - e) / μ) * Real.exp (-(b * x * E)) := by ring
    _ = p.k * b * (1 - e) / μ * Real.exp (-(p.k * x)) +
          b * (b - p.k) / μ * Real.exp (-(b * x * E)) := by rw [hcomb]

end Papers.arxiv_2305_16010
