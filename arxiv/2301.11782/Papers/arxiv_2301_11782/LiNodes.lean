module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Broucke, Athanasios Kouroupis,
   Karl-Mikael Perfekt, "A note on Bohr’s theorem for Beurling integer systems",
   arXiv:2301.11782, https://arxiv.org/abs/2301.11782v3, DOI:
   https://doi.org/10.1007/s00208-023-02756-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.Beurling.Zeta
public import Mathlib.Probability.ProductMeasure

import Mathlib.Data.Finsupp.Encodable
import Mathlib.Probability.Independence.InfinitePi

/-!
# Modified Logarithmic Integral, Unit-Mass Nodes, and Interval Product Measure

This module develops the analytic and measure-theoretic foundation for the random Beurling prime
construction:

* **Modified logarithmic integral**: `modLi` and the continuous integrand extension `modLiIntegrand`
  of $(1 - u^{-1}) / \log u$ across $u = 1$, together with measurability, continuity, strict
  positivity on $(0, \infty)$, differentiability, strict monotonicity, divergence at $+\infty$, and
  upper/lower bounds.
* **Unit-mass nodes and Beurling integer summability**: the strictly increasing node sequence
  `liNode` satisfying $\mathrm{modLi}(\mathrm{liNode}(k)) = k$, polynomial growth bounds
  $\mathrm{liNode}(k) \le C_\varepsilon (k + 2)^{1 + \varepsilon}$, prime-to-integer Dirichlet
  summability `summable_integers_rpow_of_summable_primes`, and the Beurling zeta abscissa bound
  $\sigma_c \le 1$ on $\{\mathrm{liNode}(k + 1) : k \in \mathbb{N}\}$.
* **Interval probability measures and Kolmogorov product space**: the atomless interval
  probability measures `liNodeMeasure` supported on $(\mathrm{liNode}(n + 1), \mathrm{liNode}(n +
  2)]$ (indexing the $1$-based unit-mass intervals $[x_m, x_{m+1}]$, $m \ge 1$, by $m = n + 1$ for
  $n \in \mathbb{N}$), cumulative distribution and Bochner integral formulas, conditional interval
  concentration `measure_eval_mem_Icc_le` under `Measure.infinitePi liNodeMeasure`, and almost-sure
  Beurling prime sequence realization `ae_isPrimeSeq_infinitePi`.

## Main declarations

- `Papers.arxiv_2301_11782.modLi`, `Papers.arxiv_2301_11782.modLiIntegrand`,
  `Papers.arxiv_2301_11782.measurable_modLiIntegrand`,
  `Papers.arxiv_2301_11782.continuousOn_modLiIntegrand`,
  `Papers.arxiv_2301_11782.hasDerivAt_modLi`,
  `Papers.arxiv_2301_11782.strictMonoOn_modLi`,
  `Papers.arxiv_2301_11782.modLi_le_three_mul_div_log`,
  `Papers.arxiv_2301_11782.modLi_le_three_mul_div_log_of_one_lt`
- `Papers.arxiv_2301_11782.liNode`, `Papers.arxiv_2301_11782.modLi_liNode`,
  `Papers.arxiv_2301_11782.eq_liNode_iff`, `Papers.arxiv_2301_11782.strictMono_liNode`,
  `Papers.arxiv_2301_11782.two_lt_liNode_one`,
  `Papers.arxiv_2301_11782.exists_liNode_le_rpow`,
  `Papers.arxiv_2301_11782.summable_liNode_succ_rpow_neg`,
  `Papers.arxiv_2301_11782.summable_integers_rpow_of_summable_primes`,
  `Papers.arxiv_2301_11782.zetaAbscissa_range_liNode_succ_le_one`
- `Papers.arxiv_2301_11782.liNodeMeasure`, `Papers.arxiv_2301_11782.liNodeMeasure_apply`,
  `Papers.arxiv_2301_11782.liNodeMeasure_Ioc_of_mem_Icc`,
  `Papers.arxiv_2301_11782.integral_liNodeMeasure`,
  `Papers.arxiv_2301_11782.ae_mem_Ioo_liNode_infinitePi`,
  `Papers.arxiv_2301_11782.measure_eval_mem_Icc_le`,
  `Papers.arxiv_2301_11782.ae_linearIndependent_log_infinitePi`,
  `Papers.arxiv_2301_11782.ae_isPrimeSeq_infinitePi`

## Source correspondence

- `D12.tex`, `\label{th: Bohr+RH+LH}`(iii) (`\label{pnt}`,
  lines 136--140): modified logarithmic integral `Papers.arxiv_2301_11782.modLi` and continuous
  integrand `Papers.arxiv_2301_11782.modLiIntegrand`.
- `D12.tex`, random Beurling prime probability space construction
  (lines 289--297): unit-mass nodes `Papers.arxiv_2301_11782.liNode`, interval probability
  measures `Papers.arxiv_2301_11782.liNodeMeasure`, cumulative distribution
  `Papers.arxiv_2301_11782.liNodeMeasure_Ioc_of_mem_Icc`, and Kolmogorov product measure
  properties (`Papers.arxiv_2301_11782.ae_mem_Ioo_liNode_infinitePi`,
  `Papers.arxiv_2301_11782.measure_eval_mem_Icc_le`,
  `Papers.arxiv_2301_11782.ae_linearIndependent_log_infinitePi`,
  `Papers.arxiv_2301_11782.ae_isPrimeSeq_infinitePi`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11782

open PaperLib.Beurling Complex Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Modified Logarithmic Integral `modLi` and Unit-Mass Nodes `liNode` -/

/-- The modified logarithmic integral $\mathrm{li}(x) = \int_1^x (1 - u^{-1}) (\log u)^{-1}\,du$. -/
noncomputable def modLi (x : ℝ) : ℝ :=
  ∫ u in (1 : ℝ)..x, (1 - u⁻¹) / Real.log u

/-- Definitional unfolding of `modLi`. -/
theorem modLi_def (x : ℝ) :
    modLi x = ∫ u in (1 : ℝ)..x, (1 - u⁻¹) / Real.log u := by rfl

/-- At $x = 1$, `modLi 1` vanishes. -/
@[simp, grind =]
theorem modLi_one : modLi 1 = 0 := intervalIntegral.integral_same

/-- Continuous extension of $(1 - u^{-1}) / \log u$ across $u = 1$ with value $1$ at $u = 1$. -/
noncomputable def modLiIntegrand (u : ℝ) : ℝ :=
  if u = 1 then 1 else (1 - u⁻¹) / Real.log u

/-- Definitional unfolding of `modLiIntegrand`. -/
theorem modLiIntegrand_def (u : ℝ) :
    modLiIntegrand u = if u = 1 then 1 else (1 - u⁻¹) / Real.log u := by rfl

/-- At $u = 1$, `modLiIntegrand 1` equals $1$. -/
@[simp, grind =]
theorem modLiIntegrand_one : modLiIntegrand 1 = 1 := by simp [modLiIntegrand_def]

/-- At $u = 0$, `modLiIntegrand 0` vanishes under totalized real division/logarithm. -/
@[simp, grind =]
theorem modLiIntegrand_zero : modLiIntegrand 0 = 0 := by simp [modLiIntegrand_def]

/-- Away from $u = 1$, `modLiIntegrand` equals $(1 - u^{-1}) / \log u$. -/
theorem modLiIntegrand_of_ne_one {u : ℝ} (hu : u ≠ 1) :
    modLiIntegrand u = (1 - u⁻¹) / Real.log u := by
  rw [modLiIntegrand_def, ite_eq_right hu]

/-- Borel measurability of `modLiIntegrand`. -/
theorem measurable_modLiIntegrand : Measurable modLiIntegrand := by
  rw [funext modLiIntegrand_def]
  exact Measurable.ite (measurableSet_singleton 1) measurable_const (by fun_prop)

/-- Continuity of `modLiIntegrand` on $(0, \infty)$. -/
theorem continuousOn_modLiIntegrand : ContinuousOn modLiIntegrand (Set.Ioi 0) := by
  intro u₀ hu₀
  refine ContinuousAt.continuousWithinAt ?_
  rcases eq_or_ne u₀ 1 with rfl | hne
  · rw [continuousAt_iff_punctured_nhds, modLiIntegrand_one]
    have h1_ne : (1 : ℝ) ≠ 0 := one_ne_zero
    have hslope : Tendsto (slope Real.log 1) (𝓝[≠] 1) (𝓝 1) :=
      hasDerivAt_iff_tendsto_slope.mp (by simpa using Real.hasDerivAt_log h1_ne)
    have hinv_slope : Tendsto (fun u : ℝ ↦ (u - 1) / Real.log u) (𝓝[≠] 1) (𝓝 1) := by
      have h := hslope.inv₀ h1_ne
      rw [inv_one] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u _
      simp [slope_def_field]
    have hu_inv : Tendsto (fun u : ℝ ↦ u⁻¹) (𝓝[≠] 1) (𝓝 1) := by
      simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).inv₀ h1_ne
    have hprod : Tendsto (fun u : ℝ ↦ u⁻¹ * ((u - 1) / Real.log u)) (𝓝[≠] 1) (𝓝 1) := by
      simpa using hu_inv.mul hinv_slope
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with u hu h0
    have hu0 : (u : ℝ) ≠ 0 := (Set.mem_Ioi.mp h0).ne'
    rw [modLiIntegrand_of_ne_one hu]
    field_simp [hu0]
  · have hcont : ContinuousAt (fun u : ℝ ↦ (1 - u⁻¹) / Real.log u) u₀ := by
      have hu0 : u₀ ≠ 0 := (Set.mem_Ioi.mp hu₀).ne'
      have hlog0 : Real.log u₀ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hu₀ hne
      fun_prop (disch := assumption)
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hne] with u hu
    exact (modLiIntegrand_of_ne_one hu).symm

/-- `modLiIntegrand` is strictly positive on $(0, \infty)$. -/
theorem modLiIntegrand_pos {u : ℝ} (hu : 0 < u) : 0 < modLiIntegrand u := by
  rcases lt_trichotomy u 1 with hlt | rfl | hgt
  · rw [modLiIntegrand_of_ne_one hlt.ne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (one_lt_inv₀ hu |>.mpr hlt)) (Real.log_neg hu hlt)
  · simp
  · rw [modLiIntegrand_of_ne_one hgt.ne']
    exact div_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hgt)) (Real.log_pos hgt)

/-- For $u > 1$, $0 < \mathrm{modLiIntegrand}(u) < 1$. -/
theorem modLiIntegrand_mem_Ioo {u : ℝ} (hu : 1 < u) :
    0 < modLiIntegrand u ∧ modLiIntegrand u < 1 := by
  refine ⟨modLiIntegrand_pos (zero_lt_one.trans hu), ?_⟩
  rw [modLiIntegrand_of_ne_one hu.ne', div_lt_one (Real.log_pos hu)]
  have hneg_ne : -Real.log u ≠ 0 := neg_ne_zero.mpr (Real.log_pos hu).ne'
  have hexp := Real.add_one_lt_exp hneg_ne
  rw [Real.exp_neg, Real.exp_log (zero_lt_one.trans hu)] at hexp
  linarith

/-- On $[1, \infty)$, `modLiIntegrand` is bounded above by $1$. -/
theorem modLiIntegrand_le_one {u : ℝ} (hu : 1 ≤ u) : modLiIntegrand u ≤ 1 := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · simp
  · exact (modLiIntegrand_mem_Ioo hlt).2.le

/-- Interval integrability of `modLiIntegrand` on $[1, x]$ (or $[x, 1]$) for $x > 0$. -/
theorem intervalIntegrable_modLiIntegrand {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable modLiIntegrand volume 1 x := by
  refine (continuousOn_modLiIntegrand.mono ?_).intervalIntegrable
  intro u hu
  rw [Set.mem_uIcc] at hu
  rcases hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Set.mem_Ioi.mpr (by linarith)

/-- `modLi` coincides with the interval integral of `modLiIntegrand`. -/
theorem modLi_eq_integral_modLiIntegrand (x : ℝ) :
    modLi x = ∫ u in (1 : ℝ)..x, modLiIntegrand u := by
  rw [modLi_def]
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by
    rw [ae_iff]
    simp
  filter_upwards [hae] with u hu _
  exact (modLiIntegrand_of_ne_one hu).symm

/-- Fundamental theorem of calculus for `modLi` on $(0, \infty)$. -/
theorem hasDerivAt_modLi {x : ℝ} (hx : 0 < x) :
    HasDerivAt modLi (modLiIntegrand x) x := by
  rw [funext modLi_eq_integral_modLiIntegrand]
  exact intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_modLiIntegrand hx)
    measurable_modLiIntegrand.stronglyMeasurable.stronglyMeasurableAtFilter
    (continuousOn_modLiIntegrand.continuousAt (Ioi_mem_nhds hx))

/-- Continuity of `modLi` on $(0, \infty)$. -/
theorem continuousOn_modLi : ContinuousOn modLi (Set.Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_modLi hx).continuousAt.continuousWithinAt

/-- Strict monotonicity of `modLi` on $(0, \infty)$. -/
theorem strictMonoOn_modLi : StrictMonoOn modLi (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) continuousOn_modLi fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_modLi hx).deriv]
  exact modLiIntegrand_pos hx

/-- Nonnegativity $\mathrm{modLi}(x) \ge 0$ for $x \ge 1$. -/
theorem modLi_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ modLi x := by
  rw [← modLi_one]
  exact strictMonoOn_modLi.monotoneOn zero_lt_one (zero_lt_one.trans_le hx) hx

/-- Strict positivity $\mathrm{modLi}(x) > 0$ for $x > 1$. -/
theorem modLi_pos {x : ℝ} (hx : 1 < x) : 0 < modLi x := by
  rw [← modLi_one]
  exact strictMonoOn_modLi zero_lt_one (zero_lt_one.trans hx) hx

/-- Strict negativity $\mathrm{modLi}(x) < 0$ for $0 < x < 1$. -/
theorem modLi_neg {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : modLi x < 0 := by
  rw [← modLi_one]
  exact strictMonoOn_modLi hx0 zero_lt_one hx1

/-- On $(0, \infty)$, `modLi` vanishes if and only if $x = 1$. -/
theorem modLi_eq_zero_iff_of_pos {x : ℝ} (hx : 0 < x) : modLi x = 0 ↔ x = 1 :=
  ⟨fun h ↦ strictMonoOn_modLi.injOn hx zero_lt_one (h.trans modLi_one.symm),
   fun h ↦ h ▸ modLi_one⟩

/-- Elementary upper bound $\mathrm{modLi}(x) \le x - 1$ for $x \ge 1$. -/
theorem modLi_le_sub_one {x : ℝ} (hx : 1 ≤ x) : modLi x ≤ x - 1 := by
  rw [modLi_eq_integral_modLiIntegrand]
  calc ∫ u in (1 : ℝ)..x, modLiIntegrand u
      ≤ ∫ _ in (1 : ℝ)..x, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hx (intervalIntegrable_modLiIntegrand (by linarith))
          intervalIntegrable_const fun u hu ↦ modLiIntegrand_le_one hu.1
    _ = x - 1 := by simp

/-- Non-degenerate enclosure $0 < \mathrm{modLi}(2) < 1$ at $x = 2$. -/
theorem modLi_two_mem_Ioo : 0 < modLi 2 ∧ modLi 2 < 1 := by
  refine ⟨modLi_pos one_lt_two, ?_⟩
  rw [modLi_eq_integral_modLiIntegrand]
  calc ∫ u in (1 : ℝ)..2, modLiIntegrand u
      < ∫ _ in (1 : ℝ)..2, (1 : ℝ) := by
        refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
          (by norm_num)
          (continuousOn_modLiIntegrand.mono fun u hu ↦ Set.mem_Ioi.mpr (by linarith [hu.1]))
          continuousOn_const
          (fun u hu ↦ modLiIntegrand_le_one (le_of_lt hu.1))
          ⟨3 / 2, by norm_num, (modLiIntegrand_mem_Ioo (by norm_num)).2⟩
    _ = 1 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num

private lemma log_le_sqrt_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  set z : ℝ := Real.sqrt x
  have hz : 0 < z := Real.sqrt_pos.mpr hx
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hdiv : Real.log (z / 2) ≤ z / 2 - 1 := Real.log_le_sub_one_of_pos (half_pos hz)
  rw [Real.log_div hz.ne' two_ne_zero] at hdiv
  have hlogx : Real.log x = 2 * Real.log z := by simp [z, Real.log_sqrt hx.le]; ring
  linarith

private lemma div_four_mul_log_le_modLi {x : ℝ} (hx : 4 ≤ x) :
    x / (4 * Real.log x) ≤ modLi x := by
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have h12 : IntervalIntegrable modLiIntegrand volume 1 2 :=
    intervalIntegrable_modLiIntegrand two_pos
  have h2x : IntervalIntegrable modLiIntegrand volume 2 x :=
    (continuousOn_modLiIntegrand.mono fun u hu ↦ by
      rw [Set.uIcc_of_le (by linarith : (2 : ℝ) ≤ x)] at hu
      exact Set.mem_Ioi.mpr (by linarith [hu.1])).intervalIntegrable
  rw [modLi_eq_integral_modLiIntegrand,
    ← intervalIntegral.integral_add_adjacent_intervals h12 h2x]
  have hnonneg_12 : 0 ≤ ∫ u in (1 : ℝ)..2, modLiIntegrand u :=
    intervalIntegral.integral_nonneg (by norm_num) fun u hu ↦
      (modLiIntegrand_pos (by linarith [hu.1])).le
  have hlow_2x : (x - 2) / (2 * Real.log x) ≤ ∫ u in (2 : ℝ)..x, modLiIntegrand u := by
    calc (x - 2) / (2 * Real.log x)
        = ∫ _ in (2 : ℝ)..x, (1 / (2 * Real.log x)) := by simp; ring
      _ ≤ ∫ u in (2 : ℝ)..x, modLiIntegrand u := by
          refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const h2x
            fun u hu ↦ ?_
          rw [modLiIntegrand_of_ne_one (by linarith [hu.1])]
          have hu_pos : 0 < u := by linarith [hu.1]
          have h1u : (1 : ℝ) / 2 ≤ 1 - u⁻¹ := by
            have : u⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ two_pos hu.1
            linarith
          have hlogu_pos : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
          have hlogu_le : Real.log u ≤ Real.log x := Real.log_le_log hu_pos hu.2
          calc 1 / (2 * Real.log x) = (1 / 2) / Real.log x := by ring
            _ ≤ (1 - u⁻¹) / Real.log u := div_le_div₀ (by linarith) h1u hlogu_pos hlogu_le
  have hquarter : x / (4 * Real.log x) ≤ (x - 2) / (2 * Real.log x) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-- The modified logarithmic integral diverges to $+\infty$ as $x \to +\infty$. -/
theorem tendsto_modLi_atTop : Tendsto modLi atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max 4 ((8 * max b 0) ^ 2), fun x hx ↦ ?_⟩
  have hx4 : 4 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqrt_ge : 8 * max b 0 ≤ Real.sqrt x := by
    have hsq := Real.sqrt_le_sqrt ((le_max_right _ _).trans hx)
    rwa [Real.sqrt_sq (by positivity)] at hsq
  have hquarter : Real.sqrt x / 4 ≤ x / (4 * Real.log x) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left (log_le_sqrt_of_pos hx0) (Real.sqrt_nonneg x)
    rw [Real.mul_self_sqrt hx0.le] at h1
    nlinarith
  have := div_four_mul_log_le_modLi hx4
  linarith [le_max_left b 0, le_max_right b 0]

/-- Upper bound $\mathrm{modLi}(x) \le 3 x / \log x$ for $x \ge e^2$. -/
theorem modLi_le_three_mul_div_log {x : ℝ} (hx : Real.exp 2 ≤ x) :
    modLi x ≤ 3 * x / Real.log x := by
  have hexp1_gt : 1 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp2_eq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hx_pos : 0 < x := (Real.exp_pos 2).trans_le hx
  have hsqrt_ge_e : Real.exp 1 ≤ Real.sqrt x := by
    have h := Real.sqrt_le_sqrt (hexp2_eq ▸ hx)
    rwa [Real.sqrt_sq (Real.exp_pos 1).le] at h
  have h1_le_sqrt : 1 ≤ Real.sqrt x := hexp1_gt.le.trans hsqrt_ge_e
  have hsqrt_le_x : Real.sqrt x ≤ x := by
    nlinarith [Real.sq_sqrt hx_pos.le, Real.sqrt_nonneg x]
  have hlogx_ge : 2 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hx
  have hlogx_pos : 0 < Real.log x := by linarith
  have hi1 : IntervalIntegrable modLiIntegrand volume 1 (Real.sqrt x) :=
    intervalIntegrable_modLiIntegrand (Real.sqrt_pos.mpr hx_pos)
  have hi2 : IntervalIntegrable modLiIntegrand volume (Real.sqrt x) x :=
    (continuousOn_modLiIntegrand.mono fun u hu ↦ by
      rw [Set.uIcc_of_le hsqrt_le_x] at hu
      exact Set.mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one (h1_le_sqrt.trans hu.1))).intervalIntegrable
  rw [modLi_eq_integral_modLiIntegrand,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hpart1 : (∫ u in (1 : ℝ)..Real.sqrt x, modLiIntegrand u) ≤ x / Real.log x := by
    have hle1 : (∫ u in (1 : ℝ)..Real.sqrt x, modLiIntegrand u) ≤ Real.sqrt x - 1 := by
      rw [← modLi_eq_integral_modLiIntegrand]
      exact modLi_le_sub_one h1_le_sqrt
    have hsqrt_div : Real.sqrt x ≤ x / Real.log x := by
      rw [le_div_iff₀ hlogx_pos]
      have h := mul_le_mul_of_nonneg_left (log_le_sqrt_of_pos hx_pos) (Real.sqrt_nonneg x)
      rwa [Real.mul_self_sqrt hx_pos.le] at h
    linarith
  have hpart2 : (∫ u in Real.sqrt x..x, modLiIntegrand u) ≤ 2 * x / Real.log x := by
    calc (∫ u in Real.sqrt x..x, modLiIntegrand u)
        ≤ ∫ _ in Real.sqrt x..x, (2 / Real.log x) := by
          refine intervalIntegral.integral_mono_on hsqrt_le_x hi2 intervalIntegrable_const
            fun u hu ↦ ?_
          have hu1 : 1 < u := lt_of_lt_of_le hexp1_gt (hsqrt_ge_e.trans hu.1)
          rw [modLiIntegrand_of_ne_one hu1.ne']
          have hnum : 1 - u⁻¹ ≤ 1 := by linarith [inv_pos.mpr (zero_lt_one.trans hu1)]
          have hden : Real.log x / 2 ≤ Real.log u := by
            rw [← Real.log_sqrt hx_pos.le]
            exact Real.log_le_log (Real.sqrt_pos.mpr hx_pos) hu.1
          calc (1 - u⁻¹) / Real.log u ≤ 1 / (Real.log x / 2) :=
                div_le_div₀ zero_le_one hnum (half_pos hlogx_pos) hden
            _ = 2 / Real.log x := by ring
      _ = (x - Real.sqrt x) * (2 / Real.log x) := by simp; ring
      _ ≤ x * (2 / Real.log x) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg x]) (by positivity)
      _ = 2 * x / Real.log x := by ring
  linarith [show x / Real.log x + 2 * x / Real.log x = 3 * x / Real.log x by ring]

/-- Surjectivity of `modLi` from $[1, \infty)$ onto $[0, \infty)$. -/
theorem exists_ge_one_modLi_eq {y : ℝ} (hy : 0 ≤ y) :
    ∃ x : ℝ, 1 ≤ x ∧ modLi x = y := by
  obtain ⟨B, hB⟩ := (tendsto_atTop.mp tendsto_modLi_atTop y).exists_forall_of_atTop
  let M : ℝ := max 1 B
  have h1M : 1 ≤ M := le_max_left 1 B
  have hy_mem : y ∈ Set.Icc (modLi 1) (modLi M) := by
    rw [modLi_one]
    exact ⟨hy, hB M (le_max_right 1 B)⟩
  obtain ⟨x, hx_mem, hmod⟩ := intermediate_value_Icc h1M
    (continuousOn_modLi.mono fun u hu ↦ Set.mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one hu.1)) hy_mem
  exact ⟨x, hx_mem.1, hmod⟩

/-- The $k$-th node $x_k \ge 1$ satisfying $\mathrm{modLi}(x_k) = k$. -/
noncomputable def liNode (k : ℕ) : ℝ :=
  Classical.choose (exists_ge_one_modLi_eq (Nat.cast_nonneg k))

/-- Definitional unfolding of `liNode`. -/
theorem liNode_def (k : ℕ) :
    liNode k = Classical.choose (exists_ge_one_modLi_eq (Nat.cast_nonneg k)) := by rfl

/-- Every node `liNode k` satisfies $1 \le \mathrm{liNode}(k)$. -/
theorem one_le_liNode (k : ℕ) : 1 ≤ liNode k :=
  (Classical.choose_spec (exists_ge_one_modLi_eq (Nat.cast_nonneg k))).1

/-- Every node `liNode k` is strictly positive. -/
theorem liNode_pos (k : ℕ) : 0 < liNode k :=
  zero_lt_one.trans_le (one_le_liNode k)

/-- Defining evaluation $\mathrm{modLi}(\mathrm{liNode}(k)) = k$ for every $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem modLi_liNode (k : ℕ) : modLi (liNode k) = (k : ℝ) :=
  (Classical.choose_spec (exists_ge_one_modLi_eq (Nat.cast_nonneg k))).2

/-- Uniqueness characterization of `liNode`: for $x > 0$ and $k \in \mathbb{N}$,
$x = \mathrm{liNode}(k)$ if and only if $\mathrm{modLi}(x) = k$. -/
theorem eq_liNode_iff {x : ℝ} (hx : 0 < x) (k : ℕ) :
    x = liNode k ↔ modLi x = (k : ℝ) :=
  ⟨fun h ↦ h ▸ modLi_liNode k,
   fun h ↦ strictMonoOn_modLi.injOn hx (liNode_pos k) (h.trans (modLi_liNode k).symm)⟩

/-- The zeroth node `liNode 0` equals $1$. -/
@[simp, grind =]
theorem liNode_zero : liNode 0 = 1 :=
  ((eq_liNode_iff zero_lt_one 0).mpr (by simp)).symm

/-- The node sequence `liNode` is strictly increasing. -/
theorem strictMono_liNode : StrictMono liNode := fun m n hmn ↦ by
  by_contra! hle
  have hmod := strictMonoOn_modLi.monotoneOn (liNode_pos n) (liNode_pos m) hle
  rw [modLi_liNode, modLi_liNode] at hmod
  exact not_lt_of_ge hmod (Nat.cast_lt.mpr hmn)

/-- Order-embedding characterization $\mathrm{liNode}(m) < \mathrm{liNode}(n) \leftrightarrow
m < n$. -/
@[simp, grind =]
theorem liNode_lt_liNode {m n : ℕ} : liNode m < liNode n ↔ m < n :=
  strictMono_liNode.lt_iff_lt

/-- Order-embedding characterization $\mathrm{liNode}(m) \le \mathrm{liNode}(n) \leftrightarrow
m \le n$. -/
@[simp, grind =]
theorem liNode_le_liNode {m n : ℕ} : liNode m ≤ liNode n ↔ m ≤ n :=
  strictMono_liNode.le_iff_le

/-- Injectivity characterization $\mathrm{liNode}(m) = \mathrm{liNode}(n) \leftrightarrow
m = n$. -/
@[simp, grind =]
theorem liNode_inj {m n : ℕ} : liNode m = liNode n ↔ m = n :=
  strictMono_liNode.injective.eq_iff

/-- Every positive-index node satisfies $1 < \mathrm{liNode}(k + 1)$. -/
theorem one_lt_liNode_succ (k : ℕ) : 1 < liNode (k + 1) := by
  rw [← liNode_zero, liNode_lt_liNode]
  exact Nat.succ_pos k

/-- Lower bound $k + 1 \le \mathrm{liNode}(k)$ for every $k \in \mathbb{N}$. -/
theorem add_one_le_liNode (k : ℕ) : (k : ℝ) + 1 ≤ liNode k := by
  have := modLi_le_sub_one (one_le_liNode k)
  rw [modLi_liNode] at this
  linarith

/-- Strict lower bound $2 < \mathrm{liNode}(1)$. -/
theorem two_lt_liNode_one : 2 < liNode 1 := by
  by_contra! hle
  have hmono := strictMonoOn_modLi.monotoneOn (liNode_pos 1) two_pos hle
  rw [modLi_liNode, Nat.cast_one] at hmono
  linarith [modLi_two_mem_Ioo.2]

/-- The node sequence `liNode` diverges to $+\infty$. -/
theorem tendsto_liNode_atTop : Tendsto liNode atTop atTop :=
  tendsto_atTop_mono add_one_le_liNode
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Polynomial upper bound $\mathrm{liNode}(k) \le C_\varepsilon (k + 2)^{1 + \varepsilon}$ for
every $\varepsilon > 0$. -/
theorem exists_liNode_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ k : ℕ, liNode k ≤ C * ((k : ℝ) + 2) ^ (1 + ε) := by
  let r : ℝ := ε / (1 + ε)
  have hr_pos : 0 < r := div_pos hε (by linarith)
  have h1mr : 1 - r = 1 / (1 + ε) := by dsimp [r]; field_simp; ring
  let C : ℝ := max 4 ((2 / r) ^ (1 + ε))
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun k ↦ ?_⟩
  have hk2_ge : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rcases lt_or_ge (liNode k) 4 with hlt4 | hge4
  · calc liNode k ≤ 4 * 1 := by linarith
      _ ≤ C * ((k : ℝ) + 2) ^ (1 + ε) :=
          mul_le_mul (le_max_left _ _) (Real.one_le_rpow hk2_ge (by linarith))
            zero_le_one (by positivity)
  · set u : ℝ := liNode k
    have hu_pos : 0 < u := by linarith
    have hlog_r : Real.log u ≤ (1 / (2 * r)) * u ^ r := by
      have hur_pos : 0 < u ^ (2 * r) := Real.rpow_pos_of_pos hu_pos _
      have h1 := log_le_sqrt_of_pos hur_pos
      rw [Real.log_rpow hu_pos, Real.sqrt_eq_rpow, ← Real.rpow_mul hu_pos.le,
        show 2 * r * (1 / 2) = r by ring] at h1
      exact (le_div_iff₀ (mul_pos two_pos hr_pos) |>.mpr (by linarith)).trans_eq (by ring)
    have hk_low : u / (4 * Real.log u) ≤ (k : ℝ) := by
      simpa [u] using div_four_mul_log_le_modLi hge4
    have h4log : 4 * Real.log u ≤ (2 / r) * u ^ r := by
      calc 4 * Real.log u ≤ 4 * ((1 / (2 * r)) * u ^ r) :=
            mul_le_mul_of_nonneg_left hlog_r (by norm_num)
        _ = (2 / r) * u ^ r := by field_simp [hr_pos.ne']; ring
    have hu_1mr : u ^ (1 / (1 + ε)) ≤ (2 / r) * ((k : ℝ) + 2) := by
      rw [← h1mr, Real.rpow_sub hu_pos, Real.rpow_one]
      have h2 : u / ((2 / r) * u ^ r) ≤ (k : ℝ) :=
        (div_le_div_of_nonneg_left hu_pos.le
          (mul_pos (by norm_num) (Real.log_pos (by linarith))) h4log).trans hk_low
      have heq_div : u / ((2 / r) * u ^ r) = (u / u ^ r) * (r / 2) := by
        field_simp [hr_pos.ne']
      have h3 : (u / u ^ r) * (r / 2) ≤ (k : ℝ) + 2 := by
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have h4 : u / u ^ r ≤ ((k : ℝ) + 2) / (r / 2) :=
        (le_div_iff₀ (div_pos hr_pos two_pos)).mpr h3
      exact h4.trans_eq (by field_simp [hr_pos.ne'])
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hu_pos.le _) hu_1mr (by linarith : 0 ≤ 1 + ε)
    rw [← Real.rpow_mul hu_pos.le, one_div_mul_cancel (by linarith : 1 + ε ≠ 0), Real.rpow_one,
      Real.mul_rpow (div_nonneg zero_le_two hr_pos.le) (by positivity)] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Summability of $\sum_{k=0}^\infty \mathrm{liNode}(k + 1)^{-\sigma}$ for all $\sigma > 1$. -/
theorem summable_liNode_succ_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun k : ℕ ↦ (liNode (k + 1)) ^ (-σ)) := by
  have hp : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ (-σ)) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (-σ)) 2).mpr
      (Real.summable_nat_rpow.mpr (by linarith))
  refine hp.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (liNode_pos (k + 1)).le _) fun k ↦ ?_
  have hle : ((k + 2 : ℕ) : ℝ) ≤ liNode (k + 1) := by
    simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using add_one_le_liNode (k + 1)
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)

private lemma finset_prod_rpow_of_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) (y : ℝ) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ha_pos : 0 < f a := hf a (Finset.mem_insert_self a t)
    have ht_pos : ∀ i ∈ t, 0 < f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow ha_pos.le (Finset.prod_pos ht_pos).le, ih ht_pos]

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a t)
    have hag := hfg a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hag (ih ht0 fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
      (Finset.prod_nonneg ht0) (ha0.trans hag)

/-- For any subset $P \subseteq (1, \infty)$ and $\sigma > 0$, summability of
$\sum_{p \in P} p^{-\sigma}$ implies summability of $\sum_{\nu \in \mathbb{N}_P} \nu^{-\sigma}$
over the generated Beurling integer submonoid `Beurling.integers P`. -/
theorem summable_integers_rpow_of_summable_primes {P : Set ℝ}
    (hP : ∀ ⦃p : ℝ⦄, p ∈ P → 1 < p) {σ : ℝ} (hσ : 0 < σ)
    (hsum : Summable (fun p : P ↦ (p.1 : ℝ) ^ (-σ))) :
    Summable (fun ν : integers P ↦ (ν : ℝ) ^ (-σ)) := by
  classical
  let r : P → ℝ := fun p ↦ (p.1 : ℝ) ^ (-σ)
  have hr_pos : ∀ p : P, 0 < r p := fun p ↦
    Real.rpow_pos_of_pos (zero_lt_one.trans (hP p.2)) _
  have hr_lt : ∀ p : P, r p < 1 := fun p ↦
    Real.rpow_lt_one_of_one_lt_of_neg (hP p.2) (neg_lt_zero.mpr hσ)
  have hfin_big : {p : P | (1 : ℝ) / 2 ≤ r p}.Finite := by
    have hev := hsum.tendsto_cofinite_zero (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    rw [Filter.mem_map, Filter.mem_cofinite] at hev
    exact hev.subset fun p hp hlt ↦ not_lt_of_ge hp (Set.mem_Iio.mp hlt)
  let F₀ : Finset P := hfin_big.toFinset
  let M : ℝ := (∏ p ∈ F₀, (1 - r p)⁻¹) * Real.exp (2 * ∑' p : P, r p)
  have hprod_le_M : ∀ F : Finset P, ∏ p ∈ F, (1 - r p)⁻¹ ≤ M := fun F ↦ by
    rw [← prod_inter_mul_prod_sdiff F F₀]
    have h1 : ∏ p ∈ F ∩ F₀, (1 - r p)⁻¹ ≤ ∏ p ∈ F₀, (1 - r p)⁻¹ := by
      rw [← prod_inter_mul_prod_sdiff F₀ F, Finset.inter_comm F F₀]
      have hone : 1 ≤ ∏ p ∈ F₀ \ F, (1 - r p)⁻¹ := by
        simpa using finset_prod_le_prod_real (F₀ \ F) (fun _ _ ↦ zero_le_one) fun p _ ↦
          one_le_inv₀ (sub_pos.mpr (hr_lt p)) |>.mpr (by linarith [hr_pos p])
      exact le_mul_of_one_le_right
        (Finset.prod_nonneg fun p _ ↦ inv_nonneg.mpr (sub_pos.mpr (hr_lt p)).le) hone
    have h2 : ∏ p ∈ F \ F₀, (1 - r p)⁻¹ ≤ Real.exp (2 * ∑' p : P, r p) := by
      calc ∏ p ∈ F \ F₀, (1 - r p)⁻¹
          ≤ ∏ p ∈ F \ F₀, Real.exp (2 * r p) := by
            refine finset_prod_le_prod_real (F \ F₀)
              (fun p _ ↦ inv_nonneg.mpr (sub_pos.mpr (hr_lt p)).le) fun p hp ↦ ?_
            have hnot : ¬ ((1 : ℝ) / 2 ≤ r p) := fun hge ↦
              (Finset.mem_sdiff.mp hp).2 (hfin_big.mem_toFinset.mpr hge)
            have hinv : (1 - r p)⁻¹ ≤ 1 + 2 * r p := by
              rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr (hr_lt p))]
              nlinarith [hr_pos p]
            exact hinv.trans (by linarith [Real.add_one_le_exp (2 * r p)])
        _ = Real.exp (∑ p ∈ F \ F₀, 2 * r p) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (2 * ∑' p : P, r p) := by
            rw [← Finset.mul_sum]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (hsum.sum_le_tsum _ fun p _ ↦ (hr_pos p).le) zero_le_two)
    exact mul_le_mul h1 h2 (Finset.prod_nonneg fun p _ ↦ inv_nonneg.mpr (sub_pos.mpr (hr_lt p)).le)
      (Finset.prod_nonneg fun p _ ↦ inv_nonneg.mpr (sub_pos.mpr (hr_lt p)).le)
  have hsum_exp : Summable (fun e : P →₀ ℕ ↦ (factorizationMap P e : ℝ) ^ (-σ)) := by
    refine summable_of_sum_le (c := M) (fun e ↦ Real.rpow_nonneg
      (zero_lt_one.trans_le (one_le_of_mem_integers hP (factorizationMap P e).2)).le _)
      fun E ↦ ?_
    let F : Finset P := E.biUnion Finsupp.support
    let N : ℕ := 1 + E.sup (fun e ↦ e.support.sup e)
    have hlt_N : ∀ e : E, ∀ q : F, e.1 q.1 < N := fun ⟨e, heE⟩ ⟨q, _⟩ ↦ by
      by_cases hq : q ∈ e.support
      · have h1 : e q ≤ e.support.sup e := Finset.le_sup hq
        have h2 : e.support.sup e ≤ E.sup (fun e' ↦ e'.support.sup e') :=
          Finset.le_sup (f := fun e' : P →₀ ℕ ↦ e'.support.sup e') heE
        dsimp [N]; omega
      · rw [Finsupp.notMem_support_iff.mp hq]; dsimp [N]; omega
    let toBox : E → (F → Fin N) := fun e q ↦ ⟨e.1 q.1, hlt_N e q⟩
    have hinj : Function.Injective toBox := fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h ↦ by
      apply Subtype.ext; ext p
      by_cases hpF : p ∈ F
      · exact congrArg Fin.val (congrFun h ⟨p, hpF⟩)
      · have hp1 : p ∉ e₁.support := fun hm ↦ hpF (Finset.subset_biUnion_of_mem _ he₁ hm)
        have hp2 : p ∉ e₂.support := fun hm ↦ hpF (Finset.subset_biUnion_of_mem _ he₂ hm)
        rw [Finsupp.notMem_support_iff.mp hp1, Finsupp.notMem_support_iff.mp hp2]
    have hval_eq : ∀ e : E,
        (factorizationMap P e.1 : ℝ) ^ (-σ) = ∏ q : F, (r q.1) ^ ((toBox e q) : ℕ) := fun e ↦ by
      rw [coe_factorizationMap, Finsupp.prod,
        finset_prod_rpow_of_pos _ _ (fun p _ ↦ pow_pos (zero_lt_one.trans (hP p.2)) _) (-σ)]
      have hsub : e.1.support ⊆ F := Finset.subset_biUnion_of_mem _ e.2
      have hterm : ∀ p : P, (p.1 ^ e.1 p) ^ (-σ) = (r p) ^ (e.1 p) := fun p ↦ by
        have hp0 : 0 ≤ p.1 := (zero_lt_one.trans (hP p.2)).le
        rw [← Real.rpow_natCast p.1, ← Real.rpow_mul hp0, mul_comm, Real.rpow_mul hp0,
          Real.rpow_natCast]
      simp_rw [hterm]
      rw [Finset.prod_subset hsub (fun p _ hp ↦ by
        rw [Finsupp.notMem_support_iff.mp hp, pow_zero])]
      exact (Finset.prod_coe_sort F (fun p ↦ (r p) ^ (e.1 p))).symm
    calc ∑ e ∈ E, (factorizationMap P e : ℝ) ^ (-σ)
        = ∑ e : E, (factorizationMap P e.1 : ℝ) ^ (-σ) := (Finset.sum_coe_sort E _).symm
      _ = ∑ e : E, ∏ q : F, (r q.1) ^ ((toBox e q) : ℕ) := Fintype.sum_congr _ _ hval_eq
      _ = ∑ f ∈ Finset.univ.image toBox, ∏ q : F, (r q.1) ^ ((f q) : ℕ) :=
          (Finset.sum_image (s := Finset.univ)
            (f := fun f : F → Fin N ↦ ∏ q : F, (r q.1) ^ ((f q) : ℕ))
            fun _ _ _ _ h ↦ hinj h).symm
      _ ≤ ∑ f : F → Fin N, ∏ q : F, (r q.1) ^ ((f q) : ℕ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦
            Finset.prod_nonneg fun q _ ↦ pow_nonneg (hr_pos q.1).le _
      _ = ∏ q : F, ∑ k : Fin N, (r q.1) ^ (k : ℕ) :=
          (Fintype.prod_sum (fun (q : F) (k : Fin N) ↦ (r q.1) ^ (k : ℕ))).symm
      _ ≤ ∏ q : F, (1 - r q.1)⁻¹ := by
          refine finset_prod_le_prod_real Finset.univ
            (fun q _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg (hr_pos q.1).le _) fun q _ ↦ ?_
          rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (r q.1) ^ k) N, ← one_div,
            le_div_iff₀ (sub_pos.mpr (hr_lt q.1)), geom_sum_mul_neg]
          linarith [pow_nonneg (hr_pos q.1).le N]
      _ = ∏ p ∈ F, (1 - r p)⁻¹ := Finset.prod_coe_sort F (fun p ↦ (1 - r p)⁻¹)
      _ ≤ M := hprod_le_M F
  have hsurj : Function.Surjective (factorizationMap P) := by
    rintro ⟨x, hx⟩
    have hx' : x ∈ Submonoid.closure (Set.range (Subtype.val : P → ℝ)) := by
      simpa [Subtype.range_coe] using hx
    obtain ⟨e, rfl⟩ := Submonoid.exists_finsupp_of_mem_closure_range (Subtype.val : P → ℝ) x hx'
    exact ⟨e, factorizationMap_def P e⟩
  refine (hsum_exp.comp_injective (Function.injective_surjInv hsurj)).congr fun ν ↦ ?_
  dsimp only [Function.comp_def]
  rw [Function.surjInv_eq hsurj ν]

/-- The Beurling zeta abscissa of $\{\mathrm{liNode}(k + 1) : k \in \mathbb{N}\}$ is at most $1$. -/
theorem zetaAbscissa_range_liNode_succ_le_one :
    zetaAbscissa (Set.range fun k : ℕ ↦ liNode (k + 1)) ≤ 1 := by
  let P : Set ℝ := Set.range fun k : ℕ ↦ liNode (k + 1)
  have hP1 : ∀ ⦃p : ℝ⦄, p ∈ P → 1 < p := by
    rintro _ ⟨k, rfl⟩
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
      (two_lt_liNode_one.le.trans (strictMono_liNode.monotone (Nat.le_add_left 1 k)))
  have hinj : Function.Injective (fun k : ℕ ↦ liNode (k + 1)) :=
    strictMono_liNode.injective.comp (add_left_injective 1)
  rw [zetaAbscissa_def]
  refine le_of_forall_gt_imp_ge_of_dense fun x hx ↦ ?_
  obtain ⟨σ, h1σ, hσx⟩ := EReal.exists_between_coe_real hx
  have hσ1 : 1 < σ := EReal.coe_lt_coe_iff.mp h1σ
  have hsum_P : Summable (fun p : P ↦ (p.1 : ℝ) ^ (-σ)) :=
    (Equiv.ofInjective _ hinj).summable_iff.mp (summable_liNode_succ_rpow_neg hσ1)
  exact (sInf_le (Set.mem_image_of_mem _
    (summable_integers_rpow_of_summable_primes hP1 (by linarith) hsum_P))).trans hσx.le

/-- Global upper bound $\mathrm{modLi}(x) \le 3 x / \log x$ for all $x > 1$. -/
theorem modLi_le_three_mul_div_log_of_one_lt {x : ℝ} (hx : 1 < x) :
    modLi x ≤ 3 * x / Real.log x := by
  rcases le_or_gt (Real.exp 2) x with hge | hlt
  · exact modLi_le_three_mul_div_log hge
  · have hlog_pos : 0 < Real.log x := Real.log_pos hx
    have hlog_le : Real.log x ≤ 2 := by
      simpa [Real.log_exp] using Real.log_le_log (zero_lt_one.trans hx) hlt.le
    calc modLi x ≤ x - 1 := modLi_le_sub_one hx.le
      _ ≤ 3 * x / Real.log x := by
          rw [le_div_iff₀ hlog_pos]
          nlinarith

/-! ### 2. Infinite Product Probability Space and Borel--Cantelli Summability -/

/-- The probability measure on $(\mathrm{liNode}(n + 1), \mathrm{liNode}(n + 2)]$ with density
$\mathrm{modLiIntegrand}(u)$ with respect to Lebesgue measure. -/
noncomputable def liNodeMeasure (n : ℕ) : Measure ℝ :=
  volume.withDensity (Set.indicator (Set.Ioc (liNode (n + 1)) (liNode (n + 2)))
    (fun u ↦ ENNReal.ofReal (modLiIntegrand u)))

/-- Definitional unfolding of `liNodeMeasure`. -/
theorem liNodeMeasure_def (n : ℕ) :
    liNodeMeasure n =
      volume.withDensity (Set.indicator (Set.Ioc (liNode (n + 1)) (liNode (n + 2)))
        (fun u ↦ ENNReal.ofReal (modLiIntegrand u))) := by rfl

/-- Evaluation of `liNodeMeasure n` on a measurable set $s \subseteq \mathbb{R}$ as the
Lebesgue integral of `modLiIntegrand` over
$s \cap (\mathrm{liNode}(n + 1), \mathrm{liNode}(n + 2)]$. -/
theorem liNodeMeasure_apply {n : ℕ} {s : Set ℝ} (hs : MeasurableSet s) :
    liNodeMeasure n s =
      ∫⁻ u in s ∩ Set.Ioc (liNode (n + 1)) (liNode (n + 2)),
        ENNReal.ofReal (modLiIntegrand u) ∂volume := by
  rw [liNodeMeasure_def, withDensity_apply _ hs, lintegral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Set.inter_comm]

/-- Each `liNodeMeasure` is dominated by Lebesgue `volume`. -/
theorem liNodeMeasure_le_volume (n : ℕ) : liNodeMeasure n ≤ volume := by
  rw [Measure.le_iff]
  intro s hs
  rw [liNodeMeasure_def, withDensity_apply _ hs]
  calc ∫⁻ u in s, (Set.Ioc (liNode (n + 1)) (liNode (n + 2))).indicator
        (fun u ↦ ENNReal.ofReal (modLiIntegrand u)) u ∂volume
      ≤ ∫⁻ _ in s, (1 : ℝ≥0∞) ∂volume := setLIntegral_mono' hs fun u _ ↦ by
        by_cases hu : u ∈ Set.Ioc (liNode (n + 1)) (liNode (n + 2))
        · rw [Set.indicator_of_mem hu, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal
            (modLiIntegrand_le_one ((one_le_liNode (n + 1)).trans hu.1.le))
        · simp [Set.indicator_of_notMem hu]
    _ = volume s := by simp

/-- Outside $(\mathrm{liNode}(n + 1), \mathrm{liNode}(n + 2)]$, `liNodeMeasure n`
vanishes. -/
@[simp, grind =]
theorem liNodeMeasure_compl_Ioc (n : ℕ) :
    liNodeMeasure n (Set.Ioc (liNode (n + 1)) (liNode (n + 2)))ᶜ = 0 := by
  rw [liNodeMeasure_apply measurableSet_Ioc.compl, Set.compl_inter_self, Measure.restrict_empty,
    lintegral_zero_measure]

/-- Cumulative distribution formula for `liNodeMeasure n`: for every
$x \in [\mathrm{liNode}(n + 1), \mathrm{liNode}(n + 2)]$, the measure of
$(\mathrm{liNode}(n + 1), x]$ equals $\mathrm{ENNReal.ofReal}(\mathrm{modLi}(x) - (n + 1))$. -/
theorem liNodeMeasure_Ioc_of_mem_Icc {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (liNode (n + 1)) (liNode (n + 2))) :
    liNodeMeasure n (Set.Ioc (liNode (n + 1)) x) =
      ENNReal.ofReal (modLi x - (n + 1 : ℝ)) := by
  let S : Set ℝ := Set.Ioc (liNode (n + 1)) x
  have hsub : S ⊆ Set.Ioc (liNode (n + 1)) (liNode (n + 2)) :=
    Set.Ioc_subset_Ioc_right hx.2
  rw [liNodeMeasure_apply measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
  have hcont : ContinuousOn modLiIntegrand (Set.Icc (liNode (n + 1)) x) :=
    continuousOn_modLiIntegrand.mono fun u hu ↦
      Set.mem_Ioi.mpr ((liNode_pos (n + 1)).trans_le hu.1)
  have hint : IntegrableOn modLiIntegrand S volume :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnonneg : 0 ≤ᵐ[volume.restrict S] modLiIntegrand :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu ↦
      (modLiIntegrand_pos ((liNode_pos (n + 1)).trans hu.1)).le)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    ← intervalIntegral.integral_of_le hx.1]
  have hi1 : IntervalIntegrable modLiIntegrand volume 1 (liNode (n + 1)) :=
    intervalIntegrable_modLiIntegrand (liNode_pos (n + 1))
  have hi2 : IntervalIntegrable modLiIntegrand volume (liNode (n + 1)) x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mpr hint
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  rw [← modLi_eq_integral_modLiIntegrand, ← modLi_eq_integral_modLiIntegrand,
    modLi_liNode] at hadd
  have heq : (∫ u in liNode (n + 1)..x, modLiIntegrand u) = modLi x - (n + 1 : ℝ) := by
    push_cast at hadd; linarith
  rw [heq]

/-- `liNodeMeasure n` assigns unit mass to its supporting interval
$(\mathrm{liNode}(n + 1), \mathrm{liNode}(n + 2)]$. -/
@[simp, grind =]
theorem liNodeMeasure_Ioc_self (n : ℕ) :
    liNodeMeasure n (Set.Ioc (liNode (n + 1)) (liNode (n + 2))) = 1 := by
  rw [liNodeMeasure_Ioc_of_mem_Icc ⟨(strictMono_liNode (Nat.lt_succ_self (n + 1))).le, le_rfl⟩,
    modLi_liNode]
  have hsub : ((n + 2 : ℕ) : ℝ) - (n + 1 : ℝ) = 1 := by push_cast; ring
  rw [hsub, ENNReal.ofReal_one]

/-- Each `liNodeMeasure` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureLiNodeMeasure (n : ℕ) :
    IsProbabilityMeasure (liNodeMeasure n) where
  measure_univ := by
    let S : Set ℝ := Set.Ioc (liNode (n + 1)) (liNode (n + 2))
    rw [← Set.union_compl_self S,
      measure_union (Disjoint.symm disjoint_compl_left) measurableSet_Ioc.compl]
    simp

/-- Each `liNodeMeasure` has null singletons (no atoms). -/
instance instNullSingletonClassLiNodeMeasure (n : ℕ) :
    NullSingletonClass (liNodeMeasure n) where
  measure_singleton x :=
    nonpos_iff_eq_zero.mp ((liNodeMeasure_le_volume n {x}).trans_eq (measure_singleton x))

/-- Outside the open interval $(\mathrm{liNode}(n + 1), \mathrm{liNode}(n + 2))$,
`liNodeMeasure n` vanishes. -/
@[simp, grind =]
theorem liNodeMeasure_compl_Ioo (n : ℕ) :
    liNodeMeasure n (Set.Ioo (liNode (n + 1)) (liNode (n + 2)))ᶜ = 0 := by
  let a := liNode (n + 1)
  let b := liNode (n + 2)
  have hsub : (Set.Ioo a b)ᶜ ⊆ (Set.Ioc a b)ᶜ ∪ {b} := fun u hu ↦ by
    simp only [Set.mem_compl_iff, Set.mem_Ioo, Set.mem_union, Set.mem_Ioc,
      Set.mem_singleton_iff] at hu ⊢
    by_cases hub : u = b
    · exact Or.inr hub
    · exact Or.inl fun h ↦ hu ⟨h.1, lt_of_le_of_ne h.2 hub⟩
  exact measure_mono_null hsub (measure_union_null (liNodeMeasure_compl_Ioc n)
    (measure_singleton b))

/-- `liNodeMeasure n` assigns unit mass to the open interval
$(\mathrm{liNode}(n + 1), \mathrm{liNode}(n + 2))$. -/
@[simp, grind =]
theorem liNodeMeasure_Ioo_self (n : ℕ) :
    liNodeMeasure n (Set.Ioo (liNode (n + 1)) (liNode (n + 2))) = 1 := by
  let S : Set ℝ := Set.Ioo (liNode (n + 1)) (liNode (n + 2))
  have huniv : liNodeMeasure n Set.univ = 1 := measure_univ
  rw [← Set.union_compl_self S,
    measure_union (Disjoint.symm disjoint_compl_left) measurableSet_Ioo.compl] at huniv
  simpa [S] using huniv

/-- `liNodeMeasure n` assigns unit mass to the closed interval
$[\mathrm{liNode}(n + 1), \mathrm{liNode}(n + 2)]$. -/
@[simp, grind =]
theorem liNodeMeasure_Icc_self (n : ℕ) :
    liNodeMeasure n (Set.Icc (liNode (n + 1)) (liNode (n + 2))) = 1 := by
  refine le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) ?_
  exact (liNodeMeasure_Ioc_self n).symm.le.trans (measure_mono Set.Ioc_subset_Icc_self)

/-- Bochner integral with respect to `liNodeMeasure n` as an interval integral on
$[\mathrm{liNode}(n + 1), \mathrm{liNode}(n + 2)]$. -/
theorem integral_liNodeMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : ℝ → E) :
    ∫ u, f u ∂liNodeMeasure n =
      ∫ u in liNode (n + 1)..liNode (n + 2), modLiIntegrand u • f u := by
  let S : Set ℝ := Set.Ioc (liNode (n + 1)) (liNode (n + 2))
  have hnonneg : ∀ u : ℝ, 0 ≤ S.indicator modLiIntegrand u := fun u ↦
    Set.indicator_nonneg (s := S)
      (fun _ hv ↦ (modLiIntegrand_pos ((liNode_pos (n + 1)).trans hv.1)).le) u
  let g : ℝ → ℝ≥0 := fun u ↦ Real.toNNReal (S.indicator modLiIntegrand u)
  have hg_meas : Measurable g :=
    measurable_real_toNNReal.comp (measurable_modLiIntegrand.indicator measurableSet_Ioc)
  have hdens : liNodeMeasure n = volume.withDensity (fun u ↦ (g u : ℝ≥0∞)) := by
    rw [liNodeMeasure_def]
    congr 1; ext u
    by_cases hu : u ∈ S
    · simp [g, S, Set.indicator_of_mem hu, ENNReal.ofReal]
    · simp [g, S, Set.indicator_of_notMem hu]
  rw [hdens, integral_withDensity_eq_integral_smul hg_meas f,
    intervalIntegral.integral_of_le (strictMono_liNode (Nat.lt_succ_self (n + 1))).le]
  have hsmul : (fun u : ℝ ↦ g u • f u) = S.indicator (fun u ↦ modLiIntegrand u • f u) := by
    ext u
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hnonneg u)]
    by_cases hu : u ∈ S <;> simp [hu]
  rw [hsmul, integral_indicator measurableSet_Ioc]

/-- Almost surely under `Measure.infinitePi liNodeMeasure`, every coordinate $\omega(n)$ lies
strictly inside $(\mathrm{liNode}(n + 1), \mathrm{liNode}(n + 2))$. -/
theorem ae_mem_Ioo_liNode_infinitePi :
    ∀ᵐ ω ∂Measure.infinitePi liNodeMeasure,
      ∀ n : ℕ, liNode (n + 1) < ω n ∧ ω n < liNode (n + 2) := by
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  have heq : {ω : ℕ → ℝ | ¬ (liNode (n + 1) < ω n ∧ ω n < liNode (n + 2))} =
      (fun ω : ℕ → ℝ ↦ ω n) ⁻¹' (Set.Ioo (liNode (n + 1)) (liNode (n + 2)))ᶜ := rfl
  rw [heq, ← Measure.map_apply (measurable_pi_apply n) measurableSet_Ioo.compl,
    Measure.infinitePi_map_eval liNodeMeasure n]
  exact liNodeMeasure_compl_Ioo n

/-- Under `Measure.infinitePi liNodeMeasure`, for any coordinate $N \in \mathbb{N}$,
measurable center $c : (\mathrm{Finset.range}(N) \to \mathbb{R}) \to \mathbb{R}$ depending only on
coordinates $< N$, and radius $r \in \mathbb{R}$, the probability that $\omega(N)$ lies in
$[c(\omega|_{< N}) - r, c(\omega|_{< N}) + r]$ is at most $\mathrm{ENNReal.ofReal}(2 r)$. -/
theorem measure_eval_mem_Icc_le (N : ℕ)
    (c : (Finset.range N → ℝ) → ℝ) (hc : Measurable c) (r : ℝ) :
    (Measure.infinitePi liNodeMeasure)
      {ω : ℕ → ℝ | ω N ∈ Set.Icc (c ((Finset.range N).restrict ω) - r)
        (c ((Finset.range N).restrict ω) + r)} ≤ ENNReal.ofReal (2 * r) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi liNodeMeasure
  let I : Finset ℕ := Finset.range N
  let X : (ℕ → ℝ) → ℝ := fun ω ↦ c (I.restrict ω)
  let Y : (ℕ → ℝ) → ℝ := fun ω ↦ ω N
  have hX : Measurable X := hc.comp (measurable_restrict I)
  have hY : Measurable Y := measurable_pi_apply N
  have hiindep : iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i) P :=
    iIndepFun_infinitePi (P := liNodeMeasure) (fun _ ↦ measurable_id)
  have hindep_fin := hiindep.indepFun_finset I {N}
    (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) (fun _ ↦ measurable_pi_apply _)
  have hindep : IndepFun X Y P := by
    let jN : ({N} : Finset ℕ) := ⟨N, Finset.mem_singleton_self N⟩
    change IndepFun (c ∘ fun a (i : I) ↦ a i.1)
      ((fun f : ({N} : Finset ℕ) → ℝ ↦ f jN) ∘ fun a (j : ({N} : Finset ℕ)) ↦ a j.1) P
    exact hindep_fin.comp hc (measurable_pi_apply jN)
  let T : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 - r ≤ q.2} ∩ {q : ℝ × ℝ | q.2 ≤ q.1 + r}
  have hT : MeasurableSet T :=
    (isClosed_le (by fun_prop) (by fun_prop)).measurableSet.inter
      (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have hev : {ω : ℕ → ℝ | ω N ∈ Set.Icc (X ω - r) (X ω + r)} =
      (fun ω ↦ (X ω, Y ω)) ⁻¹' T := by
    ext ω; simp only [T, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_preimage, Set.mem_inter_iff, Y]
  rw [hev, ← Measure.map_apply (hX.prodMk hY) hT,
    hindep.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
    Measure.prod_apply hT, Measure.infinitePi_map_eval liNodeMeasure N]
  calc ∫⁻ x, liNodeMeasure N (Prod.mk x ⁻¹' T) ∂(P.map X)
      ≤ ∫⁻ _, ENNReal.ofReal (2 * r) ∂(P.map X) := by
        refine lintegral_mono fun x ↦ ?_
        have hslice : Prod.mk x ⁻¹' T = Set.Icc (x - r) (x + r) := by ext y; simp [T]
        rw [hslice]
        exact (liNodeMeasure_le_volume N _).trans_eq (by
          rw [Real.volume_Icc, show (x + r) - (x - r) = 2 * r by ring])
    _ = ENNReal.ofReal (2 * r) := by
        rw [lintegral_const, Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ,
          measure_univ, mul_one]

/-- Almost surely under `Measure.infinitePi liNodeMeasure`, the logarithms $\log(\omega(n))$ are
$\mathbb{Q}$-linearly independent. -/
theorem ae_linearIndependent_log_infinitePi :
    ∀ᵐ ω ∂Measure.infinitePi liNodeMeasure,
      LinearIndependent ℚ (fun n : ℕ ↦ Real.log (ω n)) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi liNodeMeasure
  have hnull : ∀ l : {l : ℕ →₀ ℚ // l ≠ 0},
      ∀ᵐ ω ∂P, Finsupp.linearCombination ℚ (fun n : ℕ ↦ Real.log (ω n)) l.1 ≠ 0 ∨
        ¬ (∀ n : ℕ, 0 < ω n) := fun ⟨l, hl⟩ ↦ by
    let N : ℕ := l.support.max' (Finsupp.support_nonempty_iff.mpr hl)
    have hN_mem : N ∈ l.support := Finset.max'_mem _ _
    have hlN : (l N : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hN_mem)
    let c : (Finset.range N → ℝ) → ℝ := fun v ↦
      Real.exp (-(l N : ℝ)⁻¹ * ∑ i : Finset.range N, (l i.1 : ℝ) * Real.log (v i))
    have hc : Measurable c := by fun_prop
    have h0 : P {ω : ℕ → ℝ | ω N = c ((Finset.range N).restrict ω)} = 0 := by
      have hle := measure_eval_mem_Icc_le N c hc 0
      simpa using hle
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) h0
    push Not at hω
    obtain ⟨hcomb, hpos⟩ := hω
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hcomb
    simp_rw [Rat.smul_def] at hcomb
    rw [← Finset.insert_erase hN_mem, Finset.sum_insert (Finset.notMem_erase N _)] at hcomb
    have herase_sub : l.support.erase N ⊆ Finset.range N := fun i hi ↦ by
      rw [Finset.mem_range]
      exact lt_of_le_of_ne (Finset.le_max' _ _ (Finset.mem_of_mem_erase hi))
        (Finset.ne_of_mem_erase hi)
    have hsum_eq : ∑ i ∈ l.support.erase N, (l i : ℝ) * Real.log (ω i) =
        ∑ i : Finset.range N, (l i.1 : ℝ) * Real.log (ω i.1) := by
      rw [Finset.sum_subset herase_sub (fun i hi hni ↦ by
        have hi_ne : i ≠ N := (Finset.mem_range.mp hi).ne
        have hns : i ∉ l.support := fun hs ↦ hni (Finset.mem_erase.mpr ⟨hi_ne, hs⟩)
        rw [Finsupp.notMem_support_iff.mp hns, Rat.cast_zero, zero_mul])]
      exact (Finset.sum_coe_sort (Finset.range N)
        (fun i ↦ (l i : ℝ) * Real.log (ω i))).symm
    rw [hsum_eq] at hcomb
    have hlog : Real.log (ω N) =
        -(l N : ℝ)⁻¹ * ∑ i : Finset.range N, (l i.1 : ℝ) * Real.log (ω i.1) := by
      apply mul_left_cancel₀ hlN
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hlN, neg_one_mul]
      linarith
    have hexp := congrArg Real.exp hlog
    rw [Real.exp_log (hpos N)] at hexp
    exact hexp
  filter_upwards [ae_mem_Ioo_liNode_infinitePi, ae_all_iff.mpr hnull] with ω hIoo hlin
  rw [linearIndependent_iff]
  intro l hcomb
  by_contra hl
  rcases hlin ⟨l, hl⟩ with hne | hnotpos
  · exact hne hcomb
  · exact hnotpos fun n ↦ (liNode_pos (n + 1)).trans (hIoo n).1

/-- Almost surely under `Measure.infinitePi liNodeMeasure`, the sample sequence $\omega$ is a
Beurling prime sequence. -/
theorem ae_isPrimeSeq_infinitePi :
    ∀ᵐ ω ∂Measure.infinitePi liNodeMeasure, IsPrimeSeq ω := by
  filter_upwards [ae_mem_Ioo_liNode_infinitePi, ae_linearIndependent_log_infinitePi]
    with ω hIoo hlin
  refine ⟨fun m n hmn ↦ ?_, ?_, ?_, hlin⟩
  · exact ((hIoo m).2.trans_le (strictMono_liNode.monotone (by omega : m + 2 ≤ n + 1))).trans
      (hIoo n).1
  · exact lt_trans (by norm_num : (1 : ℝ) < 2) (two_lt_liNode_one.trans (hIoo 0).1)
  · exact tendsto_atTop_mono (fun n ↦ (hIoo n).1.le)
      (tendsto_liNode_atTop.comp (tendsto_add_atTop_nat 1))

end Papers.arxiv_2301_11782
