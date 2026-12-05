module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daylen K. Thimm, "Most Iterations of
   Projections Converge", arXiv:2311.04663, https://arxiv.org/abs/2311.04663. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Monotone

/-!
# Gauge Function for $\phi$-Lower Porosity

Defines the inverse gauge function $\psi(t) = t^{1/t}$ and its inverse gauge function
$\phi : (0, 1) \to (0, 1)$, establishing the monotonicity, boundary behavior, convexity of
$\psi$ on $(0, 1/3)$, concavity of $\phi$ on $(0, 1/27)$, and the dyadic floor bound used
in the $\phi$-porosity estimate.

## Main declarations

- `Papers.arxiv_2311_04663.gaugeInv`: the inverse gauge function $\psi(t) = t^{1/t}$.
- `Papers.arxiv_2311_04663.hasDerivAt_gaugeInv`: first derivative
  $\psi'(t) = t^{1/t - 2}(1 - \log t)$.
- `Papers.arxiv_2311_04663.bijOn_gaugeInv_Ioo`: $\psi$ maps $(0, 1)$ bijectively onto $(0, 1)$.
- `Papers.arxiv_2311_04663.convexOn_gaugeInv_third`: $\psi$ is convex on $(0, 1/3)$.
- `Papers.arxiv_2311_04663.gauge`: the inverse gauge function $\phi$ on $(0, 1)$.
- `Papers.arxiv_2311_04663.strictMonoOn_gauge`: $\phi$ is strictly increasing on $(0, 1/27)$.
- `Papers.arxiv_2311_04663.concaveOn_gauge`: $\phi$ is concave on $(0, 1/27)$.
- `Papers.arxiv_2311_04663.tendsto_gauge_zero`: $\lim_{s \to 0^+} \phi(s) = 0$.
- `Papers.arxiv_2311_04663.gaugeInv_le_two_pow_neg_floor`: the bound
  $\psi(\varepsilon) \le 2^{-\lfloor -\log_2(\varepsilon)/\varepsilon \rfloor}$ for
  $\varepsilon \in (0, 1)$.

## Source correspondence

- `arXiv:2311.04663`, Section 2.2 (definition of $\phi$ and $\phi^{-1}(t) = t^{1/t}$).
- `arXiv:2311.04663`, Proof of `lem:AM_phi_porous` (dyadic floor estimate for $\phi^{-1}$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_04663

open scoped Topology

/-- The inverse gauge function $\psi(t) = t^{1/t}$ on $\mathbb{R}$. -/
@[expose]
noncomputable def gaugeInv (t : ℝ) : ℝ :=
  t ^ (1 / t)

/-- Unapplied definitional equation for `gaugeInv`. -/
theorem gaugeInv_def : gaugeInv = fun t : ℝ ↦ t ^ (1 / t) :=
  rfl

/-- Evaluation of `gaugeInv` at a point. -/
@[simp]
theorem gaugeInv_apply (t : ℝ) : gaugeInv t = t ^ (1 / t) :=
  rfl

/-- `gaugeInv t` is strictly positive whenever `0 < t`. -/
theorem gaugeInv_pos {t : ℝ} (ht : 0 < t) : 0 < gaugeInv t :=
  Real.rpow_pos_of_pos ht (1 / t)

/-- Value of `gaugeInv` at `1`. -/
theorem gaugeInv_one : gaugeInv 1 = 1 := by
  simp

/-- Value of `gaugeInv` at `1 / 3`. -/
theorem gaugeInv_third : gaugeInv (1 / 3) = 1 / 27 := by
  have h1 : (1 : ℝ) / (1 / 3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  rw [gaugeInv_apply, h1, Real.rpow_natCast]
  norm_num

/-- On `(0, 1)`, `gaugeInv t` lies strictly below `t`. -/
theorem gaugeInv_lt_self {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : gaugeInv t < t := by
  have h : t ^ (1 / t) < t ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt ht0 ht1 (one_lt_one_div ht0 ht1)
  simpa using h

/-- First derivative of `gaugeInv` at `t > 0`: $\psi'(t) = t^{1/t - 2}(1 - \log t)$. -/
theorem hasDerivAt_gaugeInv {t : ℝ} (ht : 0 < t) :
    HasDerivAt gaugeInv (t ^ (1 / t - 2) * (1 - Real.log t)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (1 / x))
      (1 * (1 / t) * t ^ (1 / t - 1) + (-(t ^ 2)⁻¹) * t ^ (1 / t) * Real.log t) t := by
    simpa only [one_div] using
      HasDerivAt.rpow (hasDerivAt_id' t) (hasDerivAt_inv ht.ne') ht
  have hval : 1 * (1 / t) * t ^ (1 / t - 1) + (-(t ^ 2)⁻¹) * t ^ (1 / t) * Real.log t =
      t ^ (1 / t - 2) * (1 - Real.log t) := by
    have ha : t ^ (1 / t - 1) = t ^ (1 / t - 2) * t := by
      have h : 1 / t - 1 = (1 / t - 2) + 1 := by ring
      rw [h, Real.rpow_add ht, Real.rpow_one]
    have hb : t ^ (1 / t) = t ^ (1 / t - 2) * t ^ (2 : ℝ) := by
      have h : 1 / t = (1 / t - 2) + 2 := by ring
      conv_lhs => rw [h, Real.rpow_add ht]
    rw [ha, hb]
    have ht0 : t ≠ 0 := ht.ne'
    have h2 : t ^ (2 : ℝ) = t ^ (2 : ℕ) := Real.rpow_natCast t 2
    rw [h2]
    field_simp
    ring
  rwa [hval] at h1

/-- `gaugeInv` is differentiable at every `t > 0`. -/
theorem differentiableAt_gaugeInv {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ gaugeInv t :=
  (hasDerivAt_gaugeInv ht).differentiableAt

/-- `gaugeInv` is differentiable on `(0, ∞)`. -/
theorem differentiableOn_gaugeInv_Ioi : DifferentiableOn ℝ gaugeInv (Set.Ioi 0) :=
  fun _ ht ↦ (differentiableAt_gaugeInv ht).differentiableWithinAt

/-- `gaugeInv` is continuous on `(0, ∞)`. -/
theorem continuousOn_gaugeInv_Ioi : ContinuousOn gaugeInv (Set.Ioi 0) :=
  differentiableOn_gaugeInv_Ioi.continuousOn

/-- `gaugeInv` is continuous on `(0, 1)`. -/
theorem continuousOn_gaugeInv : ContinuousOn gaugeInv (Set.Ioo 0 1) :=
  continuousOn_gaugeInv_Ioi.mono Set.Ioo_subset_Ioi_self

/-- Formula for `deriv gaugeInv t` at `t > 0`. -/
theorem deriv_gaugeInv {t : ℝ} (ht : 0 < t) :
    deriv gaugeInv t = t ^ (1 / t - 2) * (1 - Real.log t) :=
  (hasDerivAt_gaugeInv ht).deriv

/-- `deriv gaugeInv t` is strictly positive on `(0, 1)`. -/
theorem deriv_gaugeInv_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 0 < deriv gaugeInv t := by
  rw [deriv_gaugeInv ht0]
  have hlog : Real.log t < 0 := Real.log_neg ht0 ht1
  exact mul_pos (Real.rpow_pos_of_pos ht0 _) (by linarith)

/-- `gaugeInv` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_gaugeInv : StrictMonoOn gaugeInv (Set.Ioo 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Ioo 0 1) continuousOn_gaugeInv
    (by rw [interior_Ioo]; exact fun _ ht ↦ deriv_gaugeInv_pos ht.1 ht.2)

/-- Right-hand limit of `gaugeInv` at `0` is `0`. -/
theorem tendsto_gaugeInv_zero : Filter.Tendsto gaugeInv (𝓝[>] 0) (𝓝 0) := by
  have hlog : Filter.Tendsto (fun t : ℝ ↦ -Real.log t) (𝓝[>] 0) Filter.atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hprod : Filter.Tendsto (fun t : ℝ ↦ -Real.log t * t⁻¹) (𝓝[>] 0) Filter.atTop :=
    Filter.Tendsto.atTop_mul_atTop₀ hlog tendsto_inv_nhdsGT_zero
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (Real.log t * (1 / t))) (𝓝[>] 0) (𝓝 0) := by
    have hneg : Filter.Tendsto (fun t : ℝ ↦ Real.log t * (1 / t)) (𝓝[>] 0) Filter.atBot := by
      have h1 : Filter.Tendsto (fun t : ℝ ↦ -(-Real.log t * t⁻¹)) (𝓝[>] 0) Filter.atBot :=
        Filter.tendsto_neg_atTop_atBot.comp hprod
      refine h1.congr fun t ↦ ?_
      ring
    exact Real.tendsto_exp_atBot.comp hneg
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [gaugeInv_apply, Real.rpow_def_of_pos ht]

/-- `gaugeInv` maps `(0, 1)` bijectively onto `(0, 1)`. -/
theorem bijOn_gaugeInv_Ioo : Set.BijOn gaugeInv (Set.Ioo 0 1) (Set.Ioo 0 1) := by
  refine ⟨fun t ht ↦ ⟨gaugeInv_pos ht.1, (gaugeInv_lt_self ht.1 ht.2).trans ht.2⟩,
    strictMonoOn_gaugeInv.injOn, fun s hs ↦ ?_⟩
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), gaugeInv a < s :=
    tendsto_gaugeInv_zero.eventually (gt_mem_nhds hs.1)
  rw [eventually_nhdsWithin_iff, eventually_nhds_iff] at hev
  obtain ⟨U, hU_sub, hU_open, h0U⟩ := hev
  obtain ⟨δ, hδ0, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  let a : ℝ := min (δ / 2) (1 / 2)
  have ha0 : 0 < a := lt_min (half_pos hδ0) (by norm_num)
  have ha1 : a < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ha_ball : a ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ha0]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ0)
  have haU : a ∈ U := hball ha_ball
  have ha_lt : gaugeInv a < s := hU_sub a haU ha0
  have hcont : ContinuousOn gaugeInv (Set.Icc a 1) :=
    continuousOn_gaugeInv_Ioi.mono fun x hx ↦ lt_of_lt_of_le ha0 hx.1
  have hivt := intermediate_value_Ioo (le_of_lt ha1) hcont
    ⟨ha_lt, by simpa [gaugeInv_one] using hs.2⟩
  obtain ⟨t, ht, hts⟩ := hivt
  exact ⟨t, ⟨lt_trans ha0 ht.1, ht.2⟩, hts⟩

/-- `gaugeInv` maps `(0, 1 / 3)` bijectively onto `(0, 1 / 27)`. -/
theorem bijOn_gaugeInv_third :
    Set.BijOn gaugeInv (Set.Ioo 0 (1 / 3)) (Set.Ioo 0 (1 / 27)) := by
  have hthird_mem : (1 / 3 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨fun t ht ↦ ?_,
    strictMonoOn_gaugeInv.injOn.mono (Set.Ioo_subset_Ioo_right (by norm_num)),
    fun s hs ↦ ?_⟩
  · refine ⟨gaugeInv_pos ht.1, ?_⟩
    rw [← gaugeInv_third]
    exact strictMonoOn_gaugeInv ⟨ht.1, ht.2.trans (by norm_num)⟩ hthird_mem ht.2
  · obtain ⟨t, ht01, hts⟩ := bijOn_gaugeInv_Ioo.surjOn ⟨hs.1, hs.2.trans (by norm_num)⟩
    refine ⟨t, ⟨ht01.1, ?_⟩, hts⟩
    by_contra! hle
    have hmono : gaugeInv (1 / 3) ≤ gaugeInv t :=
      strictMonoOn_gaugeInv.monotoneOn hthird_mem ht01 hle
    rw [gaugeInv_third, hts] at hmono
    linarith [hs.2]

/-- Second derivative of `gaugeInv` at `t > 0`:
$\psi''(t) = t^{1/t - 4}(-3t + (\log t)^2 + 2(t - 1)\log t + 1)$. -/
theorem hasDerivAt_deriv_gaugeInv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv gaugeInv)
      (t ^ (1 / t - 4) * (-3 * t + (Real.log t) ^ 2 + 2 * (t - 1) * Real.log t + 1)) t := by
  have hu : HasDerivAt (fun x : ℝ ↦ x ^ (1 / x - 2))
      (1 * (1 / t - 2) * t ^ (1 / t - 2 - 1) +
        (-(t ^ 2)⁻¹) * t ^ (1 / t - 2) * Real.log t) t := by
    have hg : HasDerivAt (fun x : ℝ ↦ 1 / x - 2) (-(t ^ 2)⁻¹) t := by
      simpa only [one_div] using (hasDerivAt_inv ht.ne').sub_const 2
    exact HasDerivAt.rpow (hasDerivAt_id' t) hg ht
  have hv : HasDerivAt (fun x : ℝ ↦ 1 - Real.log x) (-t⁻¹) t := by
    have hsub : HasDerivAt ((fun _ : ℝ ↦ (1 : ℝ)) - Real.log) (-t⁻¹) t := by
      simpa only [zero_sub] using (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_log ht.ne')
    exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have huv := hu.mul hv
  have hcongr : deriv gaugeInv =ᶠ[𝓝 t]
      fun x : ℝ ↦ x ^ (1 / x - 2) * (1 - Real.log x) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact deriv_gaugeInv hx
  have hval : (1 * (1 / t - 2) * t ^ (1 / t - 2 - 1) +
        (-(t ^ 2)⁻¹) * t ^ (1 / t - 2) * Real.log t) * (1 - Real.log t) +
      t ^ (1 / t - 2) * (-t⁻¹) =
      t ^ (1 / t - 4) * (-3 * t + (Real.log t) ^ 2 + 2 * (t - 1) * Real.log t + 1) := by
    have ha : t ^ (1 / t - 2 - 1) = t ^ (1 / t - 4) * t := by
      have h : 1 / t - 2 - 1 = (1 / t - 4) + 1 := by ring
      rw [h, Real.rpow_add ht, Real.rpow_one]
    have hb : t ^ (1 / t - 2) = t ^ (1 / t - 4) * t ^ (2 : ℝ) := by
      have h : 1 / t - 2 = (1 / t - 4) + 2 := by ring
      rw [h, Real.rpow_add ht]
    rw [ha, hb]
    have ht0 : t ≠ 0 := ht.ne'
    have h2 : t ^ (2 : ℝ) = t ^ (2 : ℕ) := Real.rpow_natCast t 2
    rw [h2]
    field_simp
    ring
  rw [hval] at huv
  exact huv.congr_of_eventuallyEq hcongr

/-- Second derivative of `gaugeInv` is strictly positive on `(0, 1 / 3)`. -/
theorem deriv2_gaugeInv_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    0 < (deriv^[2] gaugeInv) t := by
  have h2 : (deriv^[2] gaugeInv) t =
      t ^ (1 / t - 4) * (-3 * t + (Real.log t) ^ 2 + 2 * (t - 1) * Real.log t + 1) :=
    (hasDerivAt_deriv_gaugeInv ht0).deriv
  rw [h2]
  have hlog : Real.log t < 0 := Real.log_neg ht0 (ht1.trans (by norm_num))
  have hquad : 0 < -3 * t + (Real.log t) ^ 2 + 2 * (t - 1) * Real.log t + 1 := by
    have hsq : 0 ≤ (Real.log t) ^ 2 := sq_nonneg _
    have hcross : 0 < 2 * (t - 1) * Real.log t := by nlinarith
    linarith
  exact mul_pos (Real.rpow_pos_of_pos ht0 _) hquad

/-- `gaugeInv` is strictly convex on `(0, 1 / 3)`. -/
theorem strictConvexOn_gaugeInv_third : StrictConvexOn ℝ (Set.Ioo 0 (1 / 3)) gaugeInv :=
  strictConvexOn_of_deriv2_pos (convex_Ioo 0 (1 / 3))
    (continuousOn_gaugeInv.mono (Set.Ioo_subset_Ioo_right (by norm_num)))
    (by rw [interior_Ioo]; exact fun _ ht ↦ deriv2_gaugeInv_pos ht.1 ht.2)

/-- `gaugeInv` is convex on `(0, 1 / 3)`. -/
theorem convexOn_gaugeInv_third : ConvexOn ℝ (Set.Ioo 0 (1 / 3)) gaugeInv :=
  strictConvexOn_gaugeInv_third.convexOn

/-- The inverse gauge function $\phi : (0, 1) \to (0, 1)$ satisfying $\phi(t^{1/t}) = t$,
extended by `0` outside `(0, 1)`. -/
@[expose]
noncomputable def gauge (s : ℝ) : ℝ := by
  classical
  exact if s ∈ Set.Ioo (0 : ℝ) 1 then Function.invFunOn gaugeInv (Set.Ioo 0 1) s else 0

/-- Unapplied definitional equation for `gauge`. -/
theorem gauge_def :
    gauge = fun s : ℝ ↦ by
      classical
      exact if s ∈ Set.Ioo (0 : ℝ) 1 then Function.invFunOn gaugeInv (Set.Ioo 0 1) s else 0 :=
  rfl

/-- Evaluation of `gauge` inside `(0, 1)`. -/
@[simp]
theorem gauge_of_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    gauge s = Function.invFunOn gaugeInv (Set.Ioo 0 1) s := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ (h hs).elim

/-- Evaluation of `gauge` outside `(0, 1)`. -/
@[simp]
theorem gauge_of_not_mem_Ioo {s : ℝ} (hs : s ∉ Set.Ioo 0 1) : gauge s = 0 := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ (hs h).elim

/-- `gauge` maps `(0, 1)` into `(0, 1)`. -/
theorem gauge_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo 0 1) : gauge s ∈ Set.Ioo 0 1 := by
  rw [gauge_of_mem_Ioo hs]
  exact Function.invFunOn_mem (bijOn_gaugeInv_Ioo.surjOn hs)

/-- `gauge` maps `(0, 1)` into `(0, 1)` as a `Set.MapsTo` statement. -/
theorem gauge_mapsTo_Ioo : Set.MapsTo gauge (Set.Ioo 0 1) (Set.Ioo 0 1) :=
  fun _ hs ↦ gauge_mem_Ioo hs

/-- Right inverse identity $\psi(\phi(s)) = s$ on `(0, 1)`. -/
theorem gaugeInv_gauge {s : ℝ} (hs : s ∈ Set.Ioo 0 1) : gaugeInv (gauge s) = s := by
  rw [gauge_of_mem_Ioo hs]
  exact Function.invFunOn_eq (bijOn_gaugeInv_Ioo.surjOn hs)

/-- Left inverse identity $\phi(\psi(t)) = t$ on `(0, 1)`. -/
theorem gauge_gaugeInv {t : ℝ} (ht : t ∈ Set.Ioo 0 1) : gauge (gaugeInv t) = t := by
  have hs : gaugeInv t ∈ Set.Ioo 0 1 := bijOn_gaugeInv_Ioo.mapsTo ht
  exact bijOn_gaugeInv_Ioo.injOn (gauge_mem_Ioo hs) ht (gaugeInv_gauge hs)

/-- `gauge` maps `(0, 1)` bijectively onto `(0, 1)`. -/
theorem bijOn_gauge_Ioo : Set.BijOn gauge (Set.Ioo 0 1) (Set.Ioo 0 1) :=
  ⟨gauge_mapsTo_Ioo,
    fun _ hs₁ _ hs₂ h ↦ by rw [← gaugeInv_gauge hs₁, h, gaugeInv_gauge hs₂],
    fun t ht ↦ ⟨gaugeInv t, bijOn_gaugeInv_Ioo.mapsTo ht, gauge_gaugeInv ht⟩⟩

/-- `gauge` maps `(0, 1 / 27)` into `(0, 1 / 3)`. -/
theorem gauge_mapsTo_third : Set.MapsTo gauge (Set.Ioo 0 (1 / 27)) (Set.Ioo 0 (1 / 3)) := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := bijOn_gaugeInv_third.surjOn hs
  rwa [gauge_gaugeInv ⟨ht.1, ht.2.trans (by norm_num)⟩]

/-- `gauge` maps `(0, 1 / 27)` bijectively onto `(0, 1 / 3)`. -/
theorem bijOn_gauge_third : Set.BijOn gauge (Set.Ioo 0 (1 / 27)) (Set.Ioo 0 (1 / 3)) :=
  ⟨gauge_mapsTo_third,
    bijOn_gauge_Ioo.injOn.mono (Set.Ioo_subset_Ioo_right (by norm_num)),
    fun t ht ↦ ⟨gaugeInv t, bijOn_gaugeInv_third.mapsTo ht,
      gauge_gaugeInv ⟨ht.1, ht.2.trans (by norm_num)⟩⟩⟩

/-- `gauge s` is strictly positive for `s ∈ (0, 1 / 27)`. -/
theorem gauge_pos {s : ℝ} (hs : s ∈ Set.Ioo 0 (1 / 27)) : 0 < gauge s :=
  (gauge_mapsTo_third hs).1

/-- `gauge` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_gauge_Ioo : StrictMonoOn gauge (Set.Ioo 0 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  by_contra! hle
  have hmono : gaugeInv (gauge s₂) ≤ gaugeInv (gauge s₁) :=
    strictMonoOn_gaugeInv.monotoneOn (gauge_mem_Ioo hs₂) (gauge_mem_Ioo hs₁) hle
  rw [gaugeInv_gauge hs₂, gaugeInv_gauge hs₁] at hmono
  linarith

/-- `gauge` is strictly increasing on `(0, 1 / 27)`. -/
theorem strictMonoOn_gauge : StrictMonoOn gauge (Set.Ioo 0 (1 / 27)) :=
  strictMonoOn_gauge_Ioo.mono (Set.Ioo_subset_Ioo_right (by norm_num))

/-- `gauge` is concave on `(0, 1 / 27)`. -/
theorem concaveOn_gauge : ConcaveOn ℝ (Set.Ioo 0 (1 / 27)) gauge := by
  refine ⟨convex_Ioo 0 (1 / 27), fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_⟩
  have ht₁ : gauge s₁ ∈ Set.Ioo 0 (1 / 3) := gauge_mapsTo_third hs₁
  have ht₂ : gauge s₂ ∈ Set.Ioo 0 (1 / 3) := gauge_mapsTo_third hs₂
  have ht_conv : a * gauge s₁ + b * gauge s₂ ∈ Set.Ioo 0 (1 / 3) :=
    convex_Ioo 0 (1 / 3) ht₁ ht₂ ha hb hab
  have hs_conv : a * s₁ + b * s₂ ∈ Set.Ioo 0 (1 / 27) :=
    convex_Ioo 0 (1 / 27) hs₁ hs₂ ha hb hab
  have hψ : gaugeInv (a * gauge s₁ + b * gauge s₂) ≤ a * s₁ + b * s₂ := by
    have h := convexOn_gaugeInv_third.2 ht₁ ht₂ ha hb hab
    simpa only [smul_eq_mul, gaugeInv_gauge ⟨hs₁.1, hs₁.2.trans (by norm_num)⟩,
      gaugeInv_gauge ⟨hs₂.1, hs₂.2.trans (by norm_num)⟩] using h
  have hmono := strictMonoOn_gauge.monotoneOn (bijOn_gaugeInv_third.mapsTo ht_conv) hs_conv hψ
  rw [gauge_gaugeInv ⟨ht_conv.1, ht_conv.2.trans (by norm_num)⟩] at hmono
  exact hmono

/-- Right-hand limit of `gauge` at `0` is `0`. -/
theorem tendsto_gauge_zero : Filter.Tendsto gauge (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let y : ℝ := min (ε / 2) (1 / 2)
  have hy0 : 0 < y := lt_min (half_pos hε) (by norm_num)
  have hy1 : y < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hy_mem : y ∈ Set.Ioo 0 1 := ⟨hy0, hy1⟩
  refine ⟨gaugeInv y, gaugeInv_pos hy0, fun {s} hs hdist ↦ ?_⟩
  have hs0 : 0 < s := hs
  rw [Real.dist_eq, sub_zero, abs_of_pos hs0] at hdist
  have hδ1 : gaugeInv y < 1 := (bijOn_gaugeInv_Ioo.mapsTo hy_mem).2
  have hs_mem : s ∈ Set.Ioo 0 1 := ⟨hs0, hdist.trans hδ1⟩
  have hgs_pos : 0 < gauge s := (gauge_mem_Ioo hs_mem).1
  have hgs_lt : gauge s < y := by
    calc
      gauge s < gauge (gaugeInv y) :=
        strictMonoOn_gauge_Ioo hs_mem (bijOn_gaugeInv_Ioo.mapsTo hy_mem) hdist
      _ = y := gauge_gaugeInv hy_mem
  rw [Real.dist_eq, sub_zero, abs_of_pos hgs_pos]
  exact hgs_lt.trans_le ((min_le_left _ _).trans (by linarith))

/-- On `(0, 1)`, `s` lies strictly below `gauge s`. -/
theorem self_lt_gauge_of_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo 0 1) : s < gauge s := by
  have ht : gauge s ∈ Set.Ioo 0 1 := gauge_mem_Ioo hs
  calc
    s = gaugeInv (gauge s) := (gaugeInv_gauge hs).symm
    _ < gauge s := gaugeInv_lt_self ht.1 ht.2

/-- On `(0, 1 / 27)`, `s` lies strictly below `gauge s`. -/
theorem self_lt_gauge {s : ℝ} (hs : s ∈ Set.Ioo 0 (1 / 27)) : s < gauge s :=
  self_lt_gauge_of_mem_Ioo ⟨hs.1, hs.2.trans (by norm_num)⟩

/-- Dyadic floor bound on the inverse gauge function: for $\varepsilon \in (0, 1)$,
$\varepsilon^{1/\varepsilon} \le (1/2)^{\lfloor -\log_2(\varepsilon)/\varepsilon \rfloor}$. -/
theorem gaugeInv_le_two_pow_neg_floor {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    gaugeInv ε ≤ (1 / 2 : ℝ) ^ Nat.floor (-Real.logb 2 ε / ε) := by
  set m : ℕ := Nat.floor (-Real.logb 2 ε / ε)
  have hlog : Real.logb 2 ε < 0 := Real.logb_neg (by norm_num) hε0 hε1
  have hnonneg : 0 ≤ -Real.logb 2 ε / ε := div_nonneg (by linarith) hε0.le
  have hm_le : (m : ℝ) ≤ -Real.logb 2 ε / ε := Nat.floor_le hnonneg
  have hexp_le : Real.logb 2 ε * (1 / ε) ≤ -(m : ℝ) := by
    have hdiv : (m : ℝ) ≤ -Real.logb 2 ε * (1 / ε) := by
      rw [← div_eq_mul_one_div]
      exact hm_le
    linarith
  have hrpow : (2 : ℝ) ^ (Real.logb 2 ε * (1 / ε)) ≤ (2 : ℝ) ^ (-(m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  have hlhs : (2 : ℝ) ^ (Real.logb 2 ε * (1 / ε)) = gaugeInv ε := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hε0,
      gaugeInv_apply]
  have hrhs : (2 : ℝ) ^ (-(m : ℝ)) = (1 / 2 : ℝ) ^ m := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  rwa [hlhs, hrhs] at hrpow

end Papers.arxiv_2311_04663
