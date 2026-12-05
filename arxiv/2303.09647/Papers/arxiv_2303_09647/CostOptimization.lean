module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Ubl, Benjamin D. Robinson, Matthew
   T. Hale, "Anomaly Search Over Many Sequences With Switching Costs", arXiv:2303.09647 (v1),
   https://arxiv.org/abs/2303.09647. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09647.Defs
public import Papers.arxiv_2303_09647.CostApproxDerivs
public import Mathlib.Analysis.Convex.Strong
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Brownian-Motion Approximate Cost Optimization and Threshold Asymptotics

Strong convexity, boundary blowup / impossibility of convex extension at positive switching cost,
zero-switching continuous strongly convex extension on `(0, 1]`, existence and uniqueness of the
optimal lower threshold `deltaLStar` and joint optimal pair `(deltaLStar, deltaUStar)`
(Proposition 2), and Section IV-B/C parameter monotonicity and asymptotic limits for Matthew Ubl,
Benjamin D. Robinson, and Matthew T. Hale, *Anomaly Search Over Many Sequences With Switching Costs*
(`arXiv:2303.09647v1`).

## Main declarations

* `Papers.«arxiv-2303.09647».strongConvexityModulus_pos`,
  `strongConvexOn_costApprox_Ioo_two_mul`, `strongConvexOn_costApprox_Ioo`: strong convexity of
  `δL ↦ costApprox π D₀ D₁ bl δL δU` on `(0, 1)` with both the sharp `2 * bl` modulus and the
  paper's stated modulus `strongConvexityModulus π D₀ D₁ bl δU`.
* `Papers.«arxiv-2303.09647».costApproxZeroSwitchExt`,
  `continuousOn_costApproxZeroSwitchExt`, `strongConvexOn_costApproxZeroSwitchExt_Ioc`,
  `tendsto_costApprox_nhdsLT_one_atTop`, `not_convexOn_Ioc_of_eq_costApprox_Ioo`: continuous
  strongly convex extension to `(0, 1]` at zero switching cost (`bl = 0`), and `1⁻` blowup /
  impossibility of any convex extension to `(0, 1]` for positive switching cost (`0 < bl`).
* `Papers.«arxiv-2303.09647».deltaLStar`, `gammaLStar`,
  `existsUnique_deltaLStationaryLHS_eq`, `deltaLStar_mem_Ioc`, `deltaLStationaryLHS_deltaLStar`,
  `deltaLStar_mem_Ioo`, `existsUnique_isMinOn_costApprox_Ioo`,
  `existsUnique_isMinOn_costApprox_prod`: existence, uniqueness, interiority, and joint
  global optimality of `(deltaLStar π D₀ D₁ bl, deltaUStar π ε)`.
* `Papers.«arxiv-2303.09647».strictAntiOn_deltaUStar_eps`, `tendsto_gammaUStar_nhdsGT_zero`,
  `strictAntiOn_deltaLStar_bl`, `tendsto_deltaLStar_atTop`, `tendsto_gammaLStar_atTop`,
  `tendsto_deltaLStar_nhdsGT_zero`, `tendsto_gammaLStar_nhdsGT_zero`: monotonicity and asymptotic
  limits in `ε` and `bl`.

## Source correspondence

* Proposition 2 (`δL^*` strong convexity, uniqueness, and interiority):
  `main.tex` lines 336–356 (`[label=prop2]`).
* Small-`ε` and switching-cost `bl` asymptotics: `main.tex` lines 402–419 (`Section IV-B`,
  `Section IV-C`).

## Formalization notes

See `Papers/arxiv-2303.09647/README.md` (`## Formalization Notes`) regarding the boundary blowup
of `C(·, δU)` at `δL = 1⁻` when `bl > 0` (`tendsto_costApprox_nhdsLT_one_atTop`,
`not_convexOn_Ioc_of_eq_costApprox_Ioo`), so that `C(·, δU)` has no convex extension to `(0, 1]`
for `bl > 0` whereas its zero-switching case (`bl = 0`) extends continuously and strongly
convexly to `(0, 1]` (`strongConvexOn_costApproxZeroSwitchExt_Ioc`), as well as the factor `2` in
`lim_{δL → 0⁺} ∂²C₃ / ∂δL²` (`tendsto_costTerm3Deriv2_nhdsGT_zero`,
`strongConvexOn_costApprox_Ioo_two_mul`).
-/

public section

namespace Papers.arxiv_2303_09647

open Filter Set Topology PaperLib.Optimization.FirstOrder

private lemma one_add_pi_mul_pos {π δU : ℝ} (hπ : π ∈ Set.Ioo 0 1) (hδU : 0 ≤ δU) :
    0 < 1 + π * (δU - 1) := by
  nlinarith [hπ.1, hπ.2]

/-! ### Strong convexity on `(0, 1)`, zero-switching extension on `(0, 1]`, and `1⁻` blowup -/

/-- Positivity of `strongConvexityModulus π D₀ D₁ bl δU` for `π ∈ (0, 1)`, `0 < D₀`, `0 < D₁`,
`0 ≤ bl`, and `1 < δU`. -/
theorem strongConvexityModulus_pos {π D₀ D₁ bl δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hbl : 0 ≤ bl) (hδU : 1 < δU) :
    0 < strongConvexityModulus π D₀ D₁ bl δU := by
  rw [strongConvexityModulus_def]
  have hκ : 0 < (δU - 1) / (1 + π * (δU - 1)) :=
    div_pos (sub_pos.mpr hδU) (one_add_pi_mul_pos hπ (by linarith))
  have ht0 : 0 < (2 / 3) * ((1 - π) / D₀) := mul_pos (by norm_num) (div_pos (sub_pos.mpr hπ.2) hD₀)
  have ht1 : 0 < (1 / 3) * (π / D₁) := mul_pos (by norm_num) (div_pos hπ.1 hD₁)
  exact mul_pos hκ (by linarith)

/-- Sharp strong convexity of `δL ↦ costApprox π D₀ D₁ bl δL δU` on `(0, 1)` with modulus
`strongConvexityModulus π D₀ D₁ (2 * bl) δU`. -/
theorem strongConvexOn_costApprox_Ioo_two_mul {π D₀ D₁ bl δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hbl : 0 ≤ bl) (hδU : 1 < δU) :
    StrongConvexOn (Set.Ioo 0 1) (strongConvexityModulus π D₀ D₁ (2 * bl) δU)
      (fun δL ↦ costApprox π D₀ D₁ bl δL δU) := by
  refine strongConvexOn_of_deriv2_ge (convex_Ioo 0 1)
    (fun x hx ↦ hasDerivAt_costApprox_deltaL hπ hx hδU.le)
    (fun x hx ↦ hasDerivAt_costApproxDeriv1 hπ hx hδU.le)
    (fun x hx ↦ ?_)
  rw [strongConvexityModulus_def, costApproxDeriv2_def]
  have ht12 : ((δU - 1) / (1 + π * (δU - 1))) *
      ((2 / 3) * ((1 - π) / D₀) + (1 / 3) * (π / D₁)) < costTerm12Deriv2 π D₀ D₁ δU x :=
    costTerm12Deriv2_gt_limit hπ hD₀ hD₁ hδU hx
  have hq : 0 < 1 + π * (δU - 1) := one_add_pi_mul_pos hπ (by linarith)
  have hden_le : (1 - x) ^ 3 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hx.2.le) (by linarith [hx.1])
  have hden_pos : 0 < (1 - x) ^ 3 := pow_pos (sub_pos.mpr hx.2) 3
  have ht3 : ((δU - 1) / (1 + π * (δU - 1))) * (2 * bl) ≤ costTerm3Deriv2 π bl δU x := by
    rw [costTerm3Deriv2_def]
    have heq : ((δU - 1) / (1 + π * (δU - 1))) * (2 * bl) =
        (2 * bl * (δU - 1)) / (1 + π * (δU - 1)) := by ring
    rw [heq]
    exact div_le_div_of_nonneg_left (by nlinarith) (mul_pos hq hden_pos)
      (mul_le_of_le_one_right hq.le hden_le)
  linarith

/-- Strong convexity of `δL ↦ costApprox π D₀ D₁ bl δL δU` on `(0, 1)` with modulus
`strongConvexityModulus π D₀ D₁ bl δU`. -/
theorem strongConvexOn_costApprox_Ioo {π D₀ D₁ bl δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hbl : 0 ≤ bl) (hδU : 1 < δU) :
    StrongConvexOn (Set.Ioo 0 1) (strongConvexityModulus π D₀ D₁ bl δU)
      (fun δL ↦ costApprox π D₀ D₁ bl δL δU) := by
  have hstrong := strongConvexOn_costApprox_Ioo_two_mul hπ hD₀ hD₁ hbl hδU
  rw [strongConvexOn_iff_convex] at hstrong ⊢
  refine ⟨convex_Ioo 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := hstrong.2 hx hy ha hb hab
  have hmod : strongConvexityModulus π D₀ D₁ bl δU ≤
      strongConvexityModulus π D₀ D₁ (2 * bl) δU := by
    rw [strongConvexityModulus_def, strongConvexityModulus_def]
    have hκ : 0 ≤ (δU - 1) / (1 + π * (δU - 1)) :=
      div_nonneg (sub_nonneg.mpr hδU.le) (one_add_pi_mul_pos hπ (by linarith)).le
    exact mul_le_mul_of_nonneg_left (by linarith) hκ
  have hquad : 0 ≤ a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 := by
    have hsq : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    calc
      0 ≤ a * b * (x - y) ^ 2 := hsq
      _ = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by ring
      _ = a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
  dsimp only at h ⊢
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at h ⊢
  nlinarith

/-- Continuous extension of the zero-switching-cost approximate cost `costApprox π D₀ D₁ 0 δL δU`
across the removable singularity at `δL = 1` by setting `log δL / (1 - δL) ↦ -1`. -/
noncomputable def costApproxZeroSwitchExt (π D₀ D₁ δL δU : ℝ) : ℝ :=
  if δL = 1 then
    ((1 - π) / (-D₀)) * ((Real.log δU - (δU - 1)) / (1 + π * (δU - 1))) +
      (π / D₁) * ((δU * Real.log δU - (δU - 1)) / (1 + π * (δU - 1)))
  else
    costApprox π D₀ D₁ 0 δL δU

theorem costApproxZeroSwitchExt_def (π D₀ D₁ δL δU : ℝ) :
    costApproxZeroSwitchExt π D₀ D₁ δL δU =
      if δL = 1 then
        ((1 - π) / (-D₀)) * ((Real.log δU - (δU - 1)) / (1 + π * (δU - 1))) +
          (π / D₁) * ((δU * Real.log δU - (δU - 1)) / (1 + π * (δU - 1)))
      else
        costApprox π D₀ D₁ 0 δL δU := by rfl

@[simp]
theorem costApproxZeroSwitchExt_of_ne_one {π D₀ D₁ δL δU : ℝ} (h : δL ≠ 1) :
    costApproxZeroSwitchExt π D₀ D₁ δL δU = costApprox π D₀ D₁ 0 δL δU := by
  simp [costApproxZeroSwitchExt, h]

@[simp]
theorem costApproxZeroSwitchExt_one (π D₀ D₁ δU : ℝ) :
    costApproxZeroSwitchExt π D₀ D₁ 1 δU =
      ((1 - π) / (-D₀)) * ((Real.log δU - (δU - 1)) / (1 + π * (δU - 1))) +
        (π / D₁) * ((δU * Real.log δU - (δU - 1)) / (1 + π * (δU - 1))) := by
  simp [costApproxZeroSwitchExt]

private lemma tendsto_log_div_one_sub_nhdsNE_one :
    Tendsto (fun x : ℝ ↦ Real.log x / (1 - x)) (𝓝[≠] 1) (𝓝 (-1)) := by
  have hd : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
  refine ((hasDerivAt_iff_tendsto_slope.mp hd).neg.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [slope_def_field, Real.log_one, sub_zero]
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have hne' : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp; ring

/-- Continuity of `δL ↦ costApproxZeroSwitchExt π D₀ D₁ δL δU` on `(0, 1]`. -/
theorem continuousOn_costApproxZeroSwitchExt (π D₀ D₁ δU : ℝ) :
    ContinuousOn (fun δL ↦ costApproxZeroSwitchExt π D₀ D₁ δL δU) (Set.Ioc 0 1) := by
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have hlog1 : Tendsto (fun t : ℝ ↦ Real.log t / (1 - t)) (𝓝[≠] 1) (𝓝 (-1)) :=
      tendsto_log_div_one_sub_nhdsNE_one
    have hlog2 : Tendsto (fun t : ℝ ↦ t * (Real.log t / (1 - t))) (𝓝[≠] 1) (𝓝 (-1)) := by
      have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 1) (𝓝 1) :=
        continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
      simpa using hid.mul hlog1
    have hlim : Tendsto (fun t : ℝ ↦ costApprox π D₀ D₁ 0 t δU) (𝓝[≠] 1)
        (𝓝 (costApproxZeroSwitchExt π D₀ D₁ 1 δU)) := by
      rw [costApproxZeroSwitchExt_one]
      have ht1 : Tendsto (fun t : ℝ ↦ ((1 - π) / (-D₀)) *
          ((Real.log δU + (δU - 1) * (Real.log t / (1 - t))) / (1 + π * (δU - 1)))) (𝓝[≠] 1)
          (𝓝 (((1 - π) / (-D₀)) * ((Real.log δU - (δU - 1)) / (1 + π * (δU - 1))))) := by
        have h := ((hlog1.const_mul (δU - 1)).const_add (Real.log δU)).div_const (1 + π * (δU - 1))
        simpa [sub_eq_add_neg] using h.const_mul ((1 - π) / (-D₀))
      have ht2 : Tendsto (fun t : ℝ ↦ (π / D₁) *
          ((δU * Real.log δU + (δU - 1) * (t * (Real.log t / (1 - t)))) / (1 + π * (δU - 1))))
          (𝓝[≠] 1) (𝓝 ((π / D₁) * ((δU * Real.log δU - (δU - 1)) / (1 + π * (δU - 1))))) := by
        have h := ((hlog2.const_mul (δU - 1)).const_add (δU * Real.log δU)).div_const
          (1 + π * (δU - 1))
        simpa [sub_eq_add_neg] using h.const_mul (π / D₁)
      refine (ht1.add ht2).congr fun t ↦ ?_
      rw [costApprox_def, costTerm1_def, costTerm2_def, costTerm3_def]; ring
    have hext : Tendsto (fun t : ℝ ↦ costApproxZeroSwitchExt π D₀ D₁ t δU) (𝓝[≠] 1)
        (𝓝 (costApproxZeroSwitchExt π D₀ D₁ 1 δU)) :=
      hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using
        (costApproxZeroSwitchExt_of_ne_one ht).symm)
    have hca : ContinuousAt (fun t ↦ costApproxZeroSwitchExt π D₀ D₁ t δU) 1 := by
      rw [ContinuousAt, ← nhdsNE_sup_pure]
      exact tendsto_sup.mpr ⟨hext, tendsto_pure_nhds _ _⟩
    exact hca.continuousWithinAt
  · have hne0 : x ≠ 0 := hx.1.ne'
    have hne1 : 1 - x ≠ 0 := (sub_pos.mpr hlt).ne'
    have hclog : ContinuousAt Real.log x := Real.continuousAt_log hne0
    have hcsub : ContinuousAt (fun t : ℝ ↦ 1 - t) x := continuousAt_const.sub continuousAt_id
    have hc1 : ContinuousAt (fun t : ℝ ↦ costTerm1 π D₀ t δU) x := by
      rw [funext fun t ↦ costTerm1_def π D₀ t δU]
      exact continuousAt_const.mul
        ((continuousAt_const.add (((continuousAt_const.div hcsub hne1).mul hclog))).div_const _)
    have hc2 : ContinuousAt (fun t : ℝ ↦ costTerm2 π D₁ t δU) x := by
      rw [funext fun t ↦ costTerm2_def π D₁ t δU]
      exact continuousAt_const.mul ((continuousAt_const.add
        (((continuousAt_id.mul (continuousAt_const.div hcsub hne1)).mul hclog))).div_const _)
    have hc0 : ContinuousAt (fun t ↦ costApprox π D₀ D₁ 0 t δU) x := by
      have heq : (fun t ↦ costApprox π D₀ D₁ 0 t δU) =
          fun t ↦ costTerm1 π D₀ t δU + costTerm2 π D₁ t δU := by
        ext t; rw [costApprox_def, costTerm3_def]; ring
      rw [heq]; exact hc1.add hc2
    have hev : (fun t ↦ costApproxZeroSwitchExt π D₀ D₁ t δU) =ᶠ[𝓝 x]
        fun t ↦ costApprox π D₀ D₁ 0 t δU :=
      by filter_upwards [isOpen_ne.mem_nhds hlt.ne] with t ht using
        costApproxZeroSwitchExt_of_ne_one ht
    exact (hc0.congr hev.symm).continuousWithinAt

/-- Strong convexity of `δL ↦ costApproxZeroSwitchExt π D₀ D₁ δL δU` on the half-open interval
`(0, 1]` at zero switching cost (`bl = 0`). -/
theorem strongConvexOn_costApproxZeroSwitchExt_Ioc {π D₀ D₁ δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hδU : 1 < δU) :
    StrongConvexOn (Set.Ioc 0 1) (strongConvexityModulus π D₀ D₁ 0 δU)
      (fun δL ↦ costApproxZeroSwitchExt π D₀ D₁ δL δU) := by
  let m := strongConvexityModulus π D₀ D₁ 0 δU
  have hIoo : StrongConvexOn (Set.Ioo 0 1) m (fun δL ↦ costApprox π D₀ D₁ 0 δL δU) :=
    strongConvexOn_costApprox_Ioo hπ hD₀ hD₁ le_rfl hδU
  rw [strongConvexOn_iff_convex] at hIoo ⊢
  let g : ℝ → ℝ := fun x ↦ costApproxZeroSwitchExt π D₀ D₁ x δU - m / 2 * ‖x‖ ^ 2
  have hg_cont : ContinuousOn g (Set.Ioc 0 1) :=
    (continuousOn_costApproxZeroSwitchExt π D₀ D₁ δU).sub
      (continuousOn_const.mul (continuous_norm.continuousOn.pow 2))
  refine ⟨convex_Ioc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let z := a • x + b • y
  have hz : z ∈ Set.Ioc 0 1 := (convex_Ioc 0 1) hx hy ha hb hab
  have hscale : ∀ {w : ℝ}, w ∈ Set.Ioc 0 1 →
      Tendsto (fun r : ℝ ↦ g (r * w)) (𝓝[<] 1) (𝓝 (g w)) := by
    intro w hw
    have hmul : Tendsto (fun r : ℝ ↦ r * w) (𝓝[<] 1) (𝓝[Set.Ioc 0 1] w) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : ContinuousAt (fun r : ℝ ↦ r * w) 1 := continuousAt_id.mul continuousAt_const
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        exact ⟨mul_pos hr.1 hw.1, (mul_le_of_le_one_right hr.1.le hw.2).trans hr.2.le⟩
    exact (hg_cont w hw).tendsto.comp hmul
  have hle_ev : ∀ᶠ r : ℝ in 𝓝[<] 1, g (r * z) ≤ a • g (r * x) + b • g (r * y) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hrx : r * x ∈ Set.Ioo 0 1 :=
      ⟨mul_pos hr.1 hx.1, (mul_le_of_le_one_right hr.1.le hx.2).trans_lt hr.2⟩
    have hry : r * y ∈ Set.Ioo 0 1 :=
      ⟨mul_pos hr.1 hy.1, (mul_le_of_le_one_right hr.1.le hy.2).trans_lt hr.2⟩
    have hrz : r * z = a • (r * x) + b • (r * y) := by
      change r * (a * x + b * y) = a * (r * x) + b * (r * y); ring
    have hrz_mem : r * z ∈ Set.Ioo 0 1 := hrz ▸ (convex_Ioo 0 1) hrx hry ha hb hab
    have hineq := hIoo.2 hrx hry ha hb hab
    rw [← hrz] at hineq
    dsimp only [g] at hineq ⊢
    rw [costApproxZeroSwitchExt_of_ne_one hrx.2.ne,
      costApproxZeroSwitchExt_of_ne_one hry.2.ne,
      costApproxZeroSwitchExt_of_ne_one hrz_mem.2.ne]
    simpa [smul_eq_mul] using hineq
  exact le_of_tendsto_of_tendsto (hscale hz)
    (((hscale hx).const_smul a).add ((hscale hy).const_smul b)) hle_ev

/-- Left-hand boundary blowup `costApprox π D₀ D₁ bl δL δU → +∞` as `δL → 1⁻` whenever `0 < bl`
and `1 < δU`. -/
theorem tendsto_costApprox_nhdsLT_one_atTop {π D₀ D₁ bl δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hbl : 0 < bl) (hδU : 1 < δU) :
    Tendsto (fun δL ↦ costApprox π D₀ D₁ bl δL δU) (𝓝[<] 1) atTop := by
  have h0 : Tendsto (fun δL ↦ costApprox π D₀ D₁ 0 δL δU) (𝓝[<] 1)
      (𝓝 (costApproxZeroSwitchExt π D₀ D₁ 1 δU)) := by
    have hc := (continuousOn_costApproxZeroSwitchExt π D₀ D₁ δU 1 ⟨zero_lt_one, le_rfl⟩).tendsto
    have hm : Tendsto (fun δL : ℝ ↦ δL) (𝓝[<] 1) (𝓝[Set.Ioc 0 1] 1) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
        by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx using ⟨hx.1, hx.2.le⟩⟩
    refine (hc.comp hm).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact costApproxZeroSwitchExt_of_ne_one (ne_of_lt hx)
  have hc3 : Tendsto (fun δL ↦ costTerm3 π bl δL δU) (𝓝[<] 1) atTop := by
    have hq : 0 < 1 + π * (δU - 1) := one_add_pi_mul_pos hπ (by linarith)
    have hq0 : 1 + π * (δU - 1) ≠ 0 := hq.ne'
    have hcoef : 0 < (bl * (δU - 1)) / (1 + π * (δU - 1)) :=
      div_pos (mul_pos hbl (sub_pos.mpr hδU)) hq
    have hsub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : ContinuousAt (fun x : ℝ ↦ 1 - x) 1 := continuousAt_const.sub continuousAt_id
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx using sub_pos.mpr hx
    have hinv : Tendsto (fun x : ℝ ↦ (1 - x)⁻¹) (𝓝[<] 1) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsub
    refine ((hinv.const_mul_atTop hcoef).atTop_add tendsto_const_nhds (C :=
      bl / (1 + π * (δU - 1)))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx).ne'
    rw [costTerm3_def]
    field_simp
    ring
  refine (h0.add_atTop hc3).congr fun x ↦ ?_
  rw [costApprox_def, costApprox_def, costTerm3_def, costTerm3_def]
  field_simp
  ring

/-- For `0 < bl` and `1 < δU`, no function `F : ℝ → ℝ` agreeing with
`costApprox π D₀ D₁ bl · δU` on `(0, 1)` can be convex on `(0, 1]`. -/
theorem not_convexOn_Ioc_of_eq_costApprox_Ioo {π D₀ D₁ bl δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hbl : 0 < bl) (hδU : 1 < δU) (F : ℝ → ℝ)
    (hF : ∀ x ∈ Set.Ioo 0 1, F x = costApprox π D₀ D₁ bl x δU) :
    ¬ ConvexOn ℝ (Set.Ioc 0 1) F := by
  intro hconv
  let M := max (F (1 / 2)) (F 1)
  have hlim := tendsto_costApprox_nhdsLT_one_atTop (D₀ := D₀) (D₁ := D₁) hπ hbl hδU
  have hev : ∀ᶠ x in 𝓝[<] 1, M + 1 ≤ costApprox π D₀ D₁ bl x δU ∧ x ∈ Set.Ioo (1 / 2) 1 :=
    (hlim.eventually_ge_atTop (M + 1)).and (Ioo_mem_nhdsLT (by norm_num))
  rcases hev.exists with ⟨x, hxM, hx12, hx1⟩
  have hcomb : (2 - 2 * x) • (1 / 2 : ℝ) + (2 * x - 1) • (1 : ℝ) = x := by
    simp only [smul_eq_mul]; ring
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have ha : 0 ≤ 2 - 2 * x := by linarith
  have hb : 0 ≤ 2 * x - 1 := by linarith
  have hab : (2 - 2 * x) + (2 * x - 1) = 1 := by ring
  have hineq := hconv.2 h12 h1 ha hb hab
  rw [hcomb, hF x ⟨by linarith, hx1⟩] at hineq
  simp only [smul_eq_mul] at hineq
  have hub : (2 - 2 * x) * F (1 / 2) + (2 * x - 1) * F 1 ≤ M :=
    calc
      (2 - 2 * x) * F (1 / 2) + (2 * x - 1) * F 1
        ≤ (2 - 2 * x) * M + (2 * x - 1) * M :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
      _ = M := by ring
  linarith

/-! ### Optimal lower threshold `deltaLStar`, `gammaLStar`, and joint optimality (Proposition 2) -/

/-- Optimal exponentiated lower threshold `δL^* ∈ (0, 1]`, defined as the infimum of points in
`(0, 1]` satisfying `deltaLStationaryLHS π D₀ D₁ δL ≤ bl`. -/
noncomputable def deltaLStar (π D₀ D₁ bl : ℝ) : ℝ :=
  sInf {δL ∈ Set.Ioc 0 1 | deltaLStationaryLHS π D₀ D₁ δL ≤ bl}

theorem deltaLStar_def (π D₀ D₁ bl : ℝ) :
    deltaLStar π D₀ D₁ bl =
      sInf {δL ∈ Set.Ioc 0 1 | deltaLStationaryLHS π D₀ D₁ δL ≤ bl} := by rfl

/-- Optimal log-scale lower threshold `γL^* = log δL^*`. -/
noncomputable def gammaLStar (π D₀ D₁ bl : ℝ) : ℝ :=
  Real.log (deltaLStar π D₀ D₁ bl)

theorem gammaLStar_def (π D₀ D₁ bl : ℝ) :
    gammaLStar π D₀ D₁ bl = Real.log (deltaLStar π D₀ D₁ bl) := by rfl

/-- Existence and uniqueness of a solution `δL ∈ (0, 1]` to `deltaLStationaryLHS π D₀ D₁ δL = bl`
for `π ∈ (0, 1)`, `0 < D₀`, `0 < D₁`, and `0 ≤ bl`. -/
theorem existsUnique_deltaLStationaryLHS_eq {π D₀ D₁ bl : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hbl : 0 ≤ bl) :
    ∃! δL : ℝ, δL ∈ Set.Ioc 0 1 ∧ deltaLStationaryLHS π D₀ D₁ δL = bl := by
  have hanti := strictAntiOn_deltaLStationaryLHS hπ hD₀ hD₁
  have hex : ∃ δL : ℝ, δL ∈ Set.Ioc 0 1 ∧ deltaLStationaryLHS π D₀ D₁ δL = bl := by
    rcases eq_or_lt_of_le hbl with rfl | hpos
    · exact ⟨1, ⟨zero_lt_one, le_rfl⟩, deltaLStationaryLHS_one π D₀ D₁⟩
    · have htop := tendsto_deltaLStationaryLHS_nhdsGT_zero hπ hD₀ hD₁
      rcases ((htop.eventually_ge_atTop bl).and (Ioo_mem_nhdsGT zero_lt_one)).exists with
        ⟨a, habl, ha0, ha1⟩
      have hcont : ContinuousOn (deltaLStationaryLHS π D₀ D₁) (Set.Icc a 1) :=
        (continuousOn_deltaLStationaryLHS π D₀ D₁).mono fun x hx ↦ ⟨lt_of_lt_of_le ha0 hx.1, hx.2⟩
      have hmem : bl ∈ Set.Icc (deltaLStationaryLHS π D₀ D₁ 1) (deltaLStationaryLHS π D₀ D₁ a) := by
        rw [deltaLStationaryLHS_one]; exact ⟨hpos.le, habl⟩
      rcases intermediate_value_Icc' ha1.le hcont hmem with ⟨x, hx, hfx⟩
      exact ⟨x, ⟨lt_of_lt_of_le ha0 hx.1, hx.2⟩, hfx⟩
  rcases hex with ⟨x, hx, hfx⟩
  exact ⟨x, ⟨hx, hfx⟩, fun y ⟨hy, hfy⟩ ↦ hanti.injOn hy hx (hfy.trans hfx.symm)⟩

private lemma sublevel_deltaLStationaryLHS_eq_Icc {π D₀ D₁ bl x : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hx : x ∈ Set.Ioc 0 1)
    (hfx : deltaLStationaryLHS π D₀ D₁ x = bl) :
    {δL ∈ Set.Ioc 0 1 | deltaLStationaryLHS π D₀ D₁ δL ≤ bl} = Set.Icc x 1 := by
  have hanti := strictAntiOn_deltaLStationaryLHS hπ hD₀ hD₁
  ext y
  simp only [mem_ofPred_eq, mem_Icc, mem_Ioc]
  constructor
  · rintro ⟨⟨hy0, hy1⟩, hle⟩
    refine ⟨?_, hy1⟩
    by_contra hlt
    push Not at hlt
    linarith [hanti ⟨hy0, hy1⟩ hx hlt]
  · rintro ⟨hxy, hy1⟩
    have hy0 : 0 < y := lt_of_lt_of_le hx.1 hxy
    exact ⟨⟨hy0, hy1⟩, hfx ▸ hanti.antitoneOn hx ⟨hy0, hy1⟩ hxy⟩

/-- Membership `deltaLStar π D₀ D₁ bl ∈ (0, 1]` for `π ∈ (0, 1)`, `0 < D₀`, `0 < D₁`, and
`0 ≤ bl`. -/
theorem deltaLStar_mem_Ioc {π D₀ D₁ bl : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hbl : 0 ≤ bl) :
    deltaLStar π D₀ D₁ bl ∈ Set.Ioc 0 1 := by
  rcases existsUnique_deltaLStationaryLHS_eq hπ hD₀ hD₁ hbl with ⟨x, ⟨hx, hfx⟩, _⟩
  rw [deltaLStar_def, sublevel_deltaLStationaryLHS_eq_Icc hπ hD₀ hD₁ hx hfx, csInf_Icc hx.2]
  exact hx

/-- Stationary equation `deltaLStationaryLHS π D₀ D₁ (deltaLStar π D₀ D₁ bl) = bl` for `0 ≤ bl`. -/
theorem deltaLStationaryLHS_deltaLStar {π D₀ D₁ bl : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hbl : 0 ≤ bl) :
    deltaLStationaryLHS π D₀ D₁ (deltaLStar π D₀ D₁ bl) = bl := by
  rcases existsUnique_deltaLStationaryLHS_eq hπ hD₀ hD₁ hbl with ⟨x, ⟨hx, hfx⟩, _⟩
  rw [deltaLStar_def, sublevel_deltaLStationaryLHS_eq_Icc hπ hD₀ hD₁ hx hfx, csInf_Icc hx.2]
  exact hfx

/-- Uniqueness characterization of `deltaLStar` on `(0, 1]`. -/
theorem eq_deltaLStar_iff {π D₀ D₁ bl δL : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hbl : 0 ≤ bl) (hδL : δL ∈ Set.Ioc 0 1) :
    deltaLStationaryLHS π D₀ D₁ δL = bl ↔ δL = deltaLStar π D₀ D₁ bl := by
  constructor
  · intro h
    exact (strictAntiOn_deltaLStationaryLHS hπ hD₀ hD₁).injOn hδL
      (deltaLStar_mem_Ioc hπ hD₀ hD₁ hbl)
      (h.trans (deltaLStationaryLHS_deltaLStar hπ hD₀ hD₁ hbl).symm)
  · rintro rfl; exact deltaLStationaryLHS_deltaLStar hπ hD₀ hD₁ hbl

/-- At zero switching cost (`bl = 0`), `deltaLStar π D₀ D₁ 0 = 1`. -/
theorem deltaLStar_zero {π D₀ D₁ : ℝ} (hπ : π ∈ Set.Ioo 0 1) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) :
    deltaLStar π D₀ D₁ 0 = 1 :=
  ((eq_deltaLStar_iff hπ hD₀ hD₁ le_rfl ⟨zero_lt_one, le_rfl⟩).mp
    (deltaLStationaryLHS_one π D₀ D₁)).symm

/-- At zero switching cost (`bl = 0`), `gammaLStar π D₀ D₁ 0 = 0`. -/
theorem gammaLStar_zero {π D₀ D₁ : ℝ} (hπ : π ∈ Set.Ioo 0 1) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) :
    gammaLStar π D₀ D₁ 0 = 0 := by
  rw [gammaLStar_def, deltaLStar_zero hπ hD₀ hD₁, Real.log_one]

/-- Strict optimality of `δL = 1` for `costApproxZeroSwitchExt` on `(0, 1]` when `1 < δU`. -/
theorem costApproxZeroSwitchExt_one_lt {π D₀ D₁ δL δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hδL : δL ∈ Set.Ioo 0 1) (hδU : 1 < δU) :
    costApproxZeroSwitchExt π D₀ D₁ 1 δU < costApproxZeroSwitchExt π D₀ D₁ δL δU := by
  have hanti : StrictAntiOn (fun x ↦ costApproxZeroSwitchExt π D₀ D₁ x δU) (Set.Ioc 0 1) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := costApproxDeriv1 π D₀ D₁ 0 δU)
      (convex_Ioc 0 1) (continuousOn_costApproxZeroSwitchExt π D₀ D₁ δU)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Ioc] at hx
      have hd := (hasDerivAt_costApprox_deltaL (D₀ := D₀) (D₁ := D₁) (bl := 0) hπ hx
        hδU.le).hasDerivWithinAt (s := Set.Ioo 0 1)
      rw [interior_Ioc]
      exact hd.congr (fun y hy ↦ costApproxZeroSwitchExt_of_ne_one hy.2.ne)
        (costApproxZeroSwitchExt_of_ne_one hx.2.ne)
    · rw [interior_Ioc] at hx
      rw [costApproxDeriv1_def, zero_sub, mul_neg]
      have hfac : 0 < (δU - 1) / ((1 + π * (δU - 1)) * (1 - x) ^ 2) :=
        div_pos (sub_pos.mpr hδU) (mul_pos (one_add_pi_mul_pos hπ (by linarith))
          (sq_pos_of_pos (sub_pos.mpr hx.2)))
      exact neg_neg_of_pos (mul_pos hfac (deltaLStationaryLHS_pos hπ hD₀ hD₁ hx))
  exact hanti ⟨hδL.1, hδL.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hδL.2

/-- Unique global minimizer `δL = 1` (`deltaLStar π D₀ D₁ 0`) of `costApproxZeroSwitchExt` on
`(0, 1]` at zero switching cost (`bl = 0`). -/
theorem existsUnique_isMinOn_costApproxZeroSwitchExt_Ioc {π D₀ D₁ δU : ℝ}
    (hπ : π ∈ Set.Ioo 0 1) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hδU : 1 < δU) :
    ∃! δL : ℝ, δL ∈ Set.Ioc 0 1 ∧
      IsMinOn (fun x ↦ costApproxZeroSwitchExt π D₀ D₁ x δU) (Set.Ioc 0 1) δL := by
  refine ⟨1, ⟨⟨zero_lt_one, le_rfl⟩, fun x hx ↦ ?_⟩, fun y ⟨hy, hmin⟩ ↦ ?_⟩
  · rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · exact le_rfl
    · exact (costApproxZeroSwitchExt_one_lt hπ hD₀ hD₁ ⟨hx.1, hlt⟩ hδU).le
  · rcases eq_or_lt_of_le hy.2 with rfl | hlt
    · rfl
    · exact absurd (costApproxZeroSwitchExt_one_lt hπ hD₀ hD₁ ⟨hy.1, hlt⟩ hδU)
        (not_lt_of_ge (hmin ⟨zero_lt_one, le_rfl⟩))

/-- For positive switching cost `0 < bl`, `deltaLStar π D₀ D₁ bl` lies strictly inside `(0, 1)`. -/
theorem deltaLStar_mem_Ioo {π D₀ D₁ bl : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hbl : 0 < bl) :
    deltaLStar π D₀ D₁ bl ∈ Set.Ioo 0 1 := by
  have hmem := deltaLStar_mem_Ioc hπ hD₀ hD₁ hbl.le
  refine ⟨hmem.1, lt_of_le_of_ne hmem.2 fun heq ↦ ?_⟩
  have hstat := deltaLStationaryLHS_deltaLStar hπ hD₀ hD₁ hbl.le
  rw [heq, deltaLStationaryLHS_one] at hstat; linarith

/-- Vanishing first derivative `costApproxDeriv1 π D₀ D₁ bl δU (deltaLStar π D₀ D₁ bl) = 0`
in the interior regime `0 < bl` and `1 ≤ δU` (where `deltaLStar π D₀ D₁ bl ∈ (0, 1)`). -/
theorem costApproxDeriv1_deltaLStar {π D₀ D₁ bl δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hbl : 0 < bl) (hδU : 1 ≤ δU) :
    costApproxDeriv1 π D₀ D₁ bl δU (deltaLStar π D₀ D₁ bl) = 0 := by
  let Lstar := deltaLStar π D₀ D₁ bl
  have hLstar : Lstar ∈ Set.Ioo 0 1 := deltaLStar_mem_Ioo hπ hD₀ hD₁ hbl
  have hstat : deltaLStationaryLHS π D₀ D₁ Lstar = bl :=
    deltaLStationaryLHS_deltaLStar hπ hD₀ hD₁ hbl.le
  have hcont : ContinuousOn (fun x ↦ costApprox π D₀ D₁ bl x δU) (Set.Ioo 0 1) :=
    fun x hx ↦ (hasDerivAt_costApprox_deltaL hπ hx hδU).continuousAt.continuousWithinAt
  have hanti : AntitoneOn (fun x ↦ costApprox π D₀ D₁ bl x δU) (Set.Ioc 0 Lstar) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := costApproxDeriv1 π D₀ D₁ bl δU)
      (convex_Ioc 0 Lstar) (hcont.mono (Set.Ioc_subset_Ioo_right hLstar.2))
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Ioc] at hx ⊢
      exact (hasDerivAt_costApprox_deltaL hπ ⟨hx.1, hx.2.trans hLstar.2⟩ hδU).hasDerivWithinAt
    · rw [interior_Ioc] at hx
      rw [costApproxDeriv1_def]
      have hle : bl ≤ deltaLStationaryLHS π D₀ D₁ x := hstat ▸
        (strictAntiOn_deltaLStationaryLHS hπ hD₀ hD₁).antitoneOn
          ⟨hx.1, (hx.2.trans hLstar.2).le⟩ ⟨hLstar.1, hLstar.2.le⟩ hx.2.le
      have hfac : 0 ≤ (δU - 1) / ((1 + π * (δU - 1)) * (1 - x) ^ 2) :=
        div_nonneg (sub_nonneg.mpr hδU)
          (mul_nonneg (one_add_pi_mul_pos hπ (by linarith)).le (sq_nonneg _))
      exact mul_nonpos_of_nonneg_of_nonpos hfac (sub_nonpos.mpr hle)
  have hmono : MonotoneOn (fun x ↦ costApprox π D₀ D₁ bl x δU) (Set.Ico Lstar 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := costApproxDeriv1 π D₀ D₁ bl δU)
      (convex_Ico Lstar 1) (hcont.mono (Set.Ico_subset_Ioo_left hLstar.1))
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Ico] at hx ⊢
      exact (hasDerivAt_costApprox_deltaL hπ ⟨hLstar.1.trans hx.1, hx.2⟩ hδU).hasDerivWithinAt
    · rw [interior_Ico] at hx
      rw [costApproxDeriv1_def]
      have hle : deltaLStationaryLHS π D₀ D₁ x ≤ bl := hstat ▸
        (strictAntiOn_deltaLStationaryLHS hπ hD₀ hD₁).antitoneOn
          ⟨hLstar.1, hLstar.2.le⟩ ⟨hLstar.1.trans hx.1, hx.2.le⟩ hx.1.le
      have hfac : 0 ≤ (δU - 1) / ((1 + π * (δU - 1)) * (1 - x) ^ 2) :=
        div_nonneg (sub_nonneg.mpr hδU)
          (mul_nonneg (one_add_pi_mul_pos hπ (by linarith)).le (sq_nonneg _))
      exact mul_nonneg hfac (sub_nonneg.mpr hle)
  have hmin : IsMinOn (fun x ↦ costApprox π D₀ D₁ bl x δU) (Set.Ioo 0 1) Lstar := by
    intro x hx
    rcases le_or_gt x Lstar with hle | hgt
    · exact hanti ⟨hx.1, hle⟩ ⟨hLstar.1, le_rfl⟩ hle
    · exact hmono ⟨le_rfl, hLstar.2⟩ ⟨hgt.le, hx.2⟩ hgt.le
  exact (hmin.isLocalMin (Ioo_mem_nhds hLstar.1 hLstar.2)).hasDerivAt_eq_zero
    (hasDerivAt_costApprox_deltaL (D₀ := D₀) (D₁ := D₁) (bl := bl) hπ hLstar hδU)

/-- Zero derivative `HasDerivAt (fun x ↦ costApprox π D₀ D₁ bl x δU) 0 (deltaLStar π D₀ D₁ bl)`
when `0 < bl` and `1 ≤ δU`. -/
theorem hasDerivAt_costApprox_deltaLStar {π D₀ D₁ bl δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hbl : 0 < bl) (hδU : 1 ≤ δU) :
    HasDerivAt (fun x ↦ costApprox π D₀ D₁ bl x δU) 0 (deltaLStar π D₀ D₁ bl) := by
  have hd := hasDerivAt_costApprox_deltaL (D₀ := D₀) (D₁ := D₁) (bl := bl) hπ
    (deltaLStar_mem_Ioo hπ hD₀ hD₁ hbl) hδU
  rwa [costApproxDeriv1_deltaLStar hπ hD₀ hD₁ hbl hδU] at hd

/-- Quadratic growth bound around `deltaLStar π D₀ D₁ bl` on `(0, 1)` for `0 < bl` and `1 < δU`. -/
theorem costApprox_deltaLStar_add_quad_le {π D₀ D₁ bl δL δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hbl : 0 < bl) (hδL : δL ∈ Set.Ioo 0 1) (hδU : 1 < δU) :
    costApprox π D₀ D₁ bl (deltaLStar π D₀ D₁ bl) δU +
        strongConvexityModulus π D₀ D₁ bl δU / 2 * (δL - deltaLStar π D₀ D₁ bl) ^ 2 ≤
      costApprox π D₀ D₁ bl δL δU := by
  have hstrong := strongConvexOn_costApprox_Ioo hπ hD₀ hD₁ hbl.le hδU
  have hgrad : ∀ x ∈ Set.Ioo 0 1, HasGradientAt (fun t ↦ costApprox π D₀ D₁ bl t δU)
      (costApproxDeriv1 π D₀ D₁ bl δU x) x := by
    intro x hx
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    convert (hasDerivAt_costApprox_deltaL hπ hx hδU.le).hasFDerivAt using 1
    ext
    simp
  have htan := (strongConvexOn_iff_tangent_le_of_hasGradientAt (convex_Ioo 0 1) hgrad).mp hstrong
    (deltaLStar π D₀ D₁ bl) (deltaLStar_mem_Ioo hπ hD₀ hD₁ hbl) δL hδL
  simpa [costApproxDeriv1_deltaLStar hπ hD₀ hD₁ hbl hδU.le, Real.norm_eq_abs, sq_abs] using htan

/-- Global optimality of `deltaLStar π D₀ D₁ bl` for `costApprox π D₀ D₁ bl · δU` on `(0, 1)`. -/
theorem isMinOn_costApprox_deltaLStar {π D₀ D₁ bl δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hbl : 0 < bl) (hδU : 1 < δU) :
    IsMinOn (fun δL ↦ costApprox π D₀ D₁ bl δL δU) (Set.Ioo 0 1) (deltaLStar π D₀ D₁ bl) := by
  intro δL hδL
  change costApprox π D₀ D₁ bl (deltaLStar π D₀ D₁ bl) δU ≤ costApprox π D₀ D₁ bl δL δU
  have hquad := costApprox_deltaLStar_add_quad_le hπ hD₀ hD₁ hbl hδL hδU
  have hnonneg : 0 ≤ strongConvexityModulus π D₀ D₁ bl δU / 2 *
      (δL - deltaLStar π D₀ D₁ bl) ^ 2 :=
    mul_nonneg (half_pos (strongConvexityModulus_pos hπ hD₀ hD₁ hbl.le hδU)).le (sq_nonneg _)
  linarith

/-- Strict global optimality of `deltaLStar π D₀ D₁ bl` on `(0, 1)` for `0 < bl` and `1 < δU`. -/
theorem costApprox_deltaLStar_lt {π D₀ D₁ bl δL δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hbl : 0 < bl) (hδL : δL ∈ Set.Ioo 0 1) (hδU : 1 < δU)
    (hne : δL ≠ deltaLStar π D₀ D₁ bl) :
    costApprox π D₀ D₁ bl (deltaLStar π D₀ D₁ bl) δU < costApprox π D₀ D₁ bl δL δU := by
  have hquad := costApprox_deltaLStar_add_quad_le hπ hD₀ hD₁ hbl hδL hδU
  have hpos : 0 < strongConvexityModulus π D₀ D₁ bl δU / 2 *
      (δL - deltaLStar π D₀ D₁ bl) ^ 2 :=
    mul_pos (half_pos (strongConvexityModulus_pos hπ hD₀ hD₁ hbl.le hδU))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  linarith

/-- Existence and uniqueness of the minimizer of `costApprox π D₀ D₁ bl · δU` on `(0, 1)` for
`0 < bl` and `1 < δU`. -/
theorem existsUnique_isMinOn_costApprox_Ioo {π D₀ D₁ bl δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hbl : 0 < bl) (hδU : 1 < δU) :
    ∃! δL : ℝ, δL ∈ Set.Ioo 0 1 ∧
      IsMinOn (fun x ↦ costApprox π D₀ D₁ bl x δU) (Set.Ioo 0 1) δL := by
  refine ⟨deltaLStar π D₀ D₁ bl,
    ⟨deltaLStar_mem_Ioo hπ hD₀ hD₁ hbl, isMinOn_costApprox_deltaLStar hπ hD₀ hD₁ hbl hδU⟩,
    fun y ⟨hy, hmin⟩ ↦ ?_⟩
  by_contra hne
  linarith [costApprox_deltaLStar_lt hπ hD₀ hD₁ hbl hy hδU hne,
    show costApprox π D₀ D₁ bl y δU ≤ costApprox π D₀ D₁ bl (deltaLStar π D₀ D₁ bl) δU from
      hmin (deltaLStar_mem_Ioo hπ hD₀ hD₁ hbl)]

/-- Joint global optimality inequality for `(deltaLStar π D₀ D₁ bl, deltaUStar π ε)` over
`Set.Ioo 0 1 ×ˢ Set.Ici (deltaUStar π ε)` when `0 < bl` and `ε < 1 - π`. -/
theorem costApprox_deltaLStar_deltaUStar_le {π D₀ D₁ bl ε δL δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hbl : 0 < bl) (hε : ε ∈ Set.Ioo 0 1) (hεπ : ε < 1 - π)
    (hδL : δL ∈ Set.Ioo 0 1) (hδU : deltaUStar π ε ≤ δU) :
    costApprox π D₀ D₁ bl (deltaLStar π D₀ D₁ bl) (deltaUStar π ε) ≤
      costApprox π D₀ D₁ bl δL δU :=
  (isMinOn_costApprox_deltaLStar hπ hD₀ hD₁ hbl (one_lt_deltaUStar hπ hε hεπ) hδL).trans
    (costApprox_deltaUStar_le hπ hD₀ hD₁ hbl.le hδL hε hεπ.le hδU)

/-- Strict joint optimality of `(deltaLStar π D₀ D₁ bl, deltaUStar π ε)` over all distinct pairs
in `Set.Ioo 0 1 ×ˢ Set.Ici (deltaUStar π ε)`. -/
theorem costApprox_deltaLStar_deltaUStar_lt {π D₀ D₁ bl ε δL δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hbl : 0 < bl) (hε : ε ∈ Set.Ioo 0 1) (hεπ : ε < 1 - π)
    (hδL : δL ∈ Set.Ioo 0 1) (hδU : deltaUStar π ε ≤ δU)
    (hne : (δL, δU) ≠ (deltaLStar π D₀ D₁ bl, deltaUStar π ε)) :
    costApprox π D₀ D₁ bl (deltaLStar π D₀ D₁ bl) (deltaUStar π ε) <
      costApprox π D₀ D₁ bl δL δU := by
  by_cases hL : δL = deltaLStar π D₀ D₁ bl
  · subst hL
    exact costApprox_deltaUStar_lt hπ hD₀ hD₁ hbl.le hδL hε hεπ.le
      (lt_of_le_of_ne hδU fun hEq ↦ hne (Prod.ext rfl hEq.symm))
  · exact lt_of_lt_of_le
      (costApprox_deltaLStar_lt hπ hD₀ hD₁ hbl hδL (one_lt_deltaUStar hπ hε hεπ) hL)
      (costApprox_deltaUStar_le hπ hD₀ hD₁ hbl.le hδL hε hεπ.le hδU)

/-- Unique joint global minimizer `(deltaLStar π D₀ D₁ bl, deltaUStar π ε)` of
`Function.uncurry (costApprox π D₀ D₁ bl)` on `Set.Ioo 0 1 ×ˢ Set.Ici (deltaUStar π ε)`. -/
theorem existsUnique_isMinOn_costApprox_prod {π D₀ D₁ bl ε : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hbl : 0 < bl) (hε : ε ∈ Set.Ioo 0 1) (hεπ : ε < 1 - π) :
    ∃! p : ℝ × ℝ, p ∈ Set.Ioo 0 1 ×ˢ Set.Ici (deltaUStar π ε) ∧
      IsMinOn (Function.uncurry (costApprox π D₀ D₁ bl))
        (Set.Ioo 0 1 ×ˢ Set.Ici (deltaUStar π ε)) p := by
  let pStar := (deltaLStar π D₀ D₁ bl, deltaUStar π ε)
  refine ⟨pStar, ⟨⟨deltaLStar_mem_Ioo hπ hD₀ hD₁ hbl, le_rfl⟩, fun q hq ↦
    costApprox_deltaLStar_deltaUStar_le hπ hD₀ hD₁ hbl hε hεπ hq.1 hq.2⟩, fun q ⟨hq, hmin⟩ ↦ ?_⟩
  by_contra hne
  linarith [costApprox_deltaLStar_deltaUStar_lt hπ hD₀ hD₁ hbl hε hεπ hq.1 hq.2 hne,
    show costApprox π D₀ D₁ bl q.1 q.2 ≤ costApprox π D₀ D₁ bl pStar.1 pStar.2 from
      hmin ⟨deltaLStar_mem_Ioo hπ hD₀ hD₁ hbl, le_rfl⟩]

/-! ### Parameter monotonicity and asymptotics in `ε` and `bl` -/

/-- Strict decreasing monotonicity of `ε ↦ deltaUStar π ε` on `(0, 1)`. -/
theorem strictAntiOn_deltaUStar_eps {π : ℝ} (hπ : π ∈ Set.Ioo 0 1) :
    StrictAntiOn (deltaUStar π) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  rw [deltaUStar_def, deltaUStar_def]
  have hdiv : (1 - y) / y < (1 - x) / x := by rw [div_lt_div_iff₀ hy.1 hx.1]; linarith
  exact mul_lt_mul_of_pos_left hdiv (div_pos (sub_pos.mpr hπ.2) hπ.1)

/-- Strict decreasing monotonicity of `ε ↦ gammaUStar π ε` on `(0, 1)`. -/
theorem strictAntiOn_gammaUStar_eps {π : ℝ} (hπ : π ∈ Set.Ioo 0 1) :
    StrictAntiOn (gammaUStar π) (Set.Ioo 0 1) := fun _ hx _ hy hxy ↦ by
  rw [gammaUStar_def, gammaUStar_def]
  exact Real.log_lt_log (deltaUStar_pos hπ hy) (strictAntiOn_deltaUStar_eps hπ hx hy hxy)

/-- Divergence `deltaUStar π ε → +∞` as `ε → 0⁺`. -/
theorem tendsto_deltaUStar_nhdsGT_zero {π : ℝ} (hπ : π ∈ Set.Ioo 0 1) :
    Tendsto (deltaUStar π) (𝓝[>] 0) atTop := by
  have hc : 0 < (1 - π) / π := div_pos (sub_pos.mpr hπ.2) hπ.1
  have hinv : Tendsto (fun ε : ℝ ↦ ((1 - π) / π) * (ε⁻¹ - 1)) (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.atTop_add tendsto_const_nhds).const_mul_atTop hc
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [deltaUStar_def]
  have hne : ε ≠ 0 := (mem_Ioi.mp hε).ne'
  field_simp

/-- Divergence `gammaUStar π ε → +∞` as `ε → 0⁺`. -/
theorem tendsto_gammaUStar_nhdsGT_zero {π : ℝ} (hπ : π ∈ Set.Ioo 0 1) :
    Tendsto (gammaUStar π) (𝓝[>] 0) atTop :=
  (Real.tendsto_log_atTop.comp (tendsto_deltaUStar_nhdsGT_zero hπ)).congr
    fun ε ↦ (gammaUStar_def π ε).symm

/-- Strict decreasing monotonicity of `bl ↦ deltaLStar π D₀ D₁ bl` on `[0, ∞)`. -/
theorem strictAntiOn_deltaLStar_bl {π D₀ D₁ : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) :
    StrictAntiOn (deltaLStar π D₀ D₁) (Set.Ici 0) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  by_contra hle
  push Not at hle
  have hanti := (strictAntiOn_deltaLStationaryLHS hπ hD₀ hD₁).antitoneOn
    (deltaLStar_mem_Ioc hπ hD₀ hD₁ hb₁) (deltaLStar_mem_Ioc hπ hD₀ hD₁ hb₂) hle
  rw [deltaLStationaryLHS_deltaLStar hπ hD₀ hD₁ hb₁,
    deltaLStationaryLHS_deltaLStar hπ hD₀ hD₁ hb₂] at hanti
  linarith

/-- Strict decreasing monotonicity of `bl ↦ gammaLStar π D₀ D₁ bl` on `[0, ∞)`. -/
theorem strictAntiOn_gammaLStar_bl {π D₀ D₁ : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) :
    StrictAntiOn (gammaLStar π D₀ D₁) (Set.Ici 0) := fun _ hb₁ _ hb₂ hlt ↦ by
  rw [gammaLStar_def, gammaLStar_def]
  exact Real.log_lt_log (deltaLStar_mem_Ioc hπ hD₀ hD₁ hb₂).1
    (strictAntiOn_deltaLStar_bl hπ hD₀ hD₁ hb₁ hb₂ hlt)

/-- Large-switching-cost limit `deltaLStar π D₀ D₁ bl → 0` as `bl → +∞`. -/
theorem tendsto_deltaLStar_atTop {π D₀ D₁ : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) :
    Tendsto (deltaLStar π D₀ D₁) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with bl hbl
    exact lt_trans ha (deltaLStar_mem_Ioc hπ hD₀ hD₁ hbl).1
  · let r := min (b / 2) (1 / 2)
    have hr0 : 0 < r := lt_min (half_pos hb) (by norm_num)
    have hr1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hrb : r < b := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hb)
    filter_upwards [eventually_ge_atTop (max 0 (deltaLStationaryLHS π D₀ D₁ r))] with bl hbl
    have hbl0 : 0 ≤ bl := (le_max_left _ _).trans hbl
    have hbl_r : deltaLStationaryLHS π D₀ D₁ r ≤ bl := (le_max_right _ _).trans hbl
    have hle_r : deltaLStar π D₀ D₁ bl ≤ r := by
      by_contra hgt
      push Not at hgt
      have hlt := strictAntiOn_deltaLStationaryLHS hπ hD₀ hD₁ ⟨hr0, hr1.le⟩
        (deltaLStar_mem_Ioc hπ hD₀ hD₁ hbl0) hgt
      rw [deltaLStationaryLHS_deltaLStar hπ hD₀ hD₁ hbl0] at hlt; linarith
    exact lt_of_le_of_lt hle_r hrb

/-- Large-switching-cost limit `gammaLStar π D₀ D₁ bl → -∞` as `bl → +∞`. -/
theorem tendsto_gammaLStar_atTop {π D₀ D₁ : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) :
    Tendsto (gammaLStar π D₀ D₁) atTop atBot := by
  have hgt : Tendsto (deltaLStar π D₀ D₁) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_deltaLStar_atTop hπ hD₀ hD₁,
      by filter_upwards [eventually_ge_atTop (0 : ℝ)] with bl hbl using
        (deltaLStar_mem_Ioc hπ hD₀ hD₁ hbl).1⟩
  exact (Real.tendsto_log_nhdsGT_zero.comp hgt).congr fun bl ↦ (gammaLStar_def π D₀ D₁ bl).symm

/-- Vanishing-switching-cost limit `deltaLStar π D₀ D₁ bl → 1` as `bl → 0⁺`. -/
theorem tendsto_deltaLStar_nhdsGT_zero {π D₀ D₁ : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) :
    Tendsto (deltaLStar π D₀ D₁) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let r := max (1 / 2) ((a + 1) / 2)
    have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
    have har : a < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    filter_upwards [Ioo_mem_nhdsGT (deltaLStationaryLHS_pos hπ hD₀ hD₁ ⟨hr0, hr1⟩)] with bl hbl
    have hgt_r : r < deltaLStar π D₀ D₁ bl := by
      by_contra hle
      push Not at hle
      have hge := (strictAntiOn_deltaLStationaryLHS hπ hD₀ hD₁).antitoneOn
        (deltaLStar_mem_Ioc hπ hD₀ hD₁ hbl.1.le) ⟨hr0, hr1.le⟩ hle
      rw [deltaLStationaryLHS_deltaLStar hπ hD₀ hD₁ hbl.1.le] at hge; linarith [hbl.2]
    exact lt_trans har hgt_r
  · filter_upwards [self_mem_nhdsWithin] with bl hbl
    exact lt_of_le_of_lt (deltaLStar_mem_Ioc hπ hD₀ hD₁ (mem_Ioi.mp hbl).le).2 hb

/-- Vanishing-switching-cost limit `gammaLStar π D₀ D₁ bl → 0` as `bl → 0⁺`. -/
theorem tendsto_gammaLStar_nhdsGT_zero {π D₀ D₁ : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) :
    Tendsto (gammaLStar π D₀ D₁) (𝓝[>] 0) (𝓝 0) := by
  have hlog : Tendsto (fun bl ↦ Real.log (deltaLStar π D₀ D₁ bl)) (𝓝[>] 0) (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_deltaLStar_nhdsGT_zero hπ hD₀ hD₁)
  simpa [Real.log_one, ← gammaLStar_def] using hlog

end Papers.arxiv_2303_09647
