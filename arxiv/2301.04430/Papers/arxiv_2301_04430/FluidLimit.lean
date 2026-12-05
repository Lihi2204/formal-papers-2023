module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parikshit Hegde, Gustavo de Veciana, Aryan
   Mokhtari, "Network Adaptive Federated Learning: Congestion and Lossy Compression",
   arXiv:2301.04430 (v1), https://arxiv.org/abs/2301.04430. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04430.BlockFluidLimit
public import Papers.arxiv_2301_04430.StationaryOptimality

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# FFW Global Convergence and Compact-Horizon Asymptotic Optimality

Uniform negative Frank-Wolfe gap outside balls around `ffwStationaryPoint` (Claim 1),
eventual entry of every FFW trajectory into `thickenedConvFeasible` (`prop:conv_zeta`), uniform
`K_box` and individual global asymptotic convergence `x(s) → ffwStationaryPoint` (Claim 2),
measurability, and compact-horizon asymptotic optimality in probability of fixed-step-size NAC-FL
iterates (`th:asympt_opt`) for `arXiv:2301.04430v1` under standard Lean axioms. Unbounded-tail
asymptotic optimality (`nacfl_asymptotic_optimality`) and the joint non-vacuity instance
(`exists_nacfl_nonvacuous_instance`) are proved in `FluidTail.lean`.

## Main declarations

- **Claim 1, `prop:conv_zeta`, and Claim 2**: `exists_fwGap_lt_neg_on_convFeasibleSet`,
  `exists_fwGap_lt_neg_on_thickened`, `isFFWTrajectory_eventually_mem_thickened_on_box`,
  `isFFWTrajectory_eventually_mem_thickened`, `exists_time_isFFWTrajectory_ball_on_box`,
  `exists_time_isFFWTrajectory_ball`, `tendsto_isFFWTrajectory_ffwStationaryPoint`.
- **Compact-horizon NAC-FL optimality (`th:asympt_opt`)**: `measurable_nacflIterFixed`,
  `measurable_nacflScaledProcess`, `nacfl_tendsto_compact_horizon_of_slln`,
  `nacfl_asymptotic_optimality_compact_horizon`.

## Source correspondence

- Claim 1 (`main.tex` L1134–1149): `exists_fwGap_lt_neg_on_convFeasibleSet`.
- `prop:conv_zeta` (`main.tex` L1151–1159): `isFFWTrajectory_eventually_mem_thickened_on_box`,
  `isFFWTrajectory_eventually_mem_thickened`.
- Claim 2 (`main.tex` L1162–1192): `exists_fwGap_lt_neg_on_thickened`,
  `exists_time_isFFWTrajectory_ball_on_box`, `exists_time_isFFWTrajectory_ball`,
  `tendsto_isFFWTrajectory_ffwStationaryPoint`.
- `th:asympt_opt` compact-horizon form (`main.tex` L633–653, L1194–1205):
  `measurable_nacflIterFixed`, `measurable_nacflScaledProcess`,
  `nacfl_tendsto_compact_horizon_of_slln`, `nacfl_asymptotic_optimality_compact_horizon`.

## Formalization notes

In `arXiv:2301.04430v1` Appendix B (`main.tex` L1194–1205), the proof of `th:asympt_opt`
invokes Billingsley's Continuous Mapping Theorem on compact-horizon convergence (`prop:fluid_limit`)
for the unbounded-tail supremum `sup_{s > n_th(ρ)} ‖x_β(s) - x*‖`, which is not continuous in
the compact-horizon topology (`erratum_asympt_opt_unbounded_tail_cmt` in `Errata.lean`).
`nacfl_asymptotic_optimality` in `FluidTail.lean` proves the full unbounded-tail `th:asympt_opt`
guarantee via uniform `K_box` FFW convergence, shift invariance, and block-typicality
concentration.
-/

public section
noncomputable section
namespace Papers.arxiv_2301_04430

open Finset Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Claim 1, `prop:conv_zeta`, and Claim 2: Global Convergence of FFW Trajectories -/

section FFWConvergence

variable {C : Type*} [Fintype C] [DecidableEq C] {m : ℕ} {q_max : ℝ}
  {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ}
  {M : Matrix C C ℝ} {μ : C → ℝ}

omit [Fintype C] [DecidableEq C] in
private lemma fwGap_nonpos_of_mem {S : Set (ℝ × ℝ)} (hS : IsCompact S) {x : ℝ × ℝ}
    (hx : x ∈ S) : fwGap S x ≤ 0 := by
  let g : (ℝ × ℝ) → ℝ := fun v ↦ pairDot (gradProdObj x) (v - x)
  have hg_cont : Continuous g :=
    (continuous_const.mul (continuous_fst.sub continuous_const)).add
      (continuous_const.mul (continuous_snd.sub continuous_const))
  rw [fwGap_def]
  exact csInf_le (hS.image hg_cont).bddBelow ⟨x, hx, by simp⟩

omit [DecidableEq C] in
private lemma isCompact_thickenedConvFeasible (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (μ : C → ℝ) {ζ : ℝ} :
    IsCompact (thickenedConvFeasible q_max N h d_dur μ ζ) := by
  set CF := convFeasibleSet q_max N h d_dur μ
  have hCF_comp : IsCompact CF := isCompact_convFeasibleSet hass hd μ
  have hball_comp : IsCompact {z : ℝ × ℝ | pairNorm z ≤ ζ} := by
    have hcl : IsClosed {z : ℝ × ℝ | pairNorm z ≤ ζ} :=
      isClosed_le continuous_pairNorm continuous_const
    have hsub : {z : ℝ × ℝ | pairNorm z ≤ ζ} ⊆ Metric.closedBall (0 : ℝ × ℝ) (max ζ 0) :=
      fun z hz ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_le_pairNorm z).trans (hz.trans (le_max_left _ _))
    exact (isCompact_closedBall (0 : ℝ × ℝ) (max ζ 0)).of_isClosed_subset hcl hsub
  have heq : thickenedConvFeasible q_max N h d_dur μ ζ =
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1 + p.2) '' (CF ×ˢ {z : ℝ × ℝ | pairNorm z ≤ ζ}) := by
    ext y
    simp only [mem_thickenedConvFeasible_iff, Set.mem_image, Set.mem_prod, Set.mem_ofPred_eq,
      Prod.exists]
    refine ⟨fun ⟨a, b, hab, hyx⟩ ↦
        ⟨a, b, y.1 - a, y.2 - b, ⟨hab, hyx⟩, Prod.ext (by simp) (by simp)⟩,
      fun ⟨a, b, u, v, ⟨hab, huv⟩, hxy⟩ ↦ ?_⟩
    rw [← hxy]; exact ⟨a, b, hab, by
      have : (a + u - a, b + v - b) = (u, v) := Prod.ext (by ring) (by ring)
      simpa [this] using huv⟩
  rw [heq]
  exact (hCF_comp.prod hball_comp).image (continuous_fst.add continuous_snd)

/-- Uniform negative Frank-Wolfe gap outside balls around `ffwStationaryPoint` on
`convFeasibleSet` (Claim 1, `main.tex` L1134–1149). -/
theorem exists_fwGap_lt_neg_on_convFeasibleSet (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    (hstat : StrictPseudoconvexStationaryAssump C m q_max N h d_dur μ)
    {ω : ℝ} (hω : 0 < ω) :
    ∃ ξ > 0, ∀ x ∈ convFeasibleSet q_max N h d_dur μ,
      ω ≤ pairNorm (x - ffwStationaryPoint q_max N h d_dur μ) →
        fwGap (convFeasibleSet q_max N h d_dur μ) x < -ξ := by
  set CF := convFeasibleSet q_max N h d_dur μ
  set x_star := ffwStationaryPoint q_max N h d_dur μ
  set K : Set (ℝ × ℝ) := CF ∩ {x | ω ≤ pairNorm (x - x_star)}
  have hCF_comp : IsCompact CF := isCompact_convFeasibleSet hass hd μ
  have hK_cl : IsClosed {x : ℝ × ℝ | ω ≤ pairNorm (x - x_star)} :=
    isClosed_le continuous_const (continuous_pairNorm.comp (continuous_id.sub continuous_const))
  have hK_comp : IsCompact K := hCF_comp.inter_right hK_cl
  rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
  · refine ⟨1, zero_lt_one, fun x hx hdist ↦ ?_⟩
    have hmem : x ∈ K := ⟨hx, hdist⟩
    rw [hK_emp] at hmem
    exact False.elim hmem
  · obtain ⟨x_max, hx_max, hmax⟩ := hK_comp.exists_isMaxOn hK_ne
      (continuous_fwGap_convFeasibleSet hass hd μ).continuousOn
    have hG_le : fwGap CF x_max ≤ 0 := fwGap_nonpos_of_mem hCF_comp hx_max.1
    have hG_ne : fwGap CF x_max ≠ 0 := fun h0 ↦ by
      have hfp := (isFFWFixedPoint_iff_fwGap_eq_zero hCF_comp hx_max.1).mpr h0
      have heq := (isFFWFixedPoint_iff_eq_ffwStationaryPoint hass hd hM hstat).mp hfp
      have hdist := hx_max.2
      change ω ≤ pairNorm (x_max - x_star) at hdist
      rw [heq, sub_self, pairNorm_zero] at hdist
      linarith
    have hG_neg : fwGap CF x_max < 0 := lt_of_le_of_ne hG_le hG_ne
    refine ⟨-(fwGap CF x_max) / 2, by linarith, fun x hx hdist ↦ ?_⟩
    have hle : fwGap CF x ≤ fwGap CF x_max := hmax ⟨hx, hdist⟩
    linarith

/-- Uniform negative Frank-Wolfe gap on the `ζ`-thickened feasible set outside balls around
`ffwStationaryPoint` (`main.tex` L1166–1167). -/
theorem exists_fwGap_lt_neg_on_thickened (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    (hstat : StrictPseudoconvexStationaryAssump C m q_max N h d_dur μ)
    {ω : ℝ} (hω : 0 < ω) :
    ∃ ζ > 0, ∃ ξ' > 0, ∀ y ∈ thickenedConvFeasible q_max N h d_dur μ ζ,
      ω ≤ pairNorm (y - ffwStationaryPoint q_max N h d_dur μ) →
        fwGap (convFeasibleSet q_max N h d_dur μ) y < -ξ' := by
  set CF := convFeasibleSet q_max N h d_dur μ
  set x_star := ffwStationaryPoint q_max N h d_dur μ
  obtain ⟨ξ, hξ, hgap⟩ := exists_fwGap_lt_neg_on_convFeasibleSet hass hd hM hstat (half_pos hω)
  have hG_cont := continuous_fwGap_convFeasibleSet hass hd μ
  set Th1 := thickenedConvFeasible q_max N h d_dur μ 1
  have hTh1_comp : IsCompact Th1 := isCompact_thickenedConvFeasible hass hd μ
  have hG_ucont : UniformContinuousOn (fwGap CF) Th1 :=
    hTh1_comp.uniformContinuousOn_of_continuous hG_cont.continuousOn
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp hG_ucont (ξ / 4) (by linarith)
  set ζ : ℝ := min 1 (min (ω / 2) (δ / 2))
  have hζ_pos : 0 < ζ := lt_min zero_lt_one (lt_min (half_pos hω) (half_pos hδ_pos))
  refine ⟨ζ, hζ_pos, ξ / 2, half_pos hξ, fun y hy hdist ↦ ?_⟩
  obtain ⟨x, hx_CF, hxy⟩ := mem_thickenedConvFeasible_iff.mp hy
  have hy_Th1 : y ∈ Th1 :=
    mem_thickenedConvFeasible_iff.mpr ⟨x, hx_CF, hxy.trans (min_le_left _ _)⟩
  have hx_Th1 : x ∈ Th1 :=
    mem_thickenedConvFeasible_iff.mpr ⟨x, hx_CF, by simp⟩
  have hdist_xy : dist y x < δ := by
    rw [dist_eq_norm]
    exact ((norm_le_pairNorm (y - x)).trans hxy).trans_lt
      ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_pos)))
  have hG_diff : |fwGap CF y - fwGap CF x| < ξ / 4 := by
    rw [← Real.dist_eq]
    exact hδ_spec y hy_Th1 x hx_Th1 hdist_xy
  have hx_dist : ω / 2 ≤ pairNorm (x - x_star) := by
    have htri : pairNorm (y - x_star) ≤ pairNorm (y - x) + pairNorm (x - x_star) := by
      have heq : y - x_star = (y - x) + (x - x_star) := by abel
      rw [heq]
      exact pairNorm_add_le _ _
    have hxy_le : pairNorm (y - x) ≤ ω / 2 :=
      hxy.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hG_x : fwGap CF x < -ξ := hgap x hx_CF hx_dist
  linarith [(abs_lt.mp hG_diff).2]

/-- Uniform eventual `ζ`-thickening convergence of FFW trajectories over an invariant positive box
`K_box = [r_lo, r_hi] × [d_lo, d_hi]` (`prop:conv_zeta`, `main.tex` L1155–1158). -/
theorem isFFWTrajectory_eventually_mem_thickened_on_box (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    {r_lo r_hi d_lo d_hi : ℝ} (hr_pos : 0 < r_lo) (hr_lo : r_lo ≤ rMin N h)
    (hr_hi : rMax N h q_max ≤ r_hi) (hd_pos : 0 < d_lo)
    (hd_bounds : ∀ q ∈ CompVecSet m q_max, ∀ c, d_dur q c ∈ Set.Icc d_lo d_hi)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ s_ζ > 0, ∀ {y₀ : ℝ × ℝ}, y₀ ∈ Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi →
      ∀ {x v : ℝ → ℝ × ℝ}, IsFFWTrajectory q_max N h d_dur μ y₀ x v →
        ∀ s > s_ζ, x s ∈ thickenedConvFeasible q_max N h d_dur μ ζ := by
  set CF := convFeasibleSet q_max N h d_dur μ
  have hCF_comp : IsCompact CF := isCompact_convFeasibleSet hass hd.commDelay μ
  have hCF_conv : Convex ℝ CF := convex_convFeasibleSet q_max N h d_dur μ
  obtain ⟨v_base, hv_base⟩ := (feasibleSet_nonempty hass.hq_max.le N h d_dur μ).mono
    (subset_convFeasibleSet q_max N h d_dur μ)
  obtain ⟨B_cf, hB_cf⟩ := (hCF_comp.image continuous_pairNorm).isBounded.exists_norm_le
  have hr_hi_pos : 0 < r_hi :=
    hr_pos.trans_le (hr_lo.trans (hass.rMin_lt_rMax.le.trans hr_hi))
  have hd_hi_pos : 0 < d_hi := by
    obtain ⟨c₀⟩ := hM.nonempty
    have hb := hd_bounds 0 (zero_mem_compVecSet hass.hq_max.le) c₀
    exact hd_pos.trans_le (hb.1.trans hb.2)
  set B_box : ℝ := Real.sqrt (r_hi ^ 2 + d_hi ^ 2)
  have hB_box_nn : 0 ≤ B_box := Real.sqrt_nonneg _
  set D₀ : ℝ := B_box + B_cf + 1
  have hD₀_pos : 0 < D₀ := by
    have h0 := (norm_nonneg (pairNorm v_base)).trans
      (hB_cf (pairNorm v_base) ⟨v_base, hv_base, rfl⟩)
    linarith
  have hdist₀ : ∀ {y₀ : ℝ × ℝ}, y₀ ∈ Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi →
      ∀ w ∈ CF, pairNorm (y₀ - w) ≤ D₀ := fun {y₀} hy₀ w hw ↦ by
    have hy_norm : pairNorm y₀ ≤ B_box := by
      rw [pairNorm_def]
      exact Real.sqrt_le_sqrt (add_le_add
        (sq_le_sq' (by linarith [hr_pos.le, hy₀.1.1, hr_hi_pos.le]) hy₀.1.2)
        (sq_le_sq' (by linarith [hd_pos.le, hy₀.2.1, hd_hi_pos.le]) hy₀.2.2))
    have hbw : pairNorm w ≤ B_cf := by
      have h1 := hB_cf (pairNorm w) ⟨w, hw, rfl⟩
      rwa [Real.norm_of_nonneg (pairNorm_nonneg w)] at h1
    have htri : pairNorm (y₀ - w) ≤ pairNorm y₀ + pairNorm w := by
      have : y₀ - w = y₀ + (-1 : ℝ) • w := by ext <;> simp [sub_eq_add_neg]
      rw [this]
      exact (pairNorm_add_le _ _).trans_eq (by rw [pairNorm_smul]; norm_num)
    linarith
  set s_ζ : ℝ := max 1 (Real.log (D₀ / ζ) + 1)
  have hs_ζ_pos : 0 < s_ζ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨s_ζ, hs_ζ_pos, fun {y₀} hy₀ {x v} htraj s hs ↦ ?_⟩
  have hy₀_pos : 0 < y₀.1 ∧ 0 < y₀.2 := ⟨hr_pos.trans_le hy₀.1.1, hd_pos.trans_le hy₀.2.1⟩
  have htraj' := isFFWTrajectory_iff.mp htraj
  have hs_pos : 0 < s := hs_ζ_pos.trans hs
  have hx_cont : ContinuousOn x (Set.Icc 0 s) := fun t ht ↦
    ((htraj'.2 t ht.1).1).continuousAt.continuousWithinAt
  have hv_eq (t : ℝ) (ht : 0 ≤ t) : v t = ffwTarget q_max N h d_dur μ (x t) :=
    (isFFWTrajectory_target_eq_ffwTarget hass hd hM hy₀_pos htraj ht).2.2
  have hx_pos (t : ℝ) (ht : 0 ≤ t) : 0 < (x t).1 ∧ 0 ≤ (x t).2 :=
    let hp := isFFWTrajectory_target_eq_ffwTarget hass hd hM hy₀_pos htraj ht
    ⟨hp.1, hp.2.1.le⟩
  have htar_cont : ContinuousOn (fun t ↦ ffwTarget q_max N h d_dur μ (x t)) (Set.Icc 0 s) :=
    (continuousOn_ffwTarget hass hd μ).comp hx_cont fun t ht ↦ hx_pos t ht.1
  have hF_deriv (t : ℝ) (ht : t ∈ Set.Icc 0 s) :
      HasDerivAt (fun u ↦ Real.exp u • x u) (Real.exp t • ffwTarget q_max N h d_dur μ (x t)) t := by
    have h1 := (Real.hasDerivAt_exp t).smul (htraj'.2 t ht.1).1
    refine h1.congr_deriv ?_
    rw [← hv_eq t ht.1]
    ext <;> simp <;> ring
  have hF_cont : ContinuousOn (fun u ↦ Real.exp u • ffwTarget q_max N h d_dur μ (x u))
      (Set.Icc 0 s) :=
    (Real.continuous_exp.continuousOn).smul htar_cont
  have hF_int : IntervalIntegrable (fun u ↦ Real.exp u • ffwTarget q_max N h d_dur μ (x u))
      volume 0 s := by
    rw [← Set.uIcc_of_le hs_pos.le] at hF_cont
    exact hF_cont.intervalIntegrable
  have hftc : Real.exp s • x s - x 0 =
      ∫ u in (0 : ℝ)..s, Real.exp u • ffwTarget q_max N h d_dur μ (x u) := by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ Real.exp u • x u)
      (fun u hu ↦ hF_deriv u (by rwa [Set.uIcc_of_le hs_pos.le] at hu)) hF_int
    simpa [Real.exp_zero] using hsub.symm
  have hexp_s_gt : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs_pos
  have hdenom_pos : 0 < Real.exp s - 1 := sub_pos.mpr hexp_s_gt
  set Z : ℝ := Real.exp s - 1
  let ρ_dens : ℝ → ℝ≥0 := fun u ↦ Real.toNNReal (Real.exp u / Z)
  have hρ_meas : Measurable ρ_dens :=
    (Real.continuous_exp.div_const Z).measurable.real_toNNReal
  let μ_s : Measure ℝ := (volume.restrict (Set.Ioc 0 s)).withDensity fun u ↦ (ρ_dens u : ℝ≥0∞)
  have hρ_coe (u : ℝ) : (ρ_dens u : ℝ) = Real.exp u / Z :=
    Real.coe_toNNReal _ (div_nonneg (Real.exp_pos u).le hdenom_pos.le)
  have hexp_int : IntervalIntegrable (fun u ↦ Real.exp u / Z) volume 0 s :=
    (Real.continuous_exp.div_const Z).intervalIntegrable 0 s
  have hIoc_exp : ∫ u in Set.Ioc 0 s, Real.exp u / Z = 1 := by
    rw [← intervalIntegral.integral_of_le hs_pos.le, intervalIntegral.integral_div,
      integral_exp, Real.exp_zero, div_self hdenom_pos.ne']
  have hμ_s_univ : μ_s Set.univ = 1 := by
    dsimp only [μ_s]
    have hρ_int : Integrable (fun u ↦ (ρ_dens u : ℝ)) (volume.restrict (Set.Ioc 0 s)) := by
      have h_eq : (fun u ↦ (ρ_dens u : ℝ)) = fun u ↦ Real.exp u / Z := funext hρ_coe
      rw [h_eq]
      exact hexp_int.1
    rw [withDensity_apply _ .univ, setLIntegral_univ, lintegral_coe_eq_integral _ hρ_int]
    simp only [hρ_coe, hIoc_exp, ENNReal.ofReal_one]
  have hμ_s_prob : IsProbabilityMeasure μ_s := ⟨hμ_s_univ⟩
  let g_clamp : ℝ → ℝ × ℝ := fun u ↦
    ffwTarget q_max N h d_dur μ (x (max 0 (min s u)))
  have hg_cont : Continuous g_clamp :=
    (continuousOn_ffwTarget hass hd μ).comp_continuous
      (hx_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        fun u ↦ ⟨le_max_left _ _, max_le hs_pos.le (min_le_left _ _)⟩)
      fun u ↦ hx_pos (max 0 (min s u)) (le_max_left _ _)
  have hg_eq_Ioc : ∀ u ∈ Set.Ioc 0 s, g_clamp u = ffwTarget q_max N h d_dur μ (x u) := by
    intro u hu
    dsimp only [g_clamp]
    rw [min_eq_right hu.2, max_eq_right hu.1.le]
  have hg_bdd : ∀ u, g_clamp u ∈ CF := fun u ↦
    ffwTarget_mem_convFeasibleSet hass hd.commDelay μ _
  have hg_norm_le (u : ℝ) : ‖g_clamp u‖ ≤ B_cf := by
    have h1 := hB_cf (pairNorm (g_clamp u)) ⟨g_clamp u, hg_bdd u, rfl⟩
    rw [Real.norm_of_nonneg (pairNorm_nonneg _)] at h1
    exact (norm_le_pairNorm _).trans h1
  have hμ_s_int : Integrable g_clamp μ_s :=
    Integrable.of_bound hg_cont.aestronglyMeasurable B_cf (Eventually.of_forall hg_norm_le)
  let w_avg : ℝ × ℝ := ∫ u, g_clamp u ∂μ_s
  have hw_avg_mem : w_avg ∈ CF :=
    hCF_conv.integral_mem (hCF_comp.isClosed) (Eventually.of_forall hg_bdd) hμ_s_int
  have hw_avg_eq : w_avg =
      Z⁻¹ • ∫ u in (0 : ℝ)..s, Real.exp u • ffwTarget q_max N h d_dur μ (x u) := by
    dsimp only [w_avg, μ_s]
    rw [integral_withDensity_eq_integral_smul hρ_meas g_clamp,
      ← intervalIntegral.integral_of_le hs_pos.le]
    have hcongr : ∫ u in (0 : ℝ)..s, ρ_dens u • g_clamp u =
        ∫ u in (0 : ℝ)..s, Z⁻¹ • (Real.exp u • ffwTarget q_max N h d_dur μ (x u)) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
      rw [Set.uIoc_of_le hs_pos.le] at hu
      rw [hg_eq_Ioc u hu]
      change (ρ_dens u : ℝ) • ffwTarget q_max N h d_dur μ (x u) = _
      rw [hρ_coe u, div_eq_inv_mul, mul_smul]
    rw [hcongr, intervalIntegral.integral_smul]
  have hx_rep : x s = Real.exp (-s) • y₀ + (1 - Real.exp (-s)) • w_avg := by
    have h1 : Real.exp s • x s = y₀ + Z • w_avg := by
      rw [hw_avg_eq, smul_inv_smul₀ hdenom_pos.ne', ← hftc, htraj'.1]
      abel
    have h2 : x s = Real.exp (-s) • (Real.exp s • x s) := by
      rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    rw [h2, h1, smul_add, smul_smul]
    congr 1
    rw [show Real.exp (-s) * Z = 1 - Real.exp (-s) by
      dsimp only [Z]
      rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]]
  have hsub_eq : x s - w_avg = Real.exp (-s) • (y₀ - w_avg) := by
    rw [hx_rep]
    ext <;> simp <;> ring
  have hbound : pairNorm (x s - w_avg) ≤ ζ := by
    rw [hsub_eq, pairNorm_smul, abs_of_pos (Real.exp_pos (-s))]
    have hs_gt_log : Real.log (D₀ / ζ) < s :=
      lt_of_lt_of_le (lt_add_one _) ((le_max_right (1 : ℝ) (Real.log (D₀ / ζ) + 1)).trans hs.le)
    have hexp_lt : Real.exp (-s) < ζ / D₀ := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos s) (div_pos hζ hD₀_pos), inv_div]
      exact (Real.exp_log (div_pos hD₀_pos hζ)).symm.trans_lt (Real.exp_lt_exp.mpr hs_gt_log)
    calc Real.exp (-s) * pairNorm (y₀ - w_avg)
        ≤ Real.exp (-s) * D₀ :=
          mul_le_mul_of_nonneg_left (hdist₀ hy₀ w_avg hw_avg_mem) (Real.exp_pos _).le
      _ ≤ (ζ / D₀) * D₀ := mul_le_mul_of_nonneg_right hexp_lt.le hD₀_pos.le
      _ = ζ := div_mul_cancel₀ ζ hD₀_pos.ne'
  exact mem_thickenedConvFeasible_iff.mpr ⟨w_avg, hw_avg_mem, hbound⟩

/-- Eventual `ζ`-thickening convergence of any FFW trajectory (`prop:conv_zeta`,
`main.tex` L1155–1158): for every `ζ > 0`, there is `s_ζ > 0` depending only on `x₀`, `q_max`,
`N`, `h`, `d_dur`, `μ`, and `ζ` such that every `IsFFWTrajectory` starting at `x₀` satisfies
`x s ∈ thickenedConvFeasible q_max N h d_dur μ ζ` for all `s > s_ζ`. -/
theorem isFFWTrajectory_eventually_mem_thickened (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    {x₀ : ℝ × ℝ} (hx₀ : 0 < x₀.1 ∧ 0 < x₀.2) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ s_ζ > 0, ∀ {x v : ℝ → ℝ × ℝ},
      IsFFWTrajectory q_max N h d_dur μ x₀ x v →
        ∀ s > s_ζ, x s ∈ thickenedConvFeasible q_max N h d_dur μ ζ := by
  obtain ⟨d_min, _, hd_min_pos, _, hdb⟩ := hd.commDelay.bounded_pos
  obtain ⟨s_ζ, hs_ζ_pos, hspec⟩ := isFFWTrajectory_eventually_mem_thickened_on_box hass hd hM
    (lt_min hx₀.1 hass.rMin_pos) (min_le_right _ _) (le_max_right _ _)
    (lt_min hx₀.2 hd_min_pos)
    (fun q hq c ↦ ⟨(min_le_right _ _).trans (hdb q hq c).1,
      (hdb q hq c).2.trans (le_max_right _ _)⟩) hζ
  exact ⟨s_ζ, hs_ζ_pos, fun htraj s hs ↦
    hspec ⟨⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_left _ _, le_max_left _ _⟩⟩ htraj s hs⟩

/-- Uniform finite-horizon arrival into any ball around `ffwStationaryPoint` across all starting
points `y₀` in an invariant positive box `K_box = [r_lo, r_hi] × [d_lo, d_hi]` (Claim 2
uniform-box step, `main.tex` L1162–1188). -/
theorem exists_time_isFFWTrajectory_ball_on_box (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    (hstat : StrictPseudoconvexStationaryAssump C m q_max N h d_dur μ)
    {r_lo r_hi d_lo d_hi : ℝ} (hr_pos : 0 < r_lo) (hr_lo : r_lo ≤ rMin N h)
    (hr_hi : rMax N h q_max ≤ r_hi) (hd_pos : 0 < d_lo)
    (hd_bounds : ∀ q ∈ CompVecSet m q_max, ∀ c, d_dur q c ∈ Set.Icc d_lo d_hi)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ s_th > 0, ∀ {y₀ : ℝ × ℝ}, y₀ ∈ Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi →
      ∀ {x v : ℝ → ℝ × ℝ}, IsFFWTrajectory q_max N h d_dur μ y₀ x v →
        ∀ s ≥ s_th, pairNorm (x s - ffwStationaryPoint q_max N h d_dur μ) ≤ ρ := by
  set CF := convFeasibleSet q_max N h d_dur μ
  set x_star := ffwStationaryPoint q_max N h d_dur μ
  have hH_strict_min : ∀ y ∈ CF, prodObj y ≤ prodObj x_star → y = x_star :=
    (existsUnique_isFFWFixedPoint_and_isMinOn hass hd.commDelay hM hstat).2.2.2.2.1
  have hCF_comp : IsCompact CF := isCompact_convFeasibleSet hass hd.commDelay μ
  have hsublevel_in_CF : ∃ ε_H > 0, ∀ y ∈ CF,
      prodObj y ≤ prodObj x_star + ε_H → pairNorm (y - x_star) ≤ ρ / 2 := by
    set K_far : Set (ℝ × ℝ) := CF ∩ {y | ρ / 2 ≤ pairNorm (y - x_star)}
    have hK_far_comp : IsCompact K_far := hCF_comp.inter_right
      (isClosed_le continuous_const
        (continuous_pairNorm.comp (continuous_id.sub continuous_const)))
    rcases K_far.eq_empty_or_nonempty with h_emp | h_ne
    · refine ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩
      by_contra! hgt
      have hmem : y ∈ K_far := ⟨hy, hgt.le⟩
      rw [h_emp] at hmem
      exact False.elim hmem
    · obtain ⟨y₀, hy₀, hmin_far⟩ := hK_far_comp.exists_isMinOn h_ne continuous_prodObj.continuousOn
      have hgt : prodObj x_star < prodObj y₀ := by
        by_contra! hle
        have heq := hH_strict_min y₀ hy₀.1 hle
        have hdist := hy₀.2
        change ρ / 2 ≤ pairNorm (y₀ - x_star) at hdist
        rw [heq, sub_self, pairNorm_zero] at hdist
        linarith
      refine ⟨(prodObj y₀ - prodObj x_star) / 2, by linarith, fun y hy hH_le ↦ ?_⟩
      by_contra! hgt_far
      have hge : prodObj y₀ ≤ prodObj y := hmin_far ⟨hy, hgt_far.le⟩
      linarith
  obtain ⟨ε_H, hε_H_pos, hε_H_spec⟩ := hsublevel_in_CF
  have hsublevel_thick : ∃ ζ₁ > 0, ∀ y ∈ thickenedConvFeasible q_max N h d_dur μ ζ₁,
      prodObj y ≤ prodObj x_star + ε_H / 2 → pairNorm (y - x_star) ≤ ρ := by
    set Th1 := thickenedConvFeasible q_max N h d_dur μ 1
    have hTh1_comp : IsCompact Th1 := isCompact_thickenedConvFeasible hass hd.commDelay μ
    have hH_ucont : UniformContinuousOn prodObj Th1 :=
      hTh1_comp.uniformContinuousOn_of_continuous continuous_prodObj.continuousOn
    obtain ⟨δ_H, hδ_H_pos, hδ_H_spec⟩ :=
      Metric.uniformContinuousOn_iff.mp hH_ucont (ε_H / 2) (half_pos hε_H_pos)
    set ζ₁ : ℝ := min 1 (min (ρ / 2) (δ_H / 2))
    refine ⟨ζ₁, lt_min zero_lt_one (lt_min (half_pos hρ) (half_pos hδ_H_pos)), fun y hy hH_le ↦ ?_⟩
    obtain ⟨z, hz_CF, hyz⟩ := mem_thickenedConvFeasible_iff.mp hy
    have hy_Th1 : y ∈ Th1 :=
      mem_thickenedConvFeasible_iff.mpr ⟨z, hz_CF, hyz.trans (min_le_left _ _)⟩
    have hz_Th1 : z ∈ Th1 := mem_thickenedConvFeasible_iff.mpr ⟨z, hz_CF, by simp⟩
    have hdist_yz : dist y z < δ_H := by
      rw [dist_eq_norm]
      exact ((norm_le_pairNorm _).trans hyz).trans_lt
        ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_H_pos)))
    have hH_diff : |prodObj y - prodObj z| < ε_H / 2 := by
      rw [← Real.dist_eq]
      exact hδ_H_spec y hy_Th1 z hz_Th1 hdist_yz
    have hz_H_le : prodObj z ≤ prodObj x_star + ε_H := by linarith [(abs_lt.mp hH_diff).1]
    have hz_dist : pairNorm (z - x_star) ≤ ρ / 2 := hε_H_spec z hz_CF hz_H_le
    have hyz_le : pairNorm (y - z) ≤ ρ / 2 :=
      hyz.trans ((min_le_right _ _).trans (min_le_left _ _))
    have htri : pairNorm (y - x_star) ≤ pairNorm (y - z) + pairNorm (z - x_star) := by
      have : y - x_star = (y - z) + (z - x_star) := by abel
      rw [this]
      exact pairNorm_add_le _ _
    linarith
  obtain ⟨ζ₁, hζ₁_pos, hζ₁_spec⟩ := hsublevel_thick
  obtain ⟨δ_ball, hδ_ball_pos, hδ_ball_spec⟩ :=
    Metric.continuousAt_iff.mp continuous_prodObj.continuousAt (ε_H / 2) (half_pos hε_H_pos)
  set ω : ℝ := min (ρ / 2) (δ_ball / 2)
  have hω_pos : 0 < ω := lt_min (half_pos hρ) (half_pos hδ_ball_pos)
  obtain ⟨ζ₂, hζ₂_pos, ξ', hξ'_pos, hgap_thick⟩ :=
    exists_fwGap_lt_neg_on_thickened hass hd.commDelay hM hstat hω_pos
  have hball_H_spec : ∀ y : ℝ × ℝ,
      pairNorm (y - x_star) ≤ ω → prodObj y ≤ prodObj x_star + ε_H / 2 := fun y hy ↦ by
    have hdist : dist y x_star < δ_ball := by
      rw [dist_eq_norm]
      exact ((norm_le_pairNorm _).trans (hy.trans (min_le_right _ _))).trans_lt
        (half_lt_self hδ_ball_pos)
    have h1 := hδ_ball_spec hdist
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).2]
  set ζ : ℝ := min ζ₁ ζ₂
  have hζ_pos : 0 < ζ := lt_min hζ₁_pos hζ₂_pos
  obtain ⟨s_ζ, hs_ζ_pos, hthick⟩ := isFFWTrajectory_eventually_mem_thickened_on_box hass hd hM
    hr_pos hr_lo hr_hi hd_pos hd_bounds hζ_pos
  have hr_hi_pos : 0 < r_hi :=
    hr_pos.trans_le (hr_lo.trans (hass.rMin_lt_rMax.le.trans hr_hi))
  have hd_hi_pos : 0 < d_hi := by
    obtain ⟨c₀⟩ := hM.nonempty
    have hb := hd_bounds 0 (zero_mem_compVecSet hass.hq_max.le) c₀
    exact hd_pos.trans_le (hb.1.trans hb.2)
  have hbox_all : ∀ {y₀ : ℝ × ℝ}, y₀ ∈ Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi →
      ∀ {x v : ℝ → ℝ × ℝ}, IsFFWTrajectory q_max N h d_dur μ y₀ x v →
      ∀ s ≥ 0, (x s).1 ≤ r_hi ∧ (x s).2 ≤ d_hi ∧ 0 ≤ prodObj (x s) := by
    intro y₀ hy₀ x v htraj s hs
    have hy₀_pos : 0 < y₀.1 ∧ 0 < y₀.2 := ⟨hr_pos.trans_le hy₀.1.1, hd_pos.trans_le hy₀.2.1⟩
    have hmem := isFFWTrajectory_mem_box hass hM hr_lo hr_hi hd_bounds hy₀ htraj hs
    have hp := isFFWTrajectory_target_eq_ffwTarget hass hd hM hy₀_pos htraj hs
    exact ⟨hmem.1.2, hmem.2.2, mul_nonneg hp.1.le hp.2.1.le⟩
  set M_H : ℝ := r_hi * d_hi
  have hMH_nn : 0 ≤ M_H := mul_nonneg hr_hi_pos.le hd_hi_pos.le
  set a : ℝ := s_ζ + 1
  have ha_gt : s_ζ < a := lt_add_one s_ζ
  have ha_pos : 0 < a := hs_ζ_pos.trans ha_gt
  set b : ℝ := a + (M_H + 1) / ξ'
  have hb_gt : a < b := lt_add_of_pos_right a (div_pos (by linarith) hξ'_pos)
  refine ⟨b, ha_pos.trans hb_gt, fun {y₀} hy₀ {x v} htraj s hs ↦ ?_⟩
  have hy₀_pos : 0 < y₀.1 ∧ 0 < y₀.2 := ⟨hr_pos.trans_le hy₀.1.1, hd_pos.trans_le hy₀.2.1⟩
  have htraj' := isFFWTrajectory_iff.mp htraj
  have hthick_s (t : ℝ) (ht : a ≤ t) : x t ∈ thickenedConvFeasible q_max N h d_dur μ ζ :=
    hthick hy₀ htraj t (ha_gt.trans_le ht)
  have hthick_sub {ζ' : ℝ} (hζ' : ζ ≤ ζ') {t : ℝ} (ht : a ≤ t) :
      x t ∈ thickenedConvFeasible q_max N h d_dur μ ζ' := by
    obtain ⟨w, hw, hxw⟩ := mem_thickenedConvFeasible_iff.mp (hthick_s t ht)
    exact mem_thickenedConvFeasible_iff.mpr ⟨w, hw, hxw.trans hζ'⟩
  have hH_deriv (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun u ↦ prodObj (x u)) (fwGap CF (x t)) t := by
    have hd1 : HasDerivAt (fun u ↦ (x u).1) (v t - x t).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (htraj'.2 t ht).1
    have hd2 : HasDerivAt (fun u ↦ (x u).2) (v t - x t).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (htraj'.2 t ht).1
    have hd_prod : HasDerivAt (fun u ↦ prodObj (x u))
        (pairDot (gradProdObj (x t)) (v t - x t)) t := by
      refine (hd1.mul hd2).congr_deriv ?_
      simp [pairDot_apply, gradProdObj_apply]; ring
    have hv_eq := (isFFWTrajectory_target_eq_ffwTarget hass hd hM hy₀_pos htraj ht).2.2
    rw [hv_eq, pairDot_ffwTarget_sub_eq_fwGap hass hd.commDelay hM (x t)] at hd_prod
    exact hd_prod
  have hH_cont (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
      IntervalIntegrable (fun u ↦ fwGap CF (x u)) volume t₁ t₂ := by
    have hx_cont : ContinuousOn x (Set.Icc t₁ t₂) := fun u hu ↦
      ((htraj'.2 u (ht₁.trans hu.1)).1).continuousAt.continuousWithinAt
    have hcomp := (continuous_fwGap_convFeasibleSet hass hd.commDelay μ).comp_continuousOn hx_cont
    rw [← Set.uIcc_of_le ht₁₂] at hcomp
    exact hcomp.intervalIntegrable
  have hH_ftc {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
      prodObj (x t₂) - prodObj (x t₁) = ∫ u in t₁..t₂, fwGap CF (x u) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hH_deriv u (ht₁.trans (Set.uIcc_of_le ht₁₂ ▸ hu).1))
      (hH_cont t₁ t₂ ht₁ ht₁₂)).symm
  have hex_hit : ∃ t_hit ∈ Set.Icc a b, pairNorm (x t_hit - x_star) ≤ ω := by
    by_contra! hall
    have hneg_int : ∀ u ∈ Set.Icc a b, fwGap CF (x u) ≤ -ξ' := fun u hu ↦
      (hgap_thick (x u) (hthick_sub (min_le_right _ _) hu.1) (hall u hu).le).le
    have hint_le : ∫ u in a..b, fwGap CF (x u) ≤ (b - a) * (-ξ') := by
      have h1 := intervalIntegral.integral_mono_on hb_gt.le (hH_cont a b ha_pos.le hb_gt.le)
        intervalIntegrable_const fun u hu ↦ hneg_int u hu
      simpa [intervalIntegral.integral_const] using h1
    have hftc_ab := hH_ftc ha_pos.le hb_gt.le
    have hb_nn := (hbox_all hy₀ htraj b (ha_pos.le.trans hb_gt.le)).2.2
    have hba_eq : (b - a) * (-ξ') = -(M_H + 1) := by
      dsimp only [b]; field_simp [hξ'_pos.ne']; ring
    have ha_le_MH : prodObj (x a) ≤ M_H := by
      have ha_box := hbox_all hy₀ htraj a ha_pos.le
      have ha1 := (isFFWTrajectory_target_eq_ffwTarget hass hd hM hy₀_pos htraj ha_pos.le).1
      have ha2 := (isFFWTrajectory_target_eq_ffwTarget hass hd hM hy₀_pos htraj ha_pos.le).2.1
      rw [prodObj_apply]
      exact mul_le_mul ha_box.1 ha_box.2.1 ha2.le (ha1.le.trans ha_box.1)
    linarith
  obtain ⟨t_hit, ht_hit_Icc, ht_hit_ball⟩ := hex_hit
  have hH_hit : prodObj (x t_hit) ≤ prodObj x_star + ε_H / 2 :=
    hball_H_spec (x t_hit) ht_hit_ball
  have hH_s : prodObj (x s) ≤ prodObj x_star + ε_H / 2 := by
    by_contra! hgt_s
    have ht_hit_le_s : t_hit ≤ s := ht_hit_Icc.2.trans hs
    have hx_cont_Icc : ContinuousOn x (Set.Icc t_hit s) := fun u hu ↦
      ((htraj'.2 u (ha_pos.le.trans (ht_hit_Icc.1.trans hu.1))).1).continuousAt.continuousWithinAt
    let H_clamp : ℝ → ℝ := fun u ↦ prodObj (x (max t_hit (min s u)))
    have hH_clamp_cont : Continuous H_clamp :=
      continuous_prodObj.comp (hx_cont_Icc.comp_continuous
        (continuous_const.max (continuous_const.min continuous_id))
        fun u ↦ ⟨le_max_left _ _, max_le ht_hit_le_s (min_le_left _ _)⟩)
    have hH_clamp_eq {u : ℝ} (hu : u ∈ Set.Icc t_hit s) : H_clamp u = prodObj (x u) := by
      dsimp only [H_clamp]; rw [min_eq_right hu.2, max_eq_right hu.1]
    let Bad : Set ℝ := Set.Icc t_hit s ∩ H_clamp ⁻¹' Set.Iic (prodObj x_star + ε_H / 2)
    have hBad_comp : IsCompact Bad :=
      isCompact_Icc.inter_right (isClosed_Iic.preimage hH_clamp_cont)
    have hBad_ne : Bad.Nonempty :=
      ⟨t_hit, ⟨le_rfl, ht_hit_le_s⟩, by
        change H_clamp t_hit ≤ prodObj x_star + ε_H / 2
        rwa [hH_clamp_eq ⟨le_rfl, ht_hit_le_s⟩]⟩
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := hBad_comp.exists_isMaxOn hBad_ne continuousOn_id
    have ht₀_H_le : prodObj (x t₀) ≤ prodObj x_star + ε_H / 2 := by
      rw [← hH_clamp_eq ht₀_mem.1]; exact ht₀_mem.2
    have ht₀_lt_s : t₀ < s := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ by
      rw [heq] at ht₀_H_le; linarith
    have hgt_on_Ioc : ∀ u ∈ Set.Ioc t₀ s, prodObj x_star + ε_H / 2 < prodObj (x u) := fun u hu ↦ by
      by_contra! hle
      have hu_Bad : u ∈ Bad :=
        ⟨⟨ht₀_mem.1.1.trans hu.1.le, hu.2⟩, by
          change H_clamp u ≤ prodObj x_star + ε_H / 2
          rwa [hH_clamp_eq ⟨ht₀_mem.1.1.trans hu.1.le, hu.2⟩]⟩
      exact absurd (ht₀_max hu_Bad) (not_le_of_gt hu.1)
    have hderiv_neg (u : ℝ) (hu : u ∈ Set.Ioc t₀ s) : fwGap CF (x u) ≤ 0 := by
      have hu_ge_a : a ≤ u := ht_hit_Icc.1.trans (ht₀_mem.1.1.trans hu.1.le)
      have hy_not_ball : ω ≤ pairNorm (x u - x_star) := by
        by_contra! hlt_ball
        exact absurd (hball_H_spec (x u) hlt_ball.le) (not_le_of_gt (hgt_on_Ioc u hu))
      exact (hgap_thick (x u) (hthick_sub (min_le_right _ _) hu_ge_a) hy_not_ball).le.trans
        (by linarith)
    have ht₀_nn : 0 ≤ t₀ := ha_pos.le.trans (ht_hit_Icc.1.trans ht₀_mem.1.1)
    have hint_le : ∫ u in t₀..s, fwGap CF (x u) ≤ 0 := by
      rw [intervalIntegral.integral_of_le ht₀_lt_s.le]
      exact setIntegral_nonpos measurableSet_Ioc fun u hu ↦ hderiv_neg u hu
    have hftc_t0 := hH_ftc ht₀_nn ht₀_lt_s.le
    linarith
  exact hζ₁_spec (x s) (hthick_sub (min_le_left _ _) (ht_hit_Icc.1.trans (ht_hit_Icc.2.trans hs)))
    hH_s

/-- Uniform finite-horizon arrival into any ball around `ffwStationaryPoint` (Claim 2
intermediate step, `main.tex` L1162–1188): for every `ρ > 0` and positive initial point `x₀`,
there exists `s_th > 0` depending only on `(C, m, q_max, N, h, d_dur, μ, x₀, ρ)` such that
every `IsFFWTrajectory` starting at `x₀` satisfies `pairNorm (x s - ffwStationaryPoint ...) ≤ ρ`
for all `s ≥ s_th`. -/
theorem exists_time_isFFWTrajectory_ball (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    (hstat : StrictPseudoconvexStationaryAssump C m q_max N h d_dur μ)
    {x₀ : ℝ × ℝ} (hx₀ : 0 < x₀.1 ∧ 0 < x₀.2) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ s_th > 0, ∀ {x v : ℝ → ℝ × ℝ},
      IsFFWTrajectory q_max N h d_dur μ x₀ x v →
        ∀ s ≥ s_th, pairNorm (x s - ffwStationaryPoint q_max N h d_dur μ) ≤ ρ := by
  obtain ⟨d_min, _, hd_min_pos, _, hdb⟩ := hd.commDelay.bounded_pos
  obtain ⟨s_th, hs_th_pos, hspec⟩ := exists_time_isFFWTrajectory_ball_on_box hass hd hM hstat
    (lt_min hx₀.1 hass.rMin_pos) (min_le_right _ _) (le_max_right _ _)
    (lt_min hx₀.2 hd_min_pos)
    (fun q hq c ↦ ⟨(min_le_right _ _).trans (hdb q hq c).1,
      (hdb q hq c).2.trans (le_max_right _ _)⟩) hρ
  exact ⟨s_th, hs_th_pos, fun htraj s hs ↦
    hspec ⟨⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_left _ _, le_max_left _ _⟩⟩ htraj s hs⟩

/-- Global asymptotic convergence of every FFW trajectory starting in the positive orthant to
`ffwStationaryPoint` (Claim 2, `main.tex` L1162–1192). -/
theorem tendsto_isFFWTrajectory_ffwStationaryPoint (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    (hstat : StrictPseudoconvexStationaryAssump C m q_max N h d_dur μ)
    {x₀ : ℝ × ℝ} (hx₀ : 0 < x₀.1 ∧ 0 < x₀.2) {x v : ℝ → ℝ × ℝ}
    (htraj : IsFFWTrajectory q_max N h d_dur μ x₀ x v) :
    Tendsto x atTop (𝓝 (ffwStationaryPoint q_max N h d_dur μ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s_th, _, hball⟩ := exists_time_isFFWTrajectory_ball hass hd hM hstat hx₀ (half_pos hε)
  refine ⟨s_th, fun s hs ↦ ?_⟩
  rw [dist_eq_norm]
  exact ((norm_le_pairNorm _).trans (hball htraj s hs)).trans_lt (half_lt_self hε)

end FFWConvergence

/-! ### 2. Measurability and Compact-Horizon Asymptotic Optimality of NAC-FL (`th:asympt_opt`) -/

section AsymptoticOptimality

section Measurability
variable {C : Type*} {m : ℕ}

private lemma nacflIterFixed_congr_prefix (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (sel : (ℝ × ℝ) → C → Fin m → ℝ) (β : ℝ) (x₀ : ℝ × ℝ)
    (n : ℕ) {ω₁ ω₂ : ℕ → C} (heq : ∀ k < n, ω₁ k = ω₂ k) :
    nacflIterFixed N h d_dur sel β x₀ ω₁ n = nacflIterFixed N h d_dur sel β x₀ ω₂ n := by
  rw [nacflIterFixed_def, nacflIterFixed_def]
  induction n with
  | zero => simp [nacflIter_zero]
  | succ n ih =>
    have heq_n : ∀ k < n, ω₁ k = ω₂ k := fun k hk ↦ heq k (hk.trans (Nat.lt_succ_self n))
    have hprev := ih heq_n
    simp only [nacflIter_succ, hprev, heq n (Nat.lt_succ_self n)]

/-- Measurability of `ω ↦ nacflIterFixed N h d_dur sel β x₀ ω n` on `ℕ → C` for any countable
state space `C`. -/
theorem measurable_nacflIterFixed [Countable C] [MeasurableSpace C]
    [MeasurableSingletonClass C] (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (sel : (ℝ × ℝ) → C → Fin m → ℝ) (β : ℝ) (x₀ : ℝ × ℝ)
    (n : ℕ) :
    Measurable (fun ω : ℕ → C ↦ nacflIterFixed N h d_dur sel β x₀ ω n) := by
  rcases isEmpty_or_nonempty C with h_emp | h_ne
  · intro s _; rcases Set.eq_empty_or_nonempty s with rfl | ⟨y, hy⟩
    · simp
    · by_cases hx : (∃ ω : ℕ → C, True)
      · obtain ⟨ω, _⟩ := hx; exact False.elim (h_emp.false (ω 0))
      · convert MeasurableSet.empty
        ext ω; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro _; exact hx ⟨ω, trivial⟩
  · obtain ⟨c₀⟩ := h_ne
    let proj : (ℕ → C) → Fin n → C := fun ω i ↦ ω i.1
    let extW : (Fin n → C) → ℕ → C := fun w k ↦ if hk : k < n then w ⟨k, hk⟩ else c₀
    have hproj : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    have heq : (fun ω : ℕ → C ↦ nacflIterFixed N h d_dur sel β x₀ ω n) =
        (fun w : Fin n → C ↦ nacflIterFixed N h d_dur sel β x₀ (extW w) n) ∘ proj :=
      funext fun ω ↦ nacflIterFixed_congr_prefix N h d_dur sel β x₀ n fun k hk ↦ by
        simp [extW, proj, hk]
    rw [heq]
    exact (measurable_of_countable _).comp hproj

/-- Measurability of `ω ↦ nacflScaledProcess N h d_dur sel β x₀ ω s` on `ℕ → C`. -/
theorem measurable_nacflScaledProcess [Countable C] [MeasurableSpace C]
    [MeasurableSingletonClass C] (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (sel : (ℝ × ℝ) → C → Fin m → ℝ) (β : ℝ) (x₀ : ℝ × ℝ)
    (s : ℝ) :
    Measurable (fun ω : ℕ → C ↦ nacflScaledProcess N h d_dur sel β x₀ ω s) := by
  simpa [nacflScaledProcess_def] using measurable_nacflIterFixed N h d_dur sel β x₀ ⌊s / β⌋₊

/-- Measurability of the compact-interval supremum event
`{ω | ρ < ⨆ s ∈ Set.Icc s_lo s_hi, pairNorm (nacflScaledProcess ... β x₀ ω s - x_star)}`. -/
private lemma measurableSet_sup_nacflScaledProcess_gt [Countable C] [MeasurableSpace C]
    [MeasurableSingletonClass C] (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (sel : (ℝ × ℝ) → C → Fin m → ℝ) (β : ℝ) (hβ : 0 < β)
    (x₀ x_star : ℝ × ℝ) (s_lo s_hi ρ : ℝ) (hs : s_lo ≤ s_hi) (hs0 : 0 ≤ s_lo) :
    MeasurableSet {ω : ℕ → C | ρ < ⨆ s ∈ Set.Icc s_lo s_hi,
      pairNorm (nacflScaledProcess N h d_dur sel β x₀ ω s - x_star)} := by
  let N_hi : ℕ := ⌊s_hi / β⌋₊
  have hcongr {ω₁ ω₂ : ℕ → C} (heq : ∀ k ≤ N_hi, ω₁ k = ω₂ k) :
      (⨆ s ∈ Set.Icc s_lo s_hi,
        pairNorm (nacflScaledProcess N h d_dur sel β x₀ ω₁ s - x_star)) =
      (⨆ s ∈ Set.Icc s_lo s_hi,
        pairNorm (nacflScaledProcess N h d_dur sel β x₀ ω₂ s - x_star)) := by
    refine iSup_congr fun s ↦ iSup_congr fun hsmem ↦ ?_
    rw [nacflScaledProcess_apply, nacflScaledProcess_apply]
    have hfl_le : ⌊s / β⌋₊ ≤ N_hi := Nat.floor_mono (div_le_div_of_nonneg_right hsmem.2 hβ.le)
    rw [nacflIterFixed_congr_prefix N h d_dur sel β x₀ ⌊s / β⌋₊
      fun k hk ↦ heq k (hk.le.trans hfl_le)]
  let proj : (ℕ → C) → Fin (N_hi + 1) → C := fun ω i ↦ ω i.1
  let extW : (Fin (N_hi + 1) → C) → ℕ → C :=
    fun w k ↦ w ⟨min k N_hi, Nat.lt_succ_of_le (Nat.min_le_right k N_hi)⟩
  have hproj : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hmeas_sup : Measurable (fun ω : ℕ → C ↦ ⨆ s ∈ Set.Icc s_lo s_hi,
      pairNorm (nacflScaledProcess N h d_dur sel β x₀ ω s - x_star)) := by
    have heq : (fun ω : ℕ → C ↦ ⨆ s ∈ Set.Icc s_lo s_hi,
          pairNorm (nacflScaledProcess N h d_dur sel β x₀ ω s - x_star)) =
        (fun w : Fin (N_hi + 1) → C ↦ ⨆ s ∈ Set.Icc s_lo s_hi,
          pairNorm (nacflScaledProcess N h d_dur sel β x₀ (extW w) s - x_star)) ∘ proj :=
      funext fun ω ↦ hcongr fun k hk ↦ by simp [extW, proj, Nat.min_eq_left hk]
    rw [heq]
    exact (measurable_of_countable _).comp hproj
  have _ := hs
  have _ := hs0
  exact measurableSet_lt measurable_const hmeas_sup

end Measurability

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
  {m : ℕ} {q_max : ℝ} {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ}
  {M : Matrix C C ℝ} {μ : C → ℝ}

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- Pathwise compact-horizon convergence of the NAC-FL scaled process along every Markov-SLLN
sample path `ω`: for every `ρ > 0`, there is `s_th(ρ) > 0` such that on every compact interval
`[s_th(ρ), T]`, `pairNorm (nacflScaledProcess ... β x₀ ω s - ffwStationaryPoint ...) ≤ ρ`
uniformly for all sufficiently small `β > 0`. -/
theorem nacfl_tendsto_compact_horizon_of_slln (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    (hstat : StrictPseudoconvexStationaryAssump C m q_max N h d_dur μ)
    {x₀ : ℝ × ℝ} (hx₀ : 0 < x₀.1 ∧ 0 < x₀.2)
    {sel : (ℝ × ℝ) → C → Fin m → ℝ} (hsel : IsGreedyNACFLSelector m q_max N h d_dur sel)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ s_th > 0, ∀ T ≥ s_th, ∀ {ω : ℕ → C},
      (∀ c : C, Tendsto (fun n : ℕ ↦
        (((Finset.range n).filter fun k ↦ ω k = c).card : ℝ) / (n : ℝ)) atTop (𝓝 (μ c))) →
        ∀ᶠ β in 𝓝[>] (0 : ℝ),
          ∀ s ∈ Set.Icc s_th T,
            pairNorm (nacflScaledProcess N h d_dur sel β x₀ ω s -
              ffwStationaryPoint q_max N h d_dur μ) ≤ ρ := by
  set x_star := ffwStationaryPoint q_max N h d_dur μ
  obtain ⟨s_th, hs_th_pos, hball⟩ :=
    exists_time_isFFWTrajectory_ball hass hd hM hstat hx₀ (half_pos hρ)
  refine ⟨s_th, hs_th_pos, fun T hT ω hω ↦ ?_⟩
  by_contra! hfreq
  have hfreq_seq : ∀ k : ℕ, ∃ β_k ∈ Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 2)),
      ∃ s ∈ Set.Icc s_th T,
        ρ < pairNorm (nacflScaledProcess N h d_dur sel β_k x₀ ω s - x_star) := fun k ↦ by
    have hnot := (Filter.not_eventually.mp hfreq)
    have hex := (hnot.and_eventually (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2)))
      ).exists
    obtain ⟨β_k, ⟨hbad, hmem⟩⟩ := hex
    push Not at hbad
    exact ⟨β_k, hmem, hbad⟩
  choose β hβ_Ioo s_bad hs_bad hbad_gt using hfreq_seq
  have hβ_mem (k : ℕ) : β k ∈ Set.Ioo (0 : ℝ) 1 := by
    have h1 : 1 / ((k : ℝ) + 2) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    exact ⟨(hβ_Ioo k).1, (hβ_Ioo k).2.trans_le h1⟩
  have hβ_lim : Tendsto β atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ (hβ_mem k).1.le) (fun k ↦ (hβ_Ioo k).2.le) ?_
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    exact h1.congr fun k ↦ by dsimp only [Function.comp_def]; push_cast; ring
  obtain ⟨φ, _, x, htraj, hunif⟩ := exists_subseq_tendsto_isFFWTrajectory_of_slln hass hd hM hω hx₀
    hsel hβ_mem hβ_lim
  have hT_pos : 0 < T := hs_th_pos.trans_le hT
  have hunif_T := hunif T hT_pos
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hunif_T (ρ / 2) (half_pos hρ)
  set k := φ K₀
  have hs_bad_Icc : s_bad k ∈ Set.Icc 0 T := ⟨hs_th_pos.le.trans (hs_bad k).1, (hs_bad k).2⟩
  have hsup_lt : ⨆ s ∈ Set.Icc 0 T,
      pairNorm (nacflScaledProcess N h d_dur sel (β k) x₀ ω s - x s) < ρ / 2 := by
    have h1 := hK₀ K₀ le_rfl
    rw [Real.dist_eq, sub_zero] at h1
    exact lt_of_le_of_lt (le_abs_self _) h1
  obtain ⟨d_min, d_max, hd_min_pos, _, hdb⟩ := hd.commDelay.bounded_pos
  set r_lo := min x₀.1 (rMin N h)
  set r_hi := max x₀.1 (rMax N h q_max)
  set d_lo := min x₀.2 d_min
  set d_hi := max x₀.2 d_max
  set B_sup := 2 * Real.sqrt (r_hi ^ 2 + d_hi ^ 2)
  have hB_pos : 0 ≤ B_sup := by positivity
  have hr_pos : 0 < r_lo := lt_min hx₀.1 hass.rMin_pos
  have hd_pos : 0 < d_lo := lt_min hx₀.2 hd_min_pos
  have hx₀_box : x₀ ∈ Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi :=
    ⟨⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_left _ _, le_max_left _ _⟩⟩
  have hbox_norm (z : ℝ × ℝ) (hz : z ∈ Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi) :
      pairNorm z ≤ Real.sqrt (r_hi ^ 2 + d_hi ^ 2) := by
    rw [pairNorm_def]
    exact Real.sqrt_le_sqrt (add_le_add
      (sq_le_sq' (by linarith [hr_pos.le, hz.1.1, hz.1.2]) hz.1.2)
      (sq_le_sq' (by linarith [hd_pos.le, hz.2.1, hz.2.2]) hz.2.2))
  have hd_bds : ∀ q ∈ CompVecSet m q_max, ∀ c, d_dur q c ∈ Set.Icc d_lo d_hi :=
    fun q hq c ↦ ⟨(min_le_right _ _).trans (hdb q hq c).1,
      (hdb q hq c).2.trans (le_max_right _ _)⟩
  have hpt_le : pairNorm (nacflScaledProcess N h d_dur sel (β k) x₀ ω (s_bad k) - x (s_bad k)) ≤
      ⨆ s ∈ Set.Icc 0 T,
        pairNorm (nacflScaledProcess N h d_dur sel (β k) x₀ ω s - x s) := by
    refine (le_ciSup ?_ (s_bad k)).trans' ?_
    · refine ⟨B_sup, Set.forall_mem_range.mpr fun s ↦ ?_⟩
      by_cases hs0 : s ∈ Set.Icc 0 T
      · rw [ciSup_pos hs0]
        have h1 : nacflScaledProcess N h d_dur sel (β k) x₀ ω s ∈
            Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi := by
          rw [nacflScaledProcess_apply]
          exact nacflIterFixed_mem_box hass (fun e c ↦ (isGreedyNACFLSelector_iff.mp hsel e c).1)
            (min_le_right _ _) (le_max_right _ _) hd_bds ⟨(hβ_mem k).1.le, (hβ_mem k).2.le⟩
            hx₀_box ω _
        have h2 : x s ∈ Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi :=
          isFFWTrajectory_mem_box hass hM (min_le_right _ _) (le_max_right _ _) hd_bds
            hx₀_box htraj hs0.1
        have hsub : nacflScaledProcess N h d_dur sel (β k) x₀ ω s - x s =
            nacflScaledProcess N h d_dur sel (β k) x₀ ω s + (-1 : ℝ) • x s := by
          ext <;> simp [sub_eq_add_neg]
        rw [hsub]
        have htri : pairNorm (nacflScaledProcess N h d_dur sel (β k) x₀ ω s + (-1 : ℝ) • x s) ≤
            pairNorm (nacflScaledProcess N h d_dur sel (β k) x₀ ω s) + pairNorm (x s) :=
          (pairNorm_add_le _ _).trans_eq (by rw [pairNorm_smul]; norm_num)
        have h1b : pairNorm (nacflScaledProcess N h d_dur sel (β k) x₀ ω s) ≤
            Real.sqrt (r_hi ^ 2 + d_hi ^ 2) := hbox_norm _ h1
        have h2b : pairNorm (x s) ≤ Real.sqrt (r_hi ^ 2 + d_hi ^ 2) := hbox_norm _ h2
        dsimp only [B_sup]
        linarith
      · have : IsEmpty (s ∈ Set.Icc 0 T) := ⟨hs0⟩
        rw [Real.iSup_of_isEmpty]; exact hB_pos
    · rw [ciSup_pos hs_bad_Icc]
  have hx_ball := hball htraj (s_bad k) (hs_bad k).1
  have htri : pairNorm (nacflScaledProcess N h d_dur sel (β k) x₀ ω (s_bad k) - x_star) ≤
      pairNorm (nacflScaledProcess N h d_dur sel (β k) x₀ ω (s_bad k) - x (s_bad k)) +
        pairNorm (x (s_bad k) - x_star) := by
    have heq : nacflScaledProcess N h d_dur sel (β k) x₀ ω (s_bad k) - x_star =
        (nacflScaledProcess N h d_dur sel (β k) x₀ ω (s_bad k) - x (s_bad k)) +
          (x (s_bad k) - x_star) := by abel
    rw [heq]; exact pairNorm_add_le _ _
  linarith [hbad_gt k]

/-- Compact-horizon asymptotic optimality in probability of fixed-step-size NAC-FL (`th:asympt_opt`,
`main.tex` L633–653, L1194–1205): for every `ρ > 0`, there exists `s_th > 0` such that on every
compact horizon `[s_th, T]` (`s_th ≤ T`), the `networkChainLaw`-probability that
`sup_{s ∈ [s_th, T]} pairNorm (nacflScaledProcess ... β x₀ ω s - ffwStationaryPoint ...) > ρ`
vanishes as `β → 0⁺`, and `ffwStationaryPoint` attains the minimum of `wctProxy` over stationary
policies via an optimal policy `π_star`. -/
theorem nacfl_asymptotic_optimality_compact_horizon (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    (hstat : StrictPseudoconvexStationaryAssump C m q_max N h d_dur μ)
    {x₀ : ℝ × ℝ} (hx₀ : 0 < x₀.1 ∧ 0 < x₀.2)
    {sel : (ℝ × ℝ) → C → Fin m → ℝ} (hsel : IsGreedyNACFLSelector m q_max N h d_dur sel) :
    (∃ π_star : C → Fin m → ℝ, IsStationaryPolicy q_max π_star ∧
      ffwStationaryPoint q_max N h d_dur μ = (tildeR N h μ π_star, tildeD d_dur μ π_star) ∧
      IsMinOn (wctProxy N h d_dur μ) {π | IsStationaryPolicy q_max π} π_star) ∧
    ∀ {ρ : ℝ}, 0 < ρ → ∃ s_th > 0, ∀ T ≥ s_th,
      Tendsto (fun β : ℝ ↦ hM.networkChainLaw.real {ω : ℕ → C |
        ρ < ⨆ s ∈ Set.Icc s_th T,
          pairNorm (nacflScaledProcess N h d_dur sel β x₀ ω s -
            ffwStationaryPoint q_max N h d_dur μ)})
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨_, _, _, _, _, hpi⟩ :=
    existsUnique_isFFWFixedPoint_and_isMinOn hass hd.commDelay hM hstat
  refine ⟨hpi, fun {ρ} hρ ↦ ?_⟩
  obtain ⟨s_th, hs_th_pos, hslln⟩ :=
    nacfl_tendsto_compact_horizon_of_slln hass hd hM hstat hx₀ hsel hρ
  refine ⟨s_th, hs_th_pos, fun T hT ↦ ?_⟩
  let P := hM.networkChainLaw
  have hP_prob : IsProbabilityMeasure P := inferInstance
  set x_star := ffwStationaryPoint q_max N h d_dur μ
  let Bad (β : ℝ) : Set (ℕ → C) := {ω : ℕ → C |
    ρ < ⨆ s ∈ Set.Icc s_th T, pairNorm (nacflScaledProcess N h d_dur sel β x₀ ω s - x_star)}
  have hae_slln : ∀ᵐ ω ∂P, ∀ c : C, Tendsto (fun n : ℕ ↦
      (((Finset.range n).filter fun k ↦ ω k = c).card : ℝ) / (n : ℝ)) atTop (𝓝 (μ c)) :=
    ae_tendsto_empiricalFreq_networkChainLaw hM
  have hE_lim : Tendsto (fun β : ℝ ↦ P.real (Bad β)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpt_ae : ∀ᵐ ω ∂P, ∀ᶠ β in 𝓝[>] (0 : ℝ), ω ∉ Bad β := by
      refine hae_slln.mono fun ω hω ↦ ?_
      refine (hslln T hT hω).mono fun β hβ ↦ ?_
      change ¬ (ρ < ⨆ s ∈ Set.Icc s_th T,
        pairNorm (nacflScaledProcess N h d_dur sel β x₀ ω s - x_star))
      rw [not_lt]
      refine ciSup_le fun s ↦ ?_
      by_cases hs : s ∈ Set.Icc s_th T
      · rw [ciSup_pos hs]; exact hβ s hs
      · have : IsEmpty (s ∈ Set.Icc s_th T) := ⟨hs⟩
        rw [Real.iSup_of_isEmpty]; exact hρ.le
    by_contra! hfreq
    have hex_seq : ∀ k : ℕ, ∃ β_k ∈ Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 2)),
        ε ≤ P.real (Bad β_k) := fun k ↦ by
      have hnot := Filter.not_eventually.mp hfreq
      have hex := (hnot.and_eventually
        (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2)))).exists
      obtain ⟨β_k, ⟨hbad, hmem⟩⟩ := hex
      push Not at hbad
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hbad
      exact ⟨β_k, hmem, hbad⟩
    choose β hβ_Ioo hβ_ge using hex_seq
    have hβ_lim : Tendsto β atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ (hβ_Ioo k).1.le) (fun k ↦ (hβ_Ioo k).2.le) ?_
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      exact h1.congr fun k ↦ by dsimp only [Function.comp_def]; push_cast; ring
    let Tail (k : ℕ) : Set (ℕ → C) := ⋃ m ≥ k, Bad (β m)
    have hBad_meas (k : ℕ) : MeasurableSet (Bad (β k)) :=
      measurableSet_sup_nacflScaledProcess_gt N h d_dur sel (β k) (hβ_Ioo k).1 x₀ x_star s_th T
        ρ hT hs_th_pos.le
    have hTail_meas (k : ℕ) : MeasurableSet (Tail k) :=
      MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ hBad_meas m
    have hTail_anti : Antitone Tail := fun a b hab ↦
      Set.iUnion_mono fun m ↦ Set.iUnion_subset fun hm ↦ Set.subset_iUnion_of_subset (hab.trans hm)
        Subset.rfl
    have hTail_lim : Tendsto (fun k ↦ P (Tail k)) atTop (𝓝 (P (⋂ k, Tail k))) :=
      tendsto_measure_iInter_atTop (fun k ↦ (hTail_meas k).nullMeasurableSet) hTail_anti
        ⟨0, measure_ne_top P _⟩
    have hinter_null : P (⋂ k, Tail k) = 0 := by
      rw [ae_iff] at hpt_ae
      have hsub : (⋂ k, Tail k) ⊆ {ω | ¬ ∀ᶠ β' in 𝓝[>] (0 : ℝ), ω ∉ Bad β'} := by
        intro ω hω h_ev
        obtain ⟨δ, hδ_pos, hδ_spec⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h_ev
        obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hβ_lim δ hδ_pos
        have hmem_T := Set.mem_iInter.mp hω K₀
        simp only [Tail, Set.mem_iUnion] at hmem_T
        obtain ⟨m, hm, hm_bad⟩ := hmem_T
        have hdist := hK₀ m hm
        rw [Real.dist_eq, sub_zero, abs_of_pos (hβ_Ioo m).1] at hdist
        exact hδ_spec ⟨(hβ_Ioo m).1, hdist⟩ hm_bad
      exact measure_mono_null hsub hpt_ae
    have hTail_real_lim : Tendsto (fun k ↦ P.real (Tail k)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ (P (Tail k)).toReal) atTop (𝓝 (P (⋂ k, Tail k)).toReal) :=
        (ENNReal.continuousAt_toReal (hinter_null ▸ ENNReal.zero_ne_top)).tendsto.comp hTail_lim
      simpa [Measure.real, hinter_null] using h0
    obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp hTail_real_lim ε hε
    have hle : P.real (Bad (β k₀)) ≤ P.real (Tail k₀) :=
      measureReal_mono
        (Set.subset_iUnion_of_subset k₀ (Set.subset_iUnion_of_subset le_rfl Subset.rfl))
        (measure_ne_top P _)
    have hdist0 := hk₀ k₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist0
    linarith [hβ_ge k₀]
  exact hE_lim

end AsymptoticOptimality

end Papers.arxiv_2301_04430
