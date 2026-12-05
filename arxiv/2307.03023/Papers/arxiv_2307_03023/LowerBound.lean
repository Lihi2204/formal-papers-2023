module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Nenna, Paul Pegon, "Convergence rate
   of entropy-regularized multi-marginal optimal transport costs", arXiv:2307.03023v1,
   https://arxiv.org/abs/2307.03023, DOI: https://doi.org/10.4153/s0008414x24000257. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03023.ChartRegularity
public import Papers.arxiv_2307_03023.EntropicRegularization
public import Papers.arxiv_2307_03023.HausdorffSubmanifold

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Compactness.Compact
import TauCeti.MeasureTheory.Integral.Lebesgue.BiUnion
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Entropic Convergence Rate Lower Bound under the Positive Signature Condition

This module formalizes Proposition 4.2 (`prop_lower_bound`, `\label{prop:lower-bound}`,
`\label{lower_bound}`) of Nenna and Pegon (2024), *Convergence rate of entropy-regularized
multi-marginal optimal transport costs*: under the positive signature condition `(PS(κ))`,
bounded Hausdorff density $\mu_i \in L^\infty(\mathcal{H}^{d_i}_{X_i})$, and compact support
in $X_i$, the entropy-regularized multi-marginal optimal transport cost satisfies
$$\mathrm{MOT}_\varepsilon \ge \mathrm{MOT}_0 + \frac{\kappa}{2}\varepsilon\log(1/\varepsilon)
  - C_* \varepsilon$$
for all $\varepsilon > 0$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2307_03023

section LowerBoundHelpers

private lemma measure_pi_compl_univ_pi_eq_zero {m : ℕ} {α : Fin m → Type*}
    [∀ i, TopologicalSpace (α i)] [∀ i, T2Space (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, OpensMeasurableSpace (α i)]
    {K : ∀ i, Set (α i)} (hK : ∀ i, IsCompact (K i))
    {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hμK : ∀ i, μ i (K i)ᶜ = 0) :
    (Measure.pi μ) (Set.univ.pi K)ᶜ = 0 := by
  have hsub : (Set.univ.pi K)ᶜ ⊆ ⋃ i, Function.eval i ⁻¹' (K i)ᶜ := fun x hx ↦ by
    simpa only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies, not_forall,
      Set.mem_iUnion, Set.mem_preimage] using hx
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  rw [← Measure.map_apply (measurable_pi_apply i) (hK i).isClosed.measurableSet.compl,
    (TauCeti.Measure.isMultiCoupling_pi μ).marginal_eq i]
  exact hμK i

private lemma lintegral_exp_neg_div_gaussian_euclidean (dPlus : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ u : EuclideanSpace ℝ (Fin dPlus),
        ENNReal.ofReal (Real.exp (-(1 / (2 * ε)) * ‖u‖ ^ 2)) ∂volume =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi * ε) ^ dPlus) := by
  let b : ℝ := 1 / (2 * ε)
  have hb : 0 < b := by positivity
  let f : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp (-b * t ^ 2))
  have hf_meas : Measurable f :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul (measurable_id.pow_const 2)))
  have hfun : (fun u : EuclideanSpace ℝ (Fin dPlus) ↦
        ENNReal.ofReal (Real.exp (-b * ‖u‖ ^ 2))) =
      fun u ↦ ∏ j : Fin dPlus, f (u.ofLp j) := by
    ext u
    have hnorm_sq : ‖u‖ ^ 2 = ∑ j : Fin dPlus, (u.ofLp j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    have harg : -b * ‖u‖ ^ 2 = ∑ j : Fin dPlus, -b * (u.ofLp j) ^ 2 := by
      rw [hnorm_sq, Finset.mul_sum]
    rw [harg, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin dPlus → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin dPlus)
  have hprod_meas : Measurable (fun v : Fin dPlus → ℝ ↦ ∏ j : Fin dPlus, f (v j)) :=
    Finset.measurable_prod Finset.univ fun j _ ↦ hf_meas.comp (measurable_pi_apply j)
  have h1d : ∫⁻ t : ℝ, f t ∂volume = ENNReal.ofReal (Real.sqrt (2 * Real.pi * ε)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hb)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), integral_gaussian b]
    have hdiv : Real.pi / b = 2 * Real.pi * ε := by
      dsimp only [b]
      field_simp [hε.ne']
    rw [hdiv]
  calc
    ∫⁻ u : EuclideanSpace ℝ (Fin dPlus), ENNReal.ofReal (Real.exp (-b * ‖u‖ ^ 2)) ∂volume
      = ∫⁻ u : EuclideanSpace ℝ (Fin dPlus), ∏ j : Fin dPlus, f (u.ofLp j) ∂volume := by
          simp only [hfun]
    _ = ∫⁻ v : Fin dPlus → ℝ, ∏ j : Fin dPlus, f (v j) ∂volume :=
          hmp.lintegral_comp hprod_meas
    _ = ∏ j : Fin dPlus, ∫⁻ t : ℝ, f t ∂volume := by
          rw [MeasureTheory.volume_pi]
          exact TauCeti.lintegral_fintype_prod_eq_prod _ (fun _ ↦ hf_meas)
    _ = (ENNReal.ofReal (Real.sqrt (2 * Real.pi * ε))) ^ dPlus := by
          rw [Finset.prod_congr rfl fun _ _ ↦ h1d, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
    _ = ENNReal.ofReal (Real.sqrt (2 * Real.pi * ε) ^ dPlus) :=
          (ENNReal.ofReal_pow (Real.sqrt_nonneg _) dPlus).symm

private lemma lintegral_exp_neg_dualityGap_local_le {m N κ : ℕ} {d : Fin m → ℕ}
    {X K : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin N))}
    [∀ i, IsProbabilityMeasure (μ i)]
    (hK_comp : ∀ i, IsCompact (K i))
    (hKX : ∀ i, K i ⊆ X i)
    (hμ_dens : ∀ i, MemLinftyHausdorff (d i) (X i) (μ i))
    (hμX : ∀ i, μ i (X i)ᶜ = 0)
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ}
    (hc : IsC2OnProduct d X c)
    {φ : Fin m → EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ_cont : ∀ i, Continuous (φ i))
    (hconj : IsCConjugate c K φ)
    (hPS : PositiveSignatureCondition N m d X c κ)
    {xbar : Fin m → EuclideanSpace ℝ (Fin N)}
    (hxbar : xbar ∈ Set.univ.pi K) :
    ∃ (V : Set (Fin m → EuclideanSpace ℝ (Fin N))) (C_loc : ℝ),
      IsOpen V ∧ xbar ∈ V ∧ 0 ≤ C_loc ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∫⁻ x in Set.univ.pi K ∩ V,
          ENNReal.ofReal (Real.exp (-dualityGap c φ x / ε)) ∂Measure.pi μ ≤
            ENNReal.ofReal (C_loc * ε ^ ((κ : ℝ) / 2)) := by
  classical
  have hxbar_X : ∀ i, xbar i ∈ X i := fun i ↦ hKX i (hxbar i (mem_univ i))
  obtain ⟨W, R, ψ, ψ_inv, g, hchart, hg, hκ_le⟩ := hPS xbar hxbar_X
  obtain ⟨chart⟩ := gap_lemma hK_comp hKX hc (fun i ↦ (hφ_cont i).continuousOn) hconj
    (fun i ↦ hxbar i (mem_univ i)) hchart hg
  let dPlus := formSigPos g
  let dMinus := formSigNeg g
  let dZero := formSigZero g
  obtain ⟨δη, hδη_pos, hδη⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp chart.eta_tendsto (1 / 2 : ℝ) (by norm_num)
  obtain ⟨δU, hδU_pos, hδU⟩ :=
    Metric.nhds_basis_ball.mem_iff.mp (chart.isOpen_U.mem_nhds chart.xbar_mem_U)
  let r₂ : ℝ := min (δη / 2) δU
  have hr₂_pos : 0 < r₂ := lt_min (half_pos hδη_pos) hδU_pos
  have hr₂_U : Metric.ball xbar r₂ ⊆ chart.U :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hδU
  have heta_le : chart.η r₂ ≤ 1 / 2 := by
    have hdist : dist r₂ 0 < δη := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr₂_pos]
      linarith [min_le_left (δη / 2) δU]
    have hlt := hδη hr₂_pos hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (chart.eta_nonneg r₂)] at hlt
    exact hlt.le
  let r₁ : ℝ := r₂ / 2
  have hr₁_pos : 0 < r₁ := half_pos hr₂_pos
  have hcb_ball : Metric.closedBall xbar r₁ ⊆ Metric.ball xbar r₂ :=
    Metric.closedBall_subset_ball (half_lt_self hr₂_pos)
  let V : Set (Fin m → EuclideanSpace ℝ (Fin N)) := Metric.ball xbar r₁
  have hV_open : IsOpen V := Metric.isOpen_ball
  have hxbar_V : xbar ∈ V := Metric.mem_ball_self hr₁_pos
  let K_loc : Set (Fin m → EuclideanSpace ℝ (Fin N)) := Set.univ.pi K ∩ Metric.closedBall xbar r₁
  have hK_loc_comp : IsCompact K_loc :=
    (isCompact_univ_pi hK_comp).inter_right Metric.isClosed_closedBall
  have hK_loc_U : K_loc ⊆ chart.U := fun _ hx ↦ hr₂_U (hcb_ball hx.2)
  have hK_loc_UX : K_loc ⊆ chart.U ∩ Set.univ.pi X := fun x hx ↦
    ⟨hK_loc_U hx, fun i _ ↦ hKX i (hx.1 i (mem_univ i))⟩
  let Z := EuclideanSpace ℝ (Fin dPlus) ×
    EuclideanSpace ℝ (Fin dMinus) × EuclideanSpace ℝ (Fin dZero)
  let K_u : Set Z := chart.u '' K_loc
  have hKu_comp : IsCompact K_u :=
    hK_loc_comp.image_of_continuousOn (chart.contDiffOn_u.continuousOn.mono hK_loc_U)
  have hKu_meas : MeasurableSet K_u := hKu_comp.isClosed.measurableSet
  have hKu_box : K_u ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin dPlus)) chart.ρ ×ˢ
      Metric.ball (0 : EuclideanSpace ℝ (Fin dMinus)) chart.ρ ×ˢ
      Metric.ball (0 : EuclideanSpace ℝ (Fin dZero)) chart.ρ := by
    rintro _ ⟨x, hx, rfl⟩
    exact chart.mapsTo_u (hK_loc_UX hx)
  have hKu_2rho : K_u ⊆ Metric.ball (0 : Z) (2 * chart.ρ) := by
    intro z hz
    have hbox := hKu_box hz
    rw [Metric.mem_ball, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Prod.dist_eq,
      Prod.fst_zero, Prod.snd_zero]
    have hρ := chart.rho_pos
    have h1 : dist z.1 0 < chart.ρ := Metric.mem_ball.mp hbox.1
    have h2 : dist z.2.1 0 < chart.ρ := Metric.mem_ball.mp hbox.2.1
    have h3 : dist z.2.2 0 < chart.ρ := Metric.mem_ball.mp hbox.2.2
    exact max_lt (by linarith) (max_lt (by linarith) (by linarith))
  obtain ⟨C_push, hC_push⟩ := map_pi_restrict_signatureChart_le_smul_volume hμ_dens hμX chart
  let W_dom := EuclideanSpace ℝ (Fin dMinus) × EuclideanSpace ℝ (Fin dZero)
  let B_w : Set W_dom :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin dMinus)) chart.ρ ×ˢ
    Metric.ball (0 : EuclideanSpace ℝ (Fin dZero)) chart.ρ
  have hBw_lt : (volume : Measure W_dom) B_w < ⊤ := by
    change (volume : Measure (EuclideanSpace ℝ (Fin dMinus) ×
      EuclideanSpace ℝ (Fin dZero))) B_w < ⊤
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
  let vol_w : ℝ := ((volume : Measure W_dom) B_w).toReal
  have hvol_w_nonneg : 0 ≤ vol_w := ENNReal.toReal_nonneg
  have hvol_w_eq : (volume : Measure W_dom) B_w = ENNReal.ofReal vol_w :=
    (ENNReal.ofReal_toReal hBw_lt.ne).symm
  let C_loc : ℝ := (C_push : ℝ) * vol_w * Real.sqrt (2 * Real.pi) ^ dPlus
  have hC_loc_nonneg : 0 ≤ C_loc := by positivity
  refine ⟨V, C_loc, hV_open, hxbar_V, hC_loc_nonneg, fun ε hε hε1 ↦ ?_⟩
  let E : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ := dualityGap c φ
  have hE_cont : ContinuousOn E (Set.univ.pi X) :=
    hc.continuousOn.sub (continuous_finsetSum Finset.univ fun i _ ↦
      (hφ_cont i).comp (continuous_apply i)).continuousOn
  let g_u : Z → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Real.exp (-E (chart.u_inv z) / ε))
  have hg_cont : ContinuousOn g_u K_u := by
    have hu_inv_cont : ContinuousOn chart.u_inv K_u :=
      chart.contDiffOn_u_inv.continuousOn.mono hKu_2rho
    have hE_uinv : ContinuousOn (fun z ↦ E (chart.u_inv z)) K_u :=
      hE_cont.comp hu_inv_cont fun z hz ↦ (chart.mapsTo_u_inv (hKu_box hz)).2
    exact ENNReal.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn ((hE_uinv.neg).div_const ε))
  let F_u : Z → ℝ≥0∞ := K_u.indicator g_u
  have hFu_meas : Measurable F_u := by
    have heq : F_u = K_u.piecewise g_u 0 := funext fun z ↦ by
      by_cases hz : z ∈ K_u <;> simp [F_u, hz]
    rw [heq]
    exact ContinuousOn.measurable_piecewise hg_cont continuousOn_const hKu_meas
  have hKV_meas : MeasurableSet (Set.univ.pi K ∩ V) :=
    (MeasurableSet.univ_pi fun i ↦ (hK_comp i).isClosed.measurableSet).inter
      hV_open.measurableSet
  have hind_le :
      (Set.univ.pi K ∩ V).indicator (fun x ↦ ENNReal.ofReal (Real.exp (-E x / ε))) ≤
      chart.U.indicator (fun x ↦ F_u (chart.u x)) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi K ∩ V
    · have hx_loc : x ∈ K_loc := ⟨hx.1, Metric.ball_subset_closedBall hx.2⟩
      have hx_U : x ∈ chart.U := hK_loc_U hx_loc
      have hx_UX : x ∈ chart.U ∩ Set.univ.pi X := hK_loc_UX hx_loc
      have hux_Ku : chart.u x ∈ K_u := ⟨x, hx_loc, rfl⟩
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx_U]
      simp only [F_u, Set.indicator_of_mem hux_Ku, g_u, chart.leftInvOn hx_UX]
      exact le_rfl
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  have hpush_le :
      ∫⁻ x in Set.univ.pi K ∩ V, ENNReal.ofReal (Real.exp (-E x / ε)) ∂Measure.pi μ ≤
      (C_push : ℝ≥0∞) * ∫⁻ z : Z, F_u z ∂volume := by
    have hu_aemeas : AEMeasurable chart.u ((Measure.pi μ).restrict chart.U) :=
      chart.contDiffOn_u.continuousOn.aemeasurable chart.isOpen_U.measurableSet
    calc
      ∫⁻ x in Set.univ.pi K ∩ V, ENNReal.ofReal (Real.exp (-E x / ε)) ∂Measure.pi μ
        = ∫⁻ x, (Set.univ.pi K ∩ V).indicator
            (fun y ↦ ENNReal.ofReal (Real.exp (-E y / ε))) x ∂Measure.pi μ :=
            (lintegral_indicator hKV_meas _).symm
      _ ≤ ∫⁻ x, chart.U.indicator (fun y ↦ F_u (chart.u y)) x ∂Measure.pi μ :=
            lintegral_mono hind_le
      _ = ∫⁻ x in chart.U, F_u (chart.u x) ∂Measure.pi μ :=
            lintegral_indicator chart.isOpen_U.measurableSet _
      _ = ∫⁻ z : Z, F_u z ∂(((Measure.pi μ).restrict chart.U).map chart.u) :=
            (lintegral_map' hFu_meas.aemeasurable hu_aemeas).symm
      _ ≤ ∫⁻ z : Z, F_u z ∂((C_push : ℝ≥0∞) • (volume : Measure Z)) :=
            lintegral_mono' hC_push le_rfl
      _ = (C_push : ℝ≥0∞) * ∫⁻ z : Z, F_u z ∂volume := by
            rw [lintegral_smul_measure, smul_eq_mul]
  have htonelli :
      ∫⁻ z : Z, F_u z ∂volume =
      ∫⁻ w : W_dom, (∫⁻ uPlus : EuclideanSpace ℝ (Fin dPlus), F_u (uPlus, w) ∂volume) ∂volume := by
    change ∫⁻ z : EuclideanSpace ℝ (Fin dPlus) × W_dom, F_u z ∂volume = _
    rw [Measure.volume_eq_prod]
    exact MeasureTheory.lintegral_prod_symm F_u hFu_meas.aemeasurable
  have hinner_bound : ∀ w : W_dom,
      ∫⁻ uPlus : EuclideanSpace ℝ (Fin dPlus), F_u (uPlus, w) ∂volume ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) ^ dPlus * ε ^ ((κ : ℝ) / 2)) := by
    intro w
    let S_w : Set (EuclideanSpace ℝ (Fin dPlus)) := {uPlus | (uPlus, w) ∈ K_u}
    by_cases hSw_ne : S_w.Nonempty
    · have hSw_comp : IsCompact S_w := by
        have hSw_closed : IsClosed S_w :=
          hKu_comp.isClosed.preimage (continuous_id.prodMk continuous_const)
        have hSw_sub : S_w ⊆ Metric.closedBall 0 chart.ρ := fun uPlus hu ↦
          Metric.ball_subset_closedBall (hKu_box hu).1
        exact (isCompact_closedBall 0 chart.ρ).of_isClosed_subset hSw_closed hSw_sub
      have hE_w_cont : ContinuousOn (fun uPlus ↦ E (chart.u_inv (uPlus, w))) S_w := by
        refine hE_cont.comp ((chart.contDiffOn_u_inv.continuousOn.mono hKu_2rho).comp
          (continuous_id.prodMk continuous_const).continuousOn (fun _ hu ↦ hu)) ?_
        intro uPlus hu
        exact (chart.mapsTo_u_inv (hKu_box hu)).2
      obtain ⟨uPlus_min, huPlus_min_mem, huPlus_min⟩ :=
        hSw_comp.exists_isMinOn hSw_ne hE_w_cont
      rcases huPlus_min_mem with ⟨x₀, hx₀_loc, hx₀_u⟩
      have hx₀_UX : x₀ ∈ chart.U ∩ Set.univ.pi X := hK_loc_UX hx₀_loc
      let x_min := chart.u_inv (uPlus_min, w)
      have hx_min_eq : x_min = x₀ := by dsimp [x_min]; rw [← hx₀_u, chart.leftInvOn hx₀_UX]
      have hx_min_loc : x_min ∈ K_loc := hx_min_eq ▸ hx₀_loc
      have hx_min_u : chart.u x_min = (uPlus_min, w) := by rw [hx_min_eq, hx₀_u]
      have hx_min_r2 : x_min ∈ Set.univ.pi K ∩ Metric.ball xbar r₂ :=
        ⟨hx_min_loc.1, hcb_ball hx_min_loc.2⟩
      have hpt_le : ∀ uPlus : EuclideanSpace ℝ (Fin dPlus),
          F_u (uPlus, w) ≤
          ENNReal.ofReal (Real.exp (-(1 / (2 * ε)) * ‖uPlus - uPlus_min‖ ^ 2)) := by
        intro uPlus
        by_cases hu : uPlus ∈ S_w
        · rcases hu with ⟨x₁, hx₁_loc, hx₁_u⟩
          have hx₁_UX : x₁ ∈ chart.U ∩ Set.univ.pi X := hK_loc_UX hx₁_loc
          let x := chart.u_inv (uPlus, w)
          have hx_eq : x = x₁ := by dsimp [x]; rw [← hx₁_u, chart.leftInvOn hx₁_UX]
          have hx_loc : x ∈ K_loc := hx_eq ▸ hx₁_loc
          have hx_u : chart.u x = (uPlus, w) := by rw [hx_eq, hx₁_u]
          have hx_r2 : x ∈ Set.univ.pi K ∩ Metric.ball xbar r₂ := ⟨hx_loc.1, hcb_ball hx_loc.2⟩
          have hgap := chart.gap_ineq hr₂_pos hr₂_U x_min hx_min_r2 x hx_r2
          have hmin_le : E x_min ≤ E x := huPlus_min ⟨x₁, hx₁_loc, hx₁_u⟩
          have hu2_eq : (chart.u x).2 = (chart.u x_min).2 := by rw [hx_u, hx_min_u]
          have hu21_zero : ‖(chart.u x).2.1 - (chart.u x_min).2.1‖ = 0 := by
            rw [hu2_eq, sub_self, norm_zero]
          have hunorm_eq : ‖chart.u x - chart.u x_min‖ = ‖uPlus - uPlus_min‖ := by
            rw [hx_u, hx_min_u, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
              max_eq_left (norm_nonneg _)]
          have hu1_eq : ‖(chart.u x).1 - (chart.u x_min).1‖ = ‖uPlus - uPlus_min‖ := by
            rw [hx_u, hx_min_u]
          rw [hu21_zero, hunorm_eq, hu1_eq] at hgap
          have heta_term : chart.η r₂ * ‖uPlus - uPlus_min‖ ^ 2 ≤
              (1 / 2 : ℝ) * ‖uPlus - uPlus_min‖ ^ 2 :=
            mul_le_mul_of_nonneg_right heta_le (sq_nonneg _)
          have hE_ge : (1 / 2 : ℝ) * ‖uPlus - uPlus_min‖ ^ 2 ≤ E (chart.u_inv (uPlus, w)) := by
            change (1 / 2 : ℝ) * ‖uPlus - uPlus_min‖ ^ 2 ≤ E x
            dsimp only [E] at hmin_le hgap ⊢
            linarith
          have hexp_arg : -E (chart.u_inv (uPlus, w)) / ε ≤
              -(1 / (2 * ε)) * ‖uPlus - uPlus_min‖ ^ 2 := by
            have hneg := neg_le_neg hE_ge
            have hdiv := div_le_div_of_nonneg_right hneg hε.le
            have hrhs_eq : -((1 / 2 : ℝ) * ‖uPlus - uPlus_min‖ ^ 2) / ε =
                -(1 / (2 * ε)) * ‖uPlus - uPlus_min‖ ^ 2 := by ring
            rwa [hrhs_eq] at hdiv
          have hu_Ku : (uPlus, w) ∈ K_u := ⟨x₁, hx₁_loc, hx₁_u⟩
          simp only [F_u, Set.indicator_of_mem hu_Ku, g_u]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp_arg)
        · have hu_not : (uPlus, w) ∉ K_u := hu
          simp only [F_u, Set.indicator_of_notMem hu_not]
          exact zero_le
      have htrans :
          ∫⁻ uPlus : EuclideanSpace ℝ (Fin dPlus),
            ENNReal.ofReal (Real.exp (-(1 / (2 * ε)) * ‖uPlus - uPlus_min‖ ^ 2)) ∂volume =
          ∫⁻ uPlus : EuclideanSpace ℝ (Fin dPlus),
            ENNReal.ofReal (Real.exp (-(1 / (2 * ε)) * ‖uPlus‖ ^ 2)) ∂volume := by
        let g0 : EuclideanSpace ℝ (Fin dPlus) → ℝ≥0∞ := fun u ↦
          ENNReal.ofReal (Real.exp (-(1 / (2 * ε)) * ‖u‖ ^ 2))
        have hg0_meas : Measurable g0 :=
          ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
            (measurable_const.mul (continuous_norm.measurable.pow_const 2)))
        have hmap_shift :
            (volume : Measure (EuclideanSpace ℝ (Fin dPlus))).map ((-uPlus_min) + ·) = volume :=
          MeasureTheory.map_add_left_eq_self volume (-uPlus_min)
        have hm_shift : Measurable (fun u : EuclideanSpace ℝ (Fin dPlus) ↦ (-uPlus_min) + u) :=
          (continuous_const.add continuous_id).measurable
        calc
          ∫⁻ uPlus : EuclideanSpace ℝ (Fin dPlus), g0 (uPlus - uPlus_min) ∂volume
            = ∫⁻ uPlus : EuclideanSpace ℝ (Fin dPlus), g0 ((-uPlus_min) + uPlus) ∂volume := by
                refine lintegral_congr fun u ↦ ?_
                rw [sub_eq_neg_add]
          _ = ∫⁻ uPlus : EuclideanSpace ℝ (Fin dPlus), g0 uPlus ∂(volume.map ((-uPlus_min) + ·)) :=
                (lintegral_map hg0_meas hm_shift).symm
          _ = ∫⁻ uPlus : EuclideanSpace ℝ (Fin dPlus), g0 uPlus ∂volume := by
                rw [hmap_shift]
      have hpow_le : Real.sqrt (2 * Real.pi * ε) ^ dPlus ≤
          Real.sqrt (2 * Real.pi) ^ dPlus * ε ^ ((κ : ℝ) / 2) := by
        have hmul_sqrt : Real.sqrt (2 * Real.pi * ε) = Real.sqrt (2 * Real.pi) * Real.sqrt ε :=
          Real.sqrt_mul (by positivity) ε
        rw [hmul_sqrt, mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.sqrt_nonneg _) _)
        have hsqrt_le1 : Real.sqrt ε ≤ 1 := by
          rw [Real.sqrt_le_one]
          exact hε1
        have hpow_mono : Real.sqrt ε ^ dPlus ≤ Real.sqrt ε ^ κ :=
          pow_le_pow_of_le_one (Real.sqrt_nonneg _) hsqrt_le1 hκ_le
        have hsqrt_rpow : Real.sqrt ε ^ κ = ε ^ ((κ : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
          ring_nf
        rwa [← hsqrt_rpow]
      calc
        ∫⁻ uPlus : EuclideanSpace ℝ (Fin dPlus), F_u (uPlus, w) ∂volume
          ≤ ∫⁻ uPlus : EuclideanSpace ℝ (Fin dPlus),
              ENNReal.ofReal (Real.exp (-(1 / (2 * ε)) * ‖uPlus - uPlus_min‖ ^ 2)) ∂volume :=
              lintegral_mono hpt_le
        _ = ∫⁻ uPlus : EuclideanSpace ℝ (Fin dPlus),
              ENNReal.ofReal (Real.exp (-(1 / (2 * ε)) * ‖uPlus‖ ^ 2)) ∂volume := htrans
        _ = ENNReal.ofReal (Real.sqrt (2 * Real.pi * ε) ^ dPlus) :=
              lintegral_exp_neg_div_gaussian_euclidean dPlus hε
        _ ≤ ENNReal.ofReal (Real.sqrt (2 * Real.pi) ^ dPlus * ε ^ ((κ : ℝ) / 2)) :=
              ENNReal.ofReal_le_ofReal hpow_le
    · have hzero : ∀ uPlus, F_u (uPlus, w) = 0 := fun uPlus ↦ by
        have hu_not : (uPlus, w) ∉ K_u := fun hmem ↦ hSw_ne ⟨uPlus, hmem⟩
        simp [F_u, hu_not]
      simp [hzero]
  have houter_zero : ∀ w ∉ B_w,
      ∫⁻ uPlus : EuclideanSpace ℝ (Fin dPlus), F_u (uPlus, w) ∂volume = 0 := by
    intro w hw
    have hzero : ∀ uPlus, F_u (uPlus, w) = 0 := fun uPlus ↦ by
      have hu_not : (uPlus, w) ∉ K_u := fun hmem ↦ by
        have hbox := hKu_box hmem
        exact hw ⟨hbox.2.1, hbox.2.2⟩
      simp [F_u, hu_not]
    simp [hzero]
  have hBw_meas : MeasurableSet B_w :=
    Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet
  have houter_eq :
      ∫⁻ w : W_dom, (∫⁻ uPlus : EuclideanSpace ℝ (Fin dPlus), F_u (uPlus, w) ∂volume) ∂volume =
      ∫⁻ w in B_w, (∫⁻ uPlus : EuclideanSpace ℝ (Fin dPlus), F_u (uPlus, w) ∂volume) ∂volume := by
    rw [← lintegral_indicator hBw_meas]
    refine lintegral_congr fun w ↦ ?_
    by_cases hw : w ∈ B_w
    · rw [Set.indicator_of_mem hw]
    · rw [Set.indicator_of_notMem hw, houter_zero w hw]
  calc
    ∫⁻ x in Set.univ.pi K ∩ V, ENNReal.ofReal (Real.exp (-E x / ε)) ∂Measure.pi μ
      ≤ (C_push : ℝ≥0∞) * ∫⁻ z : Z, F_u z ∂volume := hpush_le
    _ = (C_push : ℝ≥0∞) *
          ∫⁻ w in B_w, (∫⁻ uPlus : EuclideanSpace ℝ (Fin dPlus), F_u (uPlus, w) ∂volume)
            ∂volume := by rw [htonelli, houter_eq]
    _ ≤ (C_push : ℝ≥0∞) *
          ∫⁻ _ in B_w,
            ENNReal.ofReal (Real.sqrt (2 * Real.pi) ^ dPlus * ε ^ ((κ : ℝ) / 2)) ∂volume := by
          refine mul_le_mul_right ?_ _
          exact setLIntegral_mono' hBw_meas fun w _ ↦ hinner_bound w
    _ = (C_push : ℝ≥0∞) *
          (ENNReal.ofReal (Real.sqrt (2 * Real.pi) ^ dPlus * ε ^ ((κ : ℝ) / 2)) *
            (volume : Measure W_dom) B_w) := by
          rw [setLIntegral_const]
    _ = ENNReal.ofReal (C_loc * ε ^ ((κ : ℝ) / 2)) := by
          have hCpush_eq : (C_push : ℝ≥0∞) = ENNReal.ofReal (C_push : ℝ) :=
            ENNReal.ofReal_coe_nnreal.symm
          rw [hvol_w_eq, hCpush_eq,
            ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
              (Real.rpow_nonneg hε.le _)),
            ← ENNReal.ofReal_mul C_push.coe_nonneg]
          congr 1
          dsimp only [C_loc]
          ring

private lemma exists_bound_lintegral_exp_neg_dualityGap {m N κ : ℕ}
    {d : Fin m → ℕ} {X K : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin N))}
    [∀ i, IsProbabilityMeasure (μ i)]
    (hK_comp : ∀ i, IsCompact (K i))
    (hKX : ∀ i, K i ⊆ X i)
    (hμ_dens : ∀ i, MemLinftyHausdorff (d i) (X i) (μ i))
    (hμX : ∀ i, μ i (X i)ᶜ = 0)
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ}
    (hc : IsC2OnProduct d X c)
    {φ : Fin m → EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ_cont : ∀ i, Continuous (φ i))
    (hfeasK : ∀ x ∈ Set.univ.pi K, ∑ i, φ i (x i) ≤ c x)
    (hconj : IsCConjugate c K φ)
    (hPS : PositiveSignatureCondition N m d X c κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∫⁻ x in Set.univ.pi K,
        ENNReal.ofReal (Real.exp (-dualityGap c φ x / ε)) ∂Measure.pi μ ≤
          ENNReal.ofReal (C * ε ^ ((κ : ℝ) / 2)) := by
  classical
  let E : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ := dualityGap c φ
  have hE_cont : ContinuousOn E (Set.univ.pi K) :=
    (hc.continuousOn.mono (Set.pi_mono fun i _ ↦ hKX i)).sub
      (continuous_finsetSum Finset.univ fun i _ ↦
        (hφ_cont i).comp (continuous_apply i)).continuousOn
  have hE_nonneg : ∀ x ∈ Set.univ.pi K, 0 ≤ E x := fun x hx ↦
    sub_nonneg.mpr (hfeasK x hx)
  let zeroSet : Set (Fin m → EuclideanSpace ℝ (Fin N)) := {x ∈ Set.univ.pi K | E x = 0}
  have hSigma_comp : IsCompact zeroSet :=
    (isCompact_univ_pi hK_comp).of_isClosed_subset
      (hE_cont.preimage_isClosed_of_isClosed (isCompact_univ_pi hK_comp).isClosed
        isClosed_singleton)
      (fun _ hx ↦ hx.1)
  have hloc : ∀ xbar ∈ zeroSet,
      ∃ (V : Set (Fin m → EuclideanSpace ℝ (Fin N))) (C_loc : ℝ),
        IsOpen V ∧ xbar ∈ V ∧ 0 ≤ C_loc ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          ∫⁻ x in Set.univ.pi K ∩ V, ENNReal.ofReal (Real.exp (-E x / ε)) ∂Measure.pi μ ≤
            ENNReal.ofReal (C_loc * ε ^ ((κ : ℝ) / 2)) := fun xbar hxbar ↦
    lintegral_exp_neg_dualityGap_local_le hK_comp hKX hμ_dens hμX hc hφ_cont hconj hPS hxbar.1
  let V_fun : (Fin m → EuclideanSpace ℝ (Fin N)) → Set (Fin m → EuclideanSpace ℝ (Fin N)) :=
    fun xbar ↦ if hx : xbar ∈ zeroSet then (hloc xbar hx).choose else ∅
  let C_fun : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ :=
    fun xbar ↦ if hx : xbar ∈ zeroSet then (hloc xbar hx).choose_spec.choose else 0
  have hV_open : ∀ xbar ∈ zeroSet, IsOpen (V_fun xbar) := fun xbar hx ↦ by
    simpa only [V_fun, hx, ↓reduceDIte] using (hloc xbar hx).choose_spec.choose_spec.1
  have hV_mem : ∀ xbar ∈ zeroSet, xbar ∈ V_fun xbar := fun xbar hx ↦ by
    simpa only [V_fun, hx, ↓reduceDIte] using (hloc xbar hx).choose_spec.choose_spec.2.1
  have hC_nonneg : ∀ xbar, 0 ≤ C_fun xbar := fun xbar ↦ by
    by_cases hx : xbar ∈ zeroSet
    · simpa only [C_fun, hx, ↓reduceDIte] using (hloc xbar hx).choose_spec.choose_spec.2.2.1
    · simp [C_fun, hx]
  have hVC_bound : ∀ xbar ∈ zeroSet, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∫⁻ x in Set.univ.pi K ∩ V_fun xbar, ENNReal.ofReal (Real.exp (-E x / ε)) ∂Measure.pi μ ≤
        ENNReal.ofReal (C_fun xbar * ε ^ ((κ : ℝ) / 2)) := fun xbar hx ε hε hε1 ↦ by
    simpa only [V_fun, C_fun, hx, ↓reduceDIte] using
      (hloc xbar hx).choose_spec.choose_spec.2.2.2 ε hε hε1
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hSigma_comp.elim_finite_subcover_image
    (fun xbar hx ↦ hV_open xbar hx) (fun xbar hx ↦ mem_iUnion₂.mpr ⟨xbar, hx, hV_mem xbar hx⟩)
  let s_fin : Finset (Fin m → EuclideanSpace ℝ (Fin N)) := hs_fin.toFinset
  have hs_fin_cov : zeroSet ⊆ ⋃ xbar ∈ s_fin, V_fun xbar := by
    intro x hx
    obtain ⟨xbar, hmem, hxV⟩ := mem_iUnion₂.mp (hs_cov hx)
    exact mem_iUnion₂.mpr ⟨xbar, hs_fin.mem_toFinset.mpr hmem, hxV⟩
  let U_cov : Set (Fin m → EuclideanSpace ℝ (Fin N)) := ⋃ xbar ∈ s_fin, V_fun xbar
  have hU_open : IsOpen U_cov := isOpen_biUnion fun xbar hx ↦
    hV_open xbar (hs_sub (hs_fin.mem_toFinset.mp hx))
  let C₁ : ℝ := ∑ xbar ∈ s_fin, C_fun xbar
  have hC₁_nonneg : 0 ≤ C₁ := Finset.sum_nonneg fun xbar _ ↦ hC_nonneg xbar
  have hcov_bound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∫⁻ x in Set.univ.pi K ∩ U_cov, ENNReal.ofReal (Real.exp (-E x / ε)) ∂Measure.pi μ ≤
        ENNReal.ofReal (C₁ * ε ^ ((κ : ℝ) / 2)) := by
    intro ε hε hε1
    have hinter : Set.univ.pi K ∩ U_cov = ⋃ xbar ∈ s_fin, (Set.univ.pi K ∩ V_fun xbar) := by
      ext x
      simp only [U_cov, mem_inter_iff, mem_iUnion, exists_prop]
      exact ⟨fun ⟨hxK, xbar, hxs, hxV⟩ ↦ ⟨xbar, hxs, hxK, hxV⟩,
        fun ⟨xbar, hxs, hxK, hxV⟩ ↦ ⟨hxK, xbar, hxs, hxV⟩⟩
    rw [hinter]
    calc
      ∫⁻ x in ⋃ xbar ∈ s_fin, (Set.univ.pi K ∩ V_fun xbar),
          ENNReal.ofReal (Real.exp (-E x / ε)) ∂Measure.pi μ
        ≤ ∑ xbar ∈ s_fin, ∫⁻ x in Set.univ.pi K ∩ V_fun xbar,
            ENNReal.ofReal (Real.exp (-E x / ε)) ∂Measure.pi μ :=
            TauCeti.lintegral_biUnion_finset_le s_fin _ _
      _ ≤ ∑ xbar ∈ s_fin, ENNReal.ofReal (C_fun xbar * ε ^ ((κ : ℝ) / 2)) :=
            Finset.sum_le_sum fun xbar hxs ↦
              hVC_bound xbar (hs_sub (hs_fin.mem_toFinset.mp hxs)) ε hε hε1
      _ = ENNReal.ofReal (∑ xbar ∈ s_fin, C_fun xbar * ε ^ ((κ : ℝ) / 2)) :=
            (ENNReal.ofReal_sum_of_nonneg fun xbar _ ↦
              mul_nonneg (hC_nonneg xbar) (Real.rpow_nonneg hε.le _)).symm
      _ = ENNReal.ofReal (C₁ * ε ^ ((κ : ℝ) / 2)) := by
            rw [← Finset.sum_mul]
  let K' : Set (Fin m → EuclideanSpace ℝ (Fin N)) := Set.univ.pi K \ U_cov
  have hK'_comp : IsCompact K' := (isCompact_univ_pi hK_comp).diff hU_open
  have htail : ∃ C_tail : ℝ, 0 ≤ C_tail ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∫⁻ x in K', ENNReal.ofReal (Real.exp (-E x / ε)) ∂Measure.pi μ ≤
        ENNReal.ofReal (C_tail * ε ^ ((κ : ℝ) / 2)) := by
    by_cases hK'_ne : K'.Nonempty
    · obtain ⟨x_min, hx_min_mem, hx_min⟩ :=
        hK'_comp.exists_isMinOn hK'_ne (hE_cont.mono fun _ hx ↦ hx.1)
      have hm₀_pos : 0 < E x_min := by
        have hx_nn : 0 ≤ E x_min := hE_nonneg x_min hx_min_mem.1
        have hx_ne : E x_min ≠ 0 := fun h0 ↦ hx_min_mem.2 (hs_fin_cov ⟨hx_min_mem.1, h0⟩)
        exact lt_of_le_of_ne hx_nn hx_ne.symm
      let m₀ : ℝ := E x_min
      let C_tail : ℝ := (Nat.factorial κ : ℝ) * m₀⁻¹ ^ κ
      refine ⟨C_tail, by positivity, fun ε hε hε1 ↦ ?_⟩
      have hexp_le : ∀ x ∈ K', ENNReal.ofReal (Real.exp (-E x / ε)) ≤
          ENNReal.ofReal (Real.exp (-m₀ / ε)) := fun x hx ↦ by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        exact div_le_div_of_nonneg_right (neg_le_neg (hx_min hx)) hε.le
      have hpow_fac : (m₀ / ε) ^ κ / (Nat.factorial κ : ℝ) ≤ Real.exp (m₀ / ε) :=
        Real.pow_div_factorial_le_exp (x := m₀ / ε) (by positivity) κ
      have hexp_tail : Real.exp (-m₀ / ε) ≤ C_tail * ε ^ ((κ : ℝ) / 2) := by
        have hpos_fac : (0 : ℝ) < (Nat.factorial κ : ℝ) := by positivity
        have hpos_m : 0 < (m₀ / ε) ^ κ := by positivity
        have hinv_le : Real.exp (-m₀ / ε) ≤ (Nat.factorial κ : ℝ) * m₀⁻¹ ^ κ * ε ^ κ := by
          have h1 : (Real.exp (m₀ / ε))⁻¹ ≤ ((m₀ / ε) ^ κ / (Nat.factorial κ : ℝ))⁻¹ :=
            inv_anti₀ (div_pos hpos_m hpos_fac) hpow_fac
          have hneg : (-m₀ / ε) = -(m₀ / ε) := by ring
          rw [hneg, Real.exp_neg]
          refine h1.trans_eq ?_
          rw [inv_div, div_pow, div_div_eq_mul_div, div_eq_mul_inv, inv_pow]
          ring
        have hrpow_le : ε ^ κ ≤ ε ^ ((κ : ℝ) / 2) := by
          rw [← Real.rpow_natCast ε κ]
          refine Real.rpow_le_rpow_of_exponent_ge hε hε1 ?_
          have hκ_nn : (0 : ℝ) ≤ (κ : ℝ) := Nat.cast_nonneg κ
          linarith
        exact hinv_le.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
      calc
        ∫⁻ x in K', ENNReal.ofReal (Real.exp (-E x / ε)) ∂Measure.pi μ
          ≤ ∫⁻ _ in K', ENNReal.ofReal (Real.exp (-m₀ / ε)) ∂Measure.pi μ :=
              setLIntegral_mono' hK'_comp.isClosed.measurableSet hexp_le
        _ = ENNReal.ofReal (Real.exp (-m₀ / ε)) * (Measure.pi μ) K' := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (Real.exp (-m₀ / ε)) * 1 := by
              refine mul_le_mul_right ?_ _
              exact (measure_mono (subset_univ K')).trans_eq measure_univ
        _ = ENNReal.ofReal (Real.exp (-m₀ / ε)) := mul_one _
        _ ≤ ENNReal.ofReal (C_tail * ε ^ ((κ : ℝ) / 2)) := ENNReal.ofReal_le_ofReal hexp_tail
    · rw [Set.not_nonempty_iff_eq_empty] at hK'_ne
      refine ⟨0, le_rfl, fun ε hε _ ↦ ?_⟩
      rw [hK'_ne]
      simp
  obtain ⟨C_tail, hC_tail_nonneg, htail_bound⟩ := htail
  refine ⟨C₁ + C_tail + 1, by linarith, fun ε hε hε1 ↦ ?_⟩
  have hsplit : Set.univ.pi K ⊆ (Set.univ.pi K ∩ U_cov) ∪ K' := fun x hx ↦ by
    by_cases hxU : x ∈ U_cov
    · exact Or.inl ⟨hx, hxU⟩
    · exact Or.inr ⟨hx, hxU⟩
  calc
    ∫⁻ x in Set.univ.pi K, ENNReal.ofReal (Real.exp (-E x / ε)) ∂Measure.pi μ
      ≤ ∫⁻ x in (Set.univ.pi K ∩ U_cov) ∪ K',
          ENNReal.ofReal (Real.exp (-E x / ε)) ∂Measure.pi μ :=
          lintegral_mono_set hsplit
    _ ≤ ∫⁻ x in Set.univ.pi K ∩ U_cov, ENNReal.ofReal (Real.exp (-E x / ε)) ∂Measure.pi μ +
          ∫⁻ x in K', ENNReal.ofReal (Real.exp (-E x / ε)) ∂Measure.pi μ :=
          lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (C₁ * ε ^ ((κ : ℝ) / 2)) +
          ENNReal.ofReal (C_tail * ε ^ ((κ : ℝ) / 2)) :=
          add_le_add (hcov_bound ε hε hε1) (htail_bound ε hε hε1)
    _ = ENNReal.ofReal ((C₁ + C_tail) * ε ^ ((κ : ℝ) / 2)) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hC₁_nonneg (Real.rpow_nonneg hε.le _))
            (mul_nonneg hC_tail_nonneg (Real.rpow_nonneg hε.le _)), ← add_mul]
    _ ≤ ENNReal.ofReal ((C₁ + C_tail + 1) * ε ^ ((κ : ℝ) / 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hε.le _)

end LowerBoundHelpers

/-- **Proposition 4.2 (`\label{prop:lower-bound}`, `\label{lower_bound}`)**:
Let `c ∈ C^2(∏_i X_i, ℝ)` and let `μ_i ∈ L^∞(ℋ^{d_i}_{X_i})` be probability measures
supported on compact subsets `K_i ⊆ X_i`. If the positive signature condition `(PS(κ))` holds,
then there exists `C_* ∈ [0, ∞)` such that for every `ε > 0`,
`motZero c μ + (κ / 2) * ε * Real.log (1 / ε) - C_* * ε ≤ motEps c ε μ`. -/
theorem prop_lower_bound {m N κ : ℕ} [NeZero m] {d : Fin m → ℕ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin N))}
    [∀ i, IsProbabilityMeasure (μ i)]
    {K : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    (hK_comp : ∀ i, IsCompact (K i))
    (hKX : ∀ i, K i ⊆ X i)
    (hμK : ∀ i, μ i (K i)ᶜ = 0)
    (hμ_dens : ∀ i, MemLinftyHausdorff (d i) (X i) (μ i))
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ}
    (hc : IsC2OnProduct d X c)
    (hPS : PositiveSignatureCondition N m d X c κ) :
    ∃ C_star : ℝ, 0 ≤ C_star ∧ ∀ ε : ℝ, 0 < ε →
      motZero c μ + ((κ : ℝ) / 2) * ε * Real.log (1 / ε) - C_star * ε ≤ motEps c ε μ := by
  have hμX : ∀ i, μ i (X i)ᶜ = 0 := fun i ↦
    measure_mono_null (compl_subset_compl.mpr (hKX i)) (hμK i)
  have hpiK : (Measure.pi μ) (Set.univ.pi K)ᶜ = 0 :=
    measure_pi_compl_univ_pi_eq_zero hK_comp hμK
  have hpiK_meas : MeasurableSet (Set.univ.pi K) :=
    MeasurableSet.univ_pi fun i ↦ (hK_comp i).isClosed.measurableSet
  have hc_K : ContinuousOn c (Set.univ.pi K) :=
    hc.continuousOn.mono (Set.pi_mono fun i _ ↦ hKX i)
  obtain ⟨φ, hφ_cont, hφ_feasK, hconj, hφ_val⟩ :=
    exists_cConjugate_potentials_eq_motZero_of_continuousOn hK_comp hμK hc_K
  have hB_ex : ∀ i, ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ K i, |φ i y| ≤ B := fun i ↦ by
    obtain ⟨B₀, hB₀⟩ :=
      (hK_comp i).exists_bound_of_continuousOn (hφ_cont i).continuousOn
    exact ⟨max B₀ 0, le_max_right B₀ 0, fun y hy ↦ (hB₀ y hy).trans (le_max_left B₀ 0)⟩
  choose B hB0 hB using hB_ex
  let φ' : Fin m → EuclideanSpace ℝ (Fin N) → ℝ := fun i y ↦ max (-B i) (min (B i) (φ i y))
  have hφ'_cont : ∀ i, Continuous (φ' i) := fun i ↦
    continuous_const.max (continuous_const.min (hφ_cont i))
  have hφ'_bdd : ∀ i y, |φ' i y| ≤ B i := fun i y ↦ abs_le.mpr
    ⟨le_max_left _ _, max_le (by linarith [hB0 i]) (min_le_left _ _)⟩
  have hφ'_eqK : ∀ i, ∀ y ∈ K i, φ' i y = φ i y := fun i y hy ↦ by
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hB i y hy)
    simp only [φ', min_eq_right hhi, max_eq_right hlo]
  have hφ'_val : dualValue μ φ' = motZero c μ := by
    rw [← hφ_val]
    refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
    have hae : ∀ᵐ y ∂μ i, y ∈ K i := ae_iff.mpr (hμK i)
    exact hae.mono fun y hy ↦ hφ'_eqK i y hy
  obtain ⟨C, hC_pos, hC_bound⟩ :=
    exists_bound_lintegral_exp_neg_dualityGap hK_comp hKX hμ_dens hμX hc hφ_cont
      hφ_feasK hconj hPS
  refine ⟨max 0 (Real.log C), le_max_left 0 _, fun ε hε ↦ ?_⟩
  have hdual :=
    motZero_sub_mul_log_integral_le_motEps_of_continuousOn hK_comp hμK hc_K hε hφ'_cont hφ'_val
  let f_exp : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ :=
    fun x ↦ Real.exp (-dualityGap c φ' x / ε)
  have hf_eqK : ∀ x ∈ Set.univ.pi K, f_exp x = Real.exp (-dualityGap c φ x / ε) := fun x hx ↦ by
    dsimp only [f_exp]
    rw [dualityGap_def, dualityGap_def]
    have hsum : ∑ i, φ' i (x i) = ∑ i, φ i (x i) :=
      Finset.sum_congr rfl fun i _ ↦ hφ'_eqK i (x i) (hx i (mem_univ i))
    rw [hsum]
  have hf_contK : ContinuousOn f_exp (Set.univ.pi K) :=
    Real.continuous_exp.comp_continuousOn
      (((hc_K.sub (continuous_finsetSum Finset.univ fun i _ ↦
        (hφ'_cont i).comp (continuous_apply i)).continuousOn).neg).div_const ε)
  have hf_ae_le : ∀ᵐ x ∂Measure.pi μ, ‖f_exp x‖ ≤ 1 := by
    refine (ae_iff.mpr hpiK).mono fun x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    change f_exp x ≤ 1
    rw [hf_eqK x hx, Real.exp_le_one_iff]
    refine div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ?_) hε.le
    exact sub_nonneg.mpr (hφ_feasK x hx)
  have hf_int : Integrable f_exp (Measure.pi μ) :=
    integrable_of_continuousOn_support hK_comp hμK hf_contK (TauCeti.Measure.isMultiCoupling_pi μ)
  have hf_pos : 0 < ∫ x, f_exp x ∂Measure.pi μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ (Real.exp_pos _).le) hf_int]
    have hsupp : Function.support f_exp = Set.univ := by
      ext x
      simp [f_exp, (Real.exp_pos _).ne']
    rw [hsupp, measure_univ]
    exact zero_lt_one
  rcases le_or_gt ε 1 with hε1 | hε_gt1
  · have hI_eq_lint :
        ENNReal.ofReal (∫ x, f_exp x ∂Measure.pi μ) =
        ∫⁻ x in Set.univ.pi K, ENNReal.ofReal (Real.exp (-dualityGap c φ x / ε))
          ∂Measure.pi μ := by
      have hrestrict : (Measure.pi μ).restrict (Set.univ.pi K) = Measure.pi μ :=
        Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hpiK)
      rw [ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun x ↦ (Real.exp_pos _).le)]
      conv_lhs => rw [← hrestrict]
      refine setLIntegral_congr_fun hpiK_meas fun x hx ↦ ?_
      rw [hf_eqK x hx]
    have hI_le : ∫ x, f_exp x ∂Measure.pi μ ≤ C * ε ^ ((κ : ℝ) / 2) := by
      have he := hI_eq_lint.symm ▸ hC_bound ε hε hε1
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he
    have hlog_le : Real.log (∫ x, f_exp x ∂Measure.pi μ) ≤
        Real.log C - ((κ : ℝ) / 2) * Real.log (1 / ε) := by
      have h1 := Real.log_le_log hf_pos hI_le
      rw [Real.log_mul hC_pos.ne' (Real.rpow_pos_of_pos hε _).ne', Real.log_rpow hε] at h1
      rw [one_div, Real.log_inv]
      linarith
    have hCstar_ge : Real.log C ≤ max 0 (Real.log C) := le_max_right 0 _
    have hmul_log := mul_le_mul_of_nonneg_left hlog_le hε.le
    have hmul_C := mul_le_mul_of_nonneg_left hCstar_ge hε.le
    change motZero c μ - ε * Real.log (∫ x, f_exp x ∂Measure.pi μ) ≤ motEps c ε μ at hdual
    linarith
  · have hI_le1 : ∫ x, f_exp x ∂Measure.pi μ ≤ 1 := by
      calc
        ∫ x, f_exp x ∂Measure.pi μ ≤ ∫ _, (1 : ℝ) ∂Measure.pi μ := by
          refine integral_mono_ae hf_int (integrable_const 1) ?_
          filter_upwards [hf_ae_le] with x hx
          rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hx
        _ = 1 := by simp
    have hlog_nonpos : Real.log (∫ x, f_exp x ∂Measure.pi μ) ≤ 0 :=
      Real.log_nonpos hf_pos.le hI_le1
    have hlog_inv_nonpos : Real.log (1 / ε) ≤ 0 := by
      rw [one_div, Real.log_inv, neg_nonpos]
      exact Real.log_nonneg hε_gt1.le
    have hterm1 : 0 ≤ -ε * Real.log (∫ x, f_exp x ∂Measure.pi μ) := by nlinarith
    have hterm2 : ((κ : ℝ) / 2) * ε * Real.log (1 / ε) ≤ 0 := by
      have hκ_nn : (0 : ℝ) ≤ (κ : ℝ) / 2 := by positivity
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hκ_nn hε.le) hlog_inv_nonpos
    have hterm3 : 0 ≤ max 0 (Real.log C) * ε := mul_nonneg (le_max_left 0 _) hε.le
    change motZero c μ - ε * Real.log (∫ x, f_exp x ∂Measure.pi μ) ≤ motEps c ε μ at hdual
    linarith

end Papers.arxiv_2307_03023
