module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Magal, "A return-to-home model with
   commuting people and workers", arXiv:2309.17030, https://arxiv.org/abs/2309.17030v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_17030.Basic
public import Papers.arxiv_2309_17030.ConvectionFlow
public import TauCeti.Analysis.Semigroups.Resolvent.Basic

import PaperLib.Analysis.Semigroups.Approximation
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.Semigroups.GrowthBound
import TauCeti.Analysis.Semigroups.Resolvent.Identity

/-!
# Purely Convective Semigroup and Resolvent (Section 3.2 of `arXiv:2309.17030`)

Formalizes the semigroup, generator domain/formula on `C¹ ∩ W^{1,1}`, and resolvent positivity
of Section 3.2 (`Magal-article.tex:710-769`) for an admissible velocity field `C : R2 → R2`
(`IsAdmissibleVelocity C`, Assumption 3.3):

1. Contraction semigroup `convSemigroup` (`LE3.5`), real-time operators `convOp`, and
   infinitesimal generator `convGen`.
2. Positive-cone invariance `convOp_mapsTo_posCone`, mass preservation `l1Mass_convOp` (`(3.11)`),
   and `L¹` isometry `norm_convOp_eq` (`(3.12)`).
3. Generator membership and formula `-∇ · (v C)` on `C¹(ℝ²) ∩ W^{1,1}(ℝ²)` (`IsC1W11`) and on
   `C¹_c(ℝ²)`.
4. Resolvent `convResolvent` and positive-cone invariance `convResolvent_mapsTo_posCone`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_17030

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### Section 4: Convective contraction semigroup `LE3.5` (`(3.12)`) -/

private def convOpFunLp (C : R2 → R2) (hC : IsAdmissibleVelocity C) (t : ℝ) (u : L1R2) : L1R2 :=
  (memLp_one_iff_integrable.mpr
    (integrable_convOpFun C hC t (memLp_one_iff_integrable.mp (Lp.memLp u)))).toLp
    (convOpFun C hC t u)

private lemma convOpFunLp_ae_eq (C : R2 → R2) (hC : IsAdmissibleVelocity C) (t : ℝ) (u : L1R2) :
    (convOpFunLp C hC t u : R2 → ℝ) =ᵐ[volume] convOpFun C hC t (u : R2 → ℝ) :=
  MemLp.coeFn_toLp _

private lemma convOpFun_ae_congr (C : R2 → R2) (hC : IsAdmissibleVelocity C) (t : ℝ)
    {f g : R2 → ℝ} (hf : Integrable f) (hg : Integrable g) (hfg : f =ᵐ[volume] g) :
    convOpFun C hC t f =ᵐ[volume] convOpFun C hC t g := by
  have hint : Integrable (fun x ↦ ‖convOpFun C hC t (f - g) x‖) :=
    (integrable_convOpFun C hC t (hf.sub hg)).norm
  have hzero : ∫ x : R2, ‖convOpFun C hC t (f - g) x‖ = 0 := by
    rw [integral_norm_convOpFun_eq]
    refine integral_eq_zero_of_ae (hfg.mono fun x hx ↦ ?_)
    simp [hx]
  have hae : (fun x ↦ ‖convOpFun C hC t (f - g) x‖) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _) hint).mp hzero
  refine hae.mono fun x hx ↦ ?_
  have hx0 : convOpFun C hC t (f - g) x = 0 := norm_eq_zero.mp hx
  simp only [convOpFun_def, Pi.sub_apply, mul_sub, sub_eq_zero] at hx0
  simp only [convOpFun_def]
  exact hx0

private lemma norm_convOpFunLp_eq (C : R2 → R2) (hC : IsAdmissibleVelocity C) (t : ℝ)
    (u : L1R2) : ‖convOpFunLp C hC t u‖ = ‖u‖ := by
  rw [norm_l1_eq_integral, norm_l1_eq_integral]
  calc ∫ x : R2, ‖(convOpFunLp C hC t u : R2 → ℝ) x‖
      = ∫ x : R2, ‖convOpFun C hC t (u : R2 → ℝ) x‖ :=
        integral_congr_ae ((convOpFunLp_ae_eq C hC t u).mono fun x hx ↦ by dsimp only; rw [hx])
    _ = ∫ x : R2, ‖(u : R2 → ℝ) x‖ := integral_norm_convOpFun_eq C hC t u

private def convOpCLM (C : R2 → R2) (hC : IsAdmissibleVelocity C) (t : ℝ) : L1R2 →L[ℝ] L1R2 :=
  LinearMap.mkContinuous
    { toFun := convOpFunLp C hC t
      map_add' := fun u v ↦ by
        rw [Lp.ext_iff]
        have hu := memLp_one_iff_integrable.mp (Lp.memLp u)
        have hv := memLp_one_iff_integrable.mp (Lp.memLp v)
        have hadd := convOpFun_ae_congr C hC t (memLp_one_iff_integrable.mp (Lp.memLp (u + v)))
          (hu.add hv) (Lp.coeFn_add u v)
        filter_upwards [convOpFunLp_ae_eq C hC t (u + v), hadd,
          Lp.coeFn_add (convOpFunLp C hC t u) (convOpFunLp C hC t v),
          convOpFunLp_ae_eq C hC t u, convOpFunLp_ae_eq C hC t v] with x h1 h2 h3 h4 h5
        rw [h1, h2, h3, Pi.add_apply, h4, h5]
        simp [convOpFun_def, mul_add]
      map_smul' := fun c u ↦ by
        rw [Lp.ext_iff]
        have hu := memLp_one_iff_integrable.mp (Lp.memLp u)
        have hsm := convOpFun_ae_congr C hC t (memLp_one_iff_integrable.mp (Lp.memLp (c • u)))
          (hu.smul c) (Lp.coeFn_smul c u)
        filter_upwards [convOpFunLp_ae_eq C hC t (c • u), hsm,
          Lp.coeFn_smul ((RingHom.id ℝ) c) (convOpFunLp C hC t u),
          convOpFunLp_ae_eq C hC t u] with x h1 h2 h3 h4
        rw [h1, h2, h3]
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, h4, convOpFun_def]
        ring }
    1 fun u ↦ by rw [one_mul]; exact (norm_convOpFunLp_eq C hC t u).le

private lemma convOpCLM_zero (C : R2 → R2) (hC : IsAdmissibleVelocity C) :
    convOpCLM C hC 0 = ContinuousLinearMap.id ℝ L1R2 := by
  ext1 u
  rw [Lp.ext_iff]
  filter_upwards [convOpFunLp_ae_eq C hC 0 u] with x hx
  simp [convOpCLM, hx]

private lemma convOpCLM_add (C : R2 → R2) (hC : IsAdmissibleVelocity C) (s t : ℝ) :
    convOpCLM C hC (s + t) = (convOpCLM C hC s).comp (convOpCLM C hC t) := by
  ext1 u
  rw [Lp.ext_iff]
  have hu := memLp_one_iff_integrable.mp (Lp.memLp u)
  have h1 := convOpFunLp_ae_eq C hC (s + t) u
  have h2 := convOpFunLp_ae_eq C hC s (convOpFunLp C hC t u)
  have h3 := convOpFun_ae_congr C hC s (memLp_one_iff_integrable.mp
    (Lp.memLp (convOpFunLp C hC t u))) (integrable_convOpFun C hC t hu)
    (convOpFunLp_ae_eq C hC t u)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  change (convOpFunLp C hC (s + t) u : R2 → ℝ) x =
    (convOpFunLp C hC s (convOpFunLp C hC t u) : R2 → ℝ) x
  rw [hx1, hx2, hx3, convOpFun_add]

private lemma tendsto_convOpCLM_zero_of_continuous_hasCompactSupport
    (C : R2 → R2) (hC : IsAdmissibleVelocity C) {v : R2 → ℝ} (hv : Continuous v)
    (hvc : HasCompactSupport v) :
    Tendsto (fun t : ℝ ↦
      convOpCLM C hC t ((memLp_one_iff_integrable.mpr
        (hv.integrable_of_hasCompactSupport hvc (μ := volume))).toLp v)) (𝓝 0)
      (𝓝 ((memLp_one_iff_integrable.mpr
        (hv.integrable_of_hasCompactSupport hvc (μ := volume))).toLp v)) := by
  let hv_int := hv.integrable_of_hasCompactSupport hvc (μ := volume)
  let f : L1R2 := (memLp_one_iff_integrable.mpr hv_int).toLp v
  have hf_ae : (f : R2 → ℝ) =ᵐ[volume] v := MemLp.coeFn_toLp _
  change Tendsto (fun t : ℝ ↦ convOpCLM C hC t f) (𝓝 0) (𝓝 f)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_eq : ∀ t : ℝ, ‖convOpCLM C hC t f - f‖ =
      ∫ x : R2, ‖convOpFun C hC t v x - v x‖ := fun t ↦ by
    rw [norm_l1_eq_integral]
    refine integral_congr_ae ?_
    have hcon := convOpFun_ae_congr C hC t (memLp_one_iff_integrable.mp (Lp.memLp f)) hv_int hf_ae
    filter_upwards [Lp.coeFn_sub (convOpFunLp C hC t f) f,
      convOpFunLp_ae_eq C hC t f, hcon, hf_ae] with x h1 h2 h3 h4
    change ‖((convOpFunLp C hC t f - f : L1R2) : R2 → ℝ) x‖ = ‖convOpFun C hC t v x - v x‖
    rw [h1, Pi.sub_apply, h2, h3, h4]
  simp_rw [hnorm_eq]
  obtain ⟨R, hR⟩ := hvc.isCompact.isBounded.subset_closedBall (0 : R2)
  let M_C := hC.norm_bounded.choose
  let M_div := hC.divR2_bounded.choose
  have hM_C0 : 0 ≤ M_C := hC.norm_bounded.choose_spec.1
  obtain ⟨B, hB⟩ := hvc.exists_bound_of_continuous hv
  let L : Set R2 := Metric.closedBall 0 (R + M_C)
  let bound : R2 → ℝ := L.indicator (fun _ ↦ (Real.exp M_div + 1) * max B 0)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  refine (tendsto_integral_filter_of_dominated_convergence (f := fun _ ↦ (0 : ℝ)) bound
    ?_ ?_ hbound_int ?_).trans (by simp)
  · refine Eventually.of_forall fun t ↦ ?_
    exact ((integrable_convOpFun C hC t hv_int).sub hv_int).norm.aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    rw [Metric.mem_ball, Real.dist_0_eq_abs] at ht
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_norm]
    by_cases hxL : x ∈ L
    · dsimp only [bound]
      rw [Set.indicator_of_mem hxL]
      have hw : convWeight C hC t x ≤ Real.exp M_div :=
        (convWeight_le_exp C hC t x).trans (Real.exp_le_exp.mpr
          (mul_le_of_le_one_right hC.divR2_bounded.choose_spec.1 ht.le))
      calc ‖convOpFun C hC t v x - v x‖
          ≤ ‖convOpFun C hC t v x‖ + ‖v x‖ := norm_sub_le _ _
        _ = convWeight C hC t x * ‖v (charFlow C hC x (-t))‖ + ‖v x‖ := by
            rw [convOpFun_def, norm_mul, Real.norm_of_nonneg (convWeight_nonneg C hC t x)]
        _ ≤ Real.exp M_div * max B 0 + 1 * max B 0 := add_le_add
            (mul_le_mul hw ((hB _).trans (le_max_left _ _)) (norm_nonneg _) (Real.exp_pos _).le)
            (by rw [one_mul]; exact (hB x).trans (le_max_left _ _))
        _ = (Real.exp M_div + 1) * max B 0 := by ring
    · dsimp only [bound]
      rw [Set.indicator_of_notMem hxL]
      have hxv : x ∉ tsupport v := fun hx ↦ hxL <| by
        have hR0 : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
        simpa [L, Metric.mem_closedBall, dist_zero_right] using
          hR0.trans (le_add_of_nonneg_right hM_C0)
      have hxflow : charFlow C hC x (-t) ∉ tsupport v := fun hmem ↦ hxL <| by
        have h1 : ‖charFlow C hC x (-t)‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
        have h2 : ‖x - charFlow C hC x (-t)‖ ≤ M_C := by
          rw [norm_sub_rev]
          simpa [M_C, abs_neg] using (norm_charFlow_sub_le C hC x (-t)).trans
            (mul_le_of_le_one_right hM_C0 (by simpa [abs_neg] using ht.le))
        have h3 : ‖x‖ ≤ ‖charFlow C hC x (-t)‖ + ‖x - charFlow C hC x (-t)‖ := by
          simpa using norm_add_le (charFlow C hC x (-t)) (x - charFlow C hC x (-t))
        simpa [L, Metric.mem_closedBall, dist_zero_right] using h3.trans (add_le_add h1 h2)
      simp [convOpFun_def, image_eq_zero_of_notMem_tsupport hxv,
        image_eq_zero_of_notMem_tsupport hxflow]
  · refine ae_of_all _ fun x ↦ ?_
    have hcont : Continuous fun t : ℝ ↦ ‖convOpFun C hC t v x - v x‖ := by
      simp_rw [convOpFun_def]
      have hc1 : Continuous fun t : ℝ ↦ convWeight C hC t x :=
        (continuous_convWeight C hC).comp (continuous_id.prodMk continuous_const)
      have hc2 : Continuous fun t : ℝ ↦ v (charFlow C hC x (-t)) :=
        hv.comp ((continuous_charFlow_apply C hC x).comp continuous_neg)
      exact ((hc1.mul hc2).sub continuous_const).norm
    simpa only [convOpFun_zero, sub_self, norm_zero] using hcont.tendsto 0

private lemma tendsto_convOpCLM_zero (C : R2 → R2) (hC : IsAdmissibleVelocity C) (u : L1R2) :
    Tendsto (fun t : ℝ ↦ convOpCLM C hC t u) (𝓝 0) (𝓝 u) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨v, hvc, hv_int_le, hvc_cont, hv_int⟩ :=
    (memLp_one_iff_integrable.mp (Lp.memLp u)).exists_hasCompactSupport_integral_sub_le
      (by positivity : 0 < ε / 3)
  let vf : L1R2 := (memLp_one_iff_integrable.mpr hv_int).toLp v
  have huv : dist u vf ≤ ε / 3 := by
    rw [dist_eq_norm, norm_l1_eq_integral]
    refine (integral_congr_ae ?_).trans_le hv_int_le
    filter_upwards [Lp.coeFn_sub u vf, MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hv_int)]
      with x h1 h2
    rw [h1, Pi.sub_apply, h2]
  obtain ⟨δ, hδ, hδ_lim⟩ := Metric.tendsto_nhds_nhds.mp
    (tendsto_convOpCLM_zero_of_continuous_hasCompactSupport C hC hvc_cont hvc)
    (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩
  have h1 : dist (convOpCLM C hC t u) (convOpCLM C hC t vf) ≤ ε / 3 := by
    rw [dist_eq_norm, ← map_sub]
    have hle := (convOpCLM C hC t).le_of_opNorm_le
      (LinearMap.mkContinuous_norm_le _ zero_le_one _) (u - vf)
    rw [one_mul] at hle
    exact hle.trans (by simpa [dist_eq_norm] using huv)
  have h2 : dist (convOpCLM C hC t vf) vf < ε / 3 := hδ_lim ht
  calc dist (convOpCLM C hC t u) u
      ≤ dist (convOpCLM C hC t u) (convOpCLM C hC t vf) + dist (convOpCLM C hC t vf) u :=
        dist_triangle _ _ _
    _ ≤ dist (convOpCLM C hC t u) (convOpCLM C hC t vf) +
          (dist (convOpCLM C hC t vf) vf + dist vf u) := add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith [h1, h2, huv, dist_comm vf u]
    _ = ε := by ring

/-- The convective contraction semigroup `T_{B_y}` on `L¹(ℝ²)` (`LE3.5`). -/
def convSemigroup (C : R2 → R2) (hC : IsAdmissibleVelocity C) :
    TauCeti.Semigroups.ContractionSemigroup L1R2 where
  toFun t := convOpCLM C hC t
  map_zero' := by simp [convOpCLM_zero]
  map_add' s t := by push_cast; exact convOpCLM_add C hC s t
  continuousAt_zero' u := by
    have h0 : convOpCLM C hC 0 u = u := by simp [convOpCLM_zero]
    change ContinuousAt (fun t : ℝ≥0 ↦ convOpCLM C hC t u) 0
    rw [ContinuousAt, NNReal.coe_zero, h0]
    exact (tendsto_convOpCLM_zero C hC u).comp continuous_subtype_val.continuousAt
  contracting t := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Real-time convective semigroup operator `T_{B_y}(t)` (`(3.10)`). -/
def convOp (C : R2 → R2) (hC : IsAdmissibleVelocity C) (t : ℝ) : L1R2 →L[ℝ] L1R2 :=
  (convSemigroup C hC).realOperator t

/-- Infinitesimal generator `B_y` of the convective semigroup `convSemigroup` (`LE3.5`). -/
def convGen (C : R2 → R2) (hC : IsAdmissibleVelocity C) : L1R2 →ₗ.[ℝ] L1R2 :=
  (convSemigroup C hC).toStronglyContinuousSemigroup.generator

theorem convOp_def (C : R2 → R2) (hC : IsAdmissibleVelocity C) (t : ℝ) :
    convOp C hC t = (convSemigroup C hC).realOperator t :=
  (rfl)

theorem convGen_def (C : R2 → R2) (hC : IsAdmissibleVelocity C) :
    convGen C hC = (convSemigroup C hC).toStronglyContinuousSemigroup.generator :=
  (rfl)

theorem convGen_domain_eq (C : R2 → R2) (hC : IsAdmissibleVelocity C) :
    (convGen C hC).domain = (convSemigroup C hC).toStronglyContinuousSemigroup.domain := by
  rw [convGen_def, TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]

theorem convGen_tendsto (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    {u : L1R2} (hu : u ∈ (convGen C hC).domain) :
    Tendsto (fun t : ℝ ↦ (1 / t) • (convOp C hC t u - u)) (𝓝[>] 0)
      (𝓝 (convGen C hC ⟨u, hu⟩)) := by
  simp_rw [convOp_def]
  exact (convSemigroup C hC).toStronglyContinuousSemigroup.generator_tendsto
    ⟨u, (convGen_domain_eq C hC) ▸ hu⟩

theorem convOp_ae_eq (C : R2 → R2) (hC : IsAdmissibleVelocity C) {t : ℝ} (ht : 0 ≤ t)
    (u : L1R2) : (convOp C hC t u : R2 → ℝ) =ᵐ[volume] convOpFun C hC t (u : R2 → ℝ) := by
  change ((convSemigroup C hC).realOperator t u : R2 → ℝ) =ᵐ[volume] _
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
  change (convOpFunLp C hC (t.toNNReal : ℝ) u : R2 → ℝ) =ᵐ[volume] _
  rw [Real.coe_toNNReal t ht]
  exact convOpFunLp_ae_eq C hC t u

theorem convOp_mapsTo_posCone (C : R2 → R2) (hC : IsAdmissibleVelocity C) {t : ℝ} (ht : 0 ≤ t)
    {u : L1R2} (hu : u ∈ l1PosCone) : convOp C hC t u ∈ l1PosCone := by
  rw [mem_l1PosCone_iff, ← Lp.coeFn_nonneg] at hu ⊢
  have hu_int := memLp_one_iff_integrable.mp (Lp.memLp u)
  let u₀ : R2 → ℝ := fun x ↦ max (u x) 0
  have hu₀_ae : (u : R2 → ℝ) =ᵐ[volume] u₀ := hu.mono fun x hx ↦ (max_eq_left hx).symm
  have hcon := convOpFun_ae_congr C hC t hu_int hu_int.pos_part hu₀_ae
  filter_upwards [convOp_ae_eq C hC ht u, hcon] with x hx1 hx2
  rw [Pi.zero_apply, hx1, hx2, convOpFun_def]
  exact mul_nonneg (convWeight_nonneg C hC t x) (le_max_right _ _)

/-- Mass conservation for the convective semigroup (`(3.11)`). -/
theorem l1Mass_convOp (C : R2 → R2) (hC : IsAdmissibleVelocity C) {t : ℝ} (ht : 0 ≤ t)
    (u : L1R2) : l1Mass (convOp C hC t u) = l1Mass u := by
  rw [l1Mass_apply, l1Mass_apply, integral_congr_ae (convOp_ae_eq C hC ht u)]
  exact integral_convOpFun_eq C hC t u

/-- `L¹` isometry of the convective semigroup (`(3.12)`). -/
theorem norm_convOp_eq (C : R2 → R2) (hC : IsAdmissibleVelocity C) {t : ℝ} (ht : 0 ≤ t)
    (u : L1R2) : ‖convOp C hC t u‖ = ‖u‖ := by
  change ‖(convSemigroup C hC).realOperator t u‖ = ‖u‖
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
  change ‖convOpFunLp C hC (t.toNNReal : ℝ) u‖ = ‖u‖
  rw [Real.coe_toNNReal t ht]
  exact norm_convOpFunLp_eq C hC t u

theorem gradient_apply_eq_fderiv {v : R2 → ℝ} (x w : R2) :
    ⟪gradient v x, w⟫_ℝ = fderiv ℝ v x w := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

private lemma hasDerivAt_convOpFun_of_isC1W11 (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    {v : R2 → ℝ} (hv : IsC1W11 v) (x : R2) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ convOpFun C hC r v x)
      (convOpFun C hC s (fun z ↦ -divR2 (fun y ↦ v y • C y) z) x) s := by
  have ⟨hv_cd, _, _⟩ := (isC1W11_def v).mp hv
  let divPhi : ℝ → ℝ := fun r ↦ divR2 C (charFlow C hC x (-r))
  have hdiv_cont : Continuous divPhi :=
    hC.divR2_continuous.comp ((continuous_charFlow_apply C hC x).comp continuous_neg)
  have hw : HasDerivAt (fun r : ℝ ↦ convWeight C hC r x)
      (convWeight C hC s x * (-divPhi s)) s := by
    have hi : HasDerivAt (fun r ↦ -∫ u in (0 : ℝ)..r, divPhi u) (-divPhi s) s :=
      (intervalIntegral.integral_hasDerivAt_right (hdiv_cont.intervalIntegrable _ _)
        (hdiv_cont.stronglyMeasurableAtFilter _ _) hdiv_cont.continuousAt).neg
    simpa [convWeight_def, divPhi, Function.comp_def, mul_comm] using
      (Real.hasDerivAt_exp _).comp s hi
  have hv_flow : HasDerivAt (fun r : ℝ ↦ v (charFlow C hC x (-r)))
      (-⟪gradient v (charFlow C hC x (-s)), C (charFlow C hC x (-s))⟫_ℝ) s := by
    have hf : HasFDerivAt v (fderiv ℝ v (charFlow C hC x (-s))) (charFlow C hC x (-s)) :=
      (hv_cd.differentiable one_ne_zero _).hasFDerivAt
    have hcomp := hf.comp_hasDerivAt s (hasDerivAt_charFlow_neg C hC x s)
    exact hcomp.congr_deriv (by rw [map_neg, gradient_apply_eq_fderiv])
  have hfun : (fun r : ℝ ↦ convOpFun C hC r v x) =
      fun r ↦ convWeight C hC r x * v (charFlow C hC x (-r)) :=
    funext fun r ↦ convOpFun_def C hC r v x
  rw [hfun]
  refine (hw.mul hv_flow).congr_deriv ?_
  rw [convOpFun_def, divR2_smul (hv_cd.differentiable one_ne_zero _) (hC.differentiable _)]
  dsimp only [divPhi]
  ring

theorem continuous_divR2_smul_of_isC1W11 (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    {v : R2 → ℝ} (hv : IsC1W11 v) :
    Continuous fun x : R2 ↦ -divR2 (fun y ↦ v y • C y) x := by
  have ⟨hv_cd, _, _⟩ := (isC1W11_def v).mp hv
  have heq : (fun x : R2 ↦ -divR2 (fun y ↦ v y • C y) x) =
      fun x ↦ -(v x * divR2 C x + ⟪gradient v x, C x⟫_ℝ) := funext fun x ↦ by
    rw [divR2_smul (hv_cd.differentiable one_ne_zero x) (hC.differentiable x)]
  rw [heq]
  have hgrad : Continuous (gradient v) :=
    (InnerProductSpace.toDual ℝ R2).symm.continuous.comp (hv_cd.continuous_fderiv one_ne_zero)
  exact ((hv_cd.continuous.mul hC.divR2_continuous).add (hgrad.inner hC.continuous)).neg

/-- Right-derivative convergence of `(convOp C hC t f - f) / t` for `v ∈ C¹ ∩ W^{1,1}`
(`Magal-article.tex:752`). -/
theorem tendsto_convOp_sub_of_isC1W11 (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    {v : R2 → ℝ} (hv : IsC1W11 v) {f g : L1R2}
    (hf : (f : R2 → ℝ) =ᵐ[volume] v)
    (hg : (g : R2 → ℝ) =ᵐ[volume] fun x ↦ -divR2 (fun z ↦ v z • C z) x) :
    Tendsto (fun t : ℝ ↦ (1 / t) • (convOp C hC t f - f)) (𝓝[>] 0) (𝓝 g) := by
  have ⟨_, hv_int, _⟩ := (isC1W11_def v).mp hv
  let divVC : R2 → ℝ := fun x ↦ -divR2 (fun z ↦ v z • C z) x
  have hdiv_cont : Continuous divVC := continuous_divR2_smul_of_isC1W11 C hC hv
  have hdiv_int : Integrable divVC volume := (hv.integrable_divR2_smul hC).neg
  have hjoint : Continuous (fun p : R2 × ℝ ↦ convOpFun C hC p.2 divVC p.1 - divVC p.1) := by
    simp_rw [convOpFun_def]
    have hw : Continuous (fun p : R2 × ℝ ↦ convWeight C hC p.2 p.1) :=
      (continuous_convWeight C hC).comp continuous_swap
    have hfl : Continuous (fun p : R2 × ℝ ↦ divVC (charFlow C hC p.1 (-p.2))) :=
      hdiv_cont.comp ((continuous_charFlow C hC).comp (continuous_fst.prodMk continuous_snd.neg))
    exact (hw.mul hfl).sub (hdiv_cont.comp continuous_fst)
  have hconv_cont : ∀ x : R2, Continuous (fun s : ℝ ↦ convOpFun C hC s divVC x) := fun x ↦ by
    simp_rw [convOpFun_def]
    exact ((continuous_convWeight C hC).comp (continuous_id.prodMk continuous_const)).mul
      (hdiv_cont.comp ((continuous_charFlow_apply C hC x).comp continuous_neg))
  have hftc : ∀ (t : ℝ) (x : R2),
      convOpFun C hC t v x - v x = ∫ s in (0 : ℝ)..t, convOpFun C hC s divVC x := fun t x ↦ by
    have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_convOpFun_of_isC1W11 C hC hv x s)
      ((hconv_cont x).intervalIntegrable 0 t)
    simpa only [convOpFun_zero] using hres.symm
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcont_g : ContinuousAt (fun s : ℝ ↦ convOp C hC s g) 0 :=
    ((convSemigroup C hC).toStronglyContinuousSemigroup.continuous_realOperator_apply
      g).continuousAt
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont_g (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun {t} htmem htdist ↦ ?_⟩
  have ht : 0 < t := htmem
  have htd : t < δ := by simpa [Real.dist_0_eq_abs, abs_of_pos ht] using htdist
  have hdiff_ae : (((1 / t) • (convOp C hC t f - f) - g : L1R2) : R2 → ℝ) =ᵐ[volume]
      fun x ↦ (1 / t) * ∫ s in Ioc 0 t, (convOpFun C hC s divVC x - divVC x) := by
    have hcon := convOpFun_ae_congr C hC t (memLp_one_iff_integrable.mp (Lp.memLp f)) hv_int hf
    filter_upwards [Lp.coeFn_sub ((1 / t) • (convOp C hC t f - f)) g,
      Lp.coeFn_smul (1 / t) (convOp C hC t f - f), Lp.coeFn_sub (convOp C hC t f) f,
      convOp_ae_eq C hC ht.le f, hcon, hf, hg] with x h1 h2 h3 h4 h5 h6 h7
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply, h4, h5, h6, h7,
      hftc t x, ← intervalIntegral.integral_of_le ht.le]
    have hci : IntervalIntegrable (fun s ↦ convOpFun C hC s divVC x) volume 0 t :=
      (hconv_cont x).intervalIntegrable 0 t
    rw [intervalIntegral.integral_sub hci intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_sub]
    dsimp only [divVC]
    congr 1
    field_simp
  have hm_prod : AEMeasurable
      (fun q : R2 × ℝ ↦ ‖convOpFun C hC q.2 divVC q.1 - divVC q.1‖ₑ)
      (volume.prod (volume.restrict (Ioc 0 t))) :=
    hjoint.measurable.eNorm.aemeasurable
  have hin_le : ∀ s ∈ Ioc 0 t,
      ∫⁻ x : R2, ‖convOpFun C hC s divVC x - divVC x‖ₑ ≤ ENNReal.ofReal (ε / 2) := fun s hs ↦ by
    have hs0 : 0 ≤ s := hs.1.le
    have hcon := convOpFun_ae_congr C hC s (memLp_one_iff_integrable.mp (Lp.memLp g))
      hdiv_int hg
    have hae : (fun x ↦ ‖convOpFun C hC s divVC x - divVC x‖ₑ) =ᵐ[volume]
        fun x ↦ ‖((convOp C hC s g - g : L1R2) : R2 → ℝ) x‖ₑ := by
      filter_upwards [Lp.coeFn_sub (convOp C hC s g) g, convOp_ae_eq C hC hs0 g, hcon, hg] with
        x hx1 hx2 hx3 hx4
      rw [hx1, Pi.sub_apply, hx2, hx3, hx4]
    rw [lintegral_congr_ae hae, ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      ← Lp.eNorm_def, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hs_dist : dist s 0 < δ := by
      rw [Real.dist_0_eq_abs, abs_of_nonneg hs0]
      exact hs.2.trans_lt htd
    have hball := hδ_ball hs_dist
    have h0 : convOp C hC 0 g = g := by
      change (convSemigroup C hC).realOperator 0 g = g
      rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_zero,
        ContinuousLinearMap.id_apply]
    rw [h0, dist_eq_norm] at hball
    exact hball.le
  have hnorm_enorm : ‖(1 / t) • (convOp C hC t f - f) - g‖ₑ ≤ ENNReal.ofReal (ε / 2) := by
    rw [Lp.eNorm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      lintegral_congr_ae (hdiff_ae.mono fun x hx ↦ congrArg eNorm hx)]
    calc ∫⁻ x : R2, ‖(1 / t) * ∫ s in Ioc 0 t, (convOpFun C hC s divVC x - divVC x)‖ₑ
        = ∫⁻ x : R2, ENNReal.ofReal (1 / t) *
            ‖∫ s in Ioc 0 t, (convOpFun C hC s divVC x - divVC x)‖ₑ := by
          refine lintegral_congr fun x ↦ ?_
          rw [eNorm_mul, Real.eNorm_eq_ofReal (by positivity)]
      _ = ENNReal.ofReal (1 / t) *
            ∫⁻ x : R2, ‖∫ s in Ioc 0 t, (convOpFun C hC s divVC x - divVC x)‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (1 / t) *
            ∫⁻ x : R2, ∫⁻ s in Ioc 0 t, ‖convOpFun C hC s divVC x - divVC x‖ₑ := by
          gcongr with x
          exact eNorm_integral_le_lintegral_eNorm _
      _ = ENNReal.ofReal (1 / t) *
            ∫⁻ s in Ioc 0 t, ∫⁻ x : R2, ‖convOpFun C hC s divVC x - divVC x‖ₑ := by
          rw [lintegral_lintegral_swap hm_prod]
      _ ≤ ENNReal.ofReal (1 / t) * ∫⁻ _ in Ioc 0 t, ENNReal.ofReal (ε / 2) :=
          mul_le_mul_of_nonneg_left
            (setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun s hs ↦ hin_le s hs))
            (by positivity)
      _ = ENNReal.ofReal (1 / t) * (ENNReal.ofReal (ε / 2) * ENNReal.ofReal t) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
      _ = ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
  rw [dist_eq_norm, ← ENNReal.ofReal_lt_ofReal_iff hε, ofReal_norm]
  exact hnorm_enorm.trans_lt (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (half_lt_self hε))

/-- Every function in `C¹(ℝ²) ∩ W^{1,1}(ℝ²)` belongs to the generator domain `D(B_y)`. -/
theorem mem_domain_convGen_of_isC1W11 (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    {v : R2 → ℝ} (hv : IsC1W11 v) {f : L1R2} (hf : (f : R2 → ℝ) =ᵐ[volume] v) :
    f ∈ (convGen C hC).domain := by
  let divVC : R2 → ℝ := fun x ↦ -divR2 (fun z ↦ v z • C z) x
  let g : L1R2 := (memLp_one_iff_integrable.mpr (hv.integrable_divR2_smul hC).neg).toLp divVC
  rw [convGen_def, TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain,
    TauCeti.Semigroups.StronglyContinuousSemigroup.mem_domain_iff_tendsto]
  exact ⟨g, tendsto_convOp_sub_of_isC1W11 C hC hv hf (MemLp.coeFn_toLp _)⟩

/-- Generator evaluation `B_y v = -∇ · (v C)` on `C¹(ℝ²) ∩ W^{1,1}(ℝ²)`
(`Magal-article.tex:767`). -/
theorem convGen_apply_of_isC1W11 (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    {v : R2 → ℝ} (hv : IsC1W11 v) {f g : L1R2}
    (hf : (f : R2 → ℝ) =ᵐ[volume] v)
    (hg : (g : R2 → ℝ) =ᵐ[volume] fun x ↦ -divR2 (fun z ↦ v z • C z) x)
    (hmem : f ∈ (convGen C hC).domain) :
    convGen C hC ⟨f, hmem⟩ = g :=
  (convSemigroup C hC).toStronglyContinuousSemigroup.generator_eq_of_tendsto
    ((convGen_domain_eq C hC) ▸ hmem) (tendsto_convOp_sub_of_isC1W11 C hC hv hf hg)

/-- `C¹_c(ℝ²) ⊂ D(B_y)` (`Magal-article.tex:760`). -/
theorem mem_domain_convGen_of_contDiff_hasCompactSupport (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) {v : R2 → ℝ} (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) {f : L1R2} (hf : (f : R2 → ℝ) =ᵐ[volume] v) :
    f ∈ (convGen C hC).domain :=
  mem_domain_convGen_of_isC1W11 C hC (IsC1W11.of_contDiff_hasCompactSupport hv hvc) hf

/-- `B_y v = -∇ · (v C)` for `v ∈ C¹_c(ℝ²)`. -/
theorem convGen_apply_of_contDiff_hasCompactSupport (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) {v : R2 → ℝ} (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) {f g : L1R2}
    (hf : (f : R2 → ℝ) =ᵐ[volume] v)
    (hg : (g : R2 → ℝ) =ᵐ[volume] fun x ↦ -divR2 (fun z ↦ v z • C z) x)
    (hmem : f ∈ (convGen C hC).domain) :
    convGen C hC ⟨f, hmem⟩ = g :=
  convGen_apply_of_isC1W11 C hC (IsC1W11.of_contDiff_hasCompactSupport hv hvc) hf hg hmem

/-! ### Section 6: Resolvent positivity -/

/-- Laplace-transform resolvent `(λ I - B_y)⁻¹` of `convSemigroup` for `0 < λ`. -/
def convResolvent (C : R2 → R2) (hC : IsAdmissibleVelocity C) (lambda : ℝ)
    (hlam : 0 < lambda) : L1R2 →L[ℝ] L1R2 :=
  (convSemigroup C hC).resolvent lambda hlam

theorem convResolvent_def (C : R2 → R2) (hC : IsAdmissibleVelocity C) (lambda : ℝ)
    (hlam : 0 < lambda) :
    convResolvent C hC lambda hlam = (convSemigroup C hC).resolvent lambda hlam :=
  (rfl)

/-- Positivity preservation of the convective resolvent on `L¹₊(ℝ²)`. -/
theorem convResolvent_mapsTo_posCone (C : R2 → R2) (hC : IsAdmissibleVelocity C) {lambda : ℝ}
    (hlam : 0 < lambda) :
    MapsTo (convResolvent C hC lambda hlam) (l1PosCone : Set L1R2) (l1PosCone : Set L1R2) := by
  have hiff :=
    (convSemigroup C hC).toStronglyContinuousSemigroup.mapsTo_convexCone_iff_mapsTo_resolvent
      (convSemigroup C hC).hasGrowthBound isClosed_l1PosCone
  have hS : ∀ t : ℝ≥0, MapsTo ((convSemigroup C hC).toStronglyContinuousSemigroup t)
      (l1PosCone : Set L1R2) (l1PosCone : Set L1R2) := fun t u hu ↦ by
    have heq : (convSemigroup C hC).toStronglyContinuousSemigroup t u = convOp C hC t u := by
      rw [convOp_def, TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_coe]
    rw [heq]
    exact convOp_mapsTo_posCone C hC t.coe_nonneg hu
  have hres := hiff.mp hS lambda (by simpa using hlam)
  rw [convResolvent_def, ← TauCeti.Semigroups.ContractionSemigroup.generator_resolvent_eq
    (convSemigroup C hC) hlam]
  exact hres

end Papers.arxiv_2309_17030

end
