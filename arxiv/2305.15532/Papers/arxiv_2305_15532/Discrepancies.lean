module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto de A. Capistrano-Filho, Boumediène
   Chentouf, Victor H. Gonzalez Martinez, Juan Ricardo Muñoz, "On the boundary stabilization of
   the KdV-KdV system with time-dependent delay", arXiv:2305.15532 (arXiv:2305.15532v1),
   https://arxiv.org/abs/2305.15532, DOI: https://doi.org/10.1016/j.nonrwa2024.104122. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2305.15532/README.md.
-/

public import Papers.arxiv_2305_15532.CauchyWellPosedness
public import Papers.arxiv_2305_15532.IntervalEstimates

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Statement Discrepancies in Energy Dissipation and Linear A Priori Estimates

This module constructs genuine classical PDE counterexamples under standard Lean axioms along unique
global classical trajectories (`IsKdvGlobalClassicalSolution`) of the linearized KdV--KdV
boundary-delay system from Capistrano-Filho, Chentouf, Gonzalez Martinez, and Muñoz
(`arXiv:2305.15532v1`), satisfying all standing hypotheses $0 < L < \sqrt{3}\,\pi$,
`IsAdmissibleDelay M d τ`, `IsFeedbackGain α β d`, $\beta \neq 0$, and $u_0 \in D(A(0))$. Each
counterexample documents a minor statement discrepancy in Section 2.1 whose repaired inequality form
is established in the companion linear-estimates module.

## Main declarations

* `not_hasDerivWithinAt_totalEnergy_phiMatrix_of_const_delay`: under constant admissible delay
  ($\dot\tau(0) = 0 < d$), the right-hand derivative of $E(t)$ at $t = 0$ is strictly smaller than
  the quadratic form of $\Phi_{\alpha,\beta}$ evaluated at the upper bound $d$.
* `exists_classical_delay_norm_sq_gt_linear_observability`: for a fixed admissible system, no
  constant $C_1$ can bound $\|z_0\|_{L^2(0, 1)}^2$ by $C_1 (\|z(T)\|_{L^2(0, 1)} +
  \|z(\cdot, 1)\|_{L^2(0, T)}^2)$ when $\|z(T)\|_{L^2(0, 1)}$ is unsquared.
* `exists_classical_trace_integral_gt_unweighted_norm_sq`: when $\tau(0)$ is large, the boundary
  trace energy $\int_0^T (\eta_x(t, L)^2 + z(t, 1)^2)\,dt$ can exceed the unweighted initial squared
  norm $\|(\eta_0, \omega_0)\|_{X_0}^2 + \|z_0\|_{L^2(0, 1)}^2$.
* `exists_classical_unweighted_norm_sq_gt_initial`: when $\tau(0)$ is small, the unweighted quantity
  $\|(\eta(t), \omega(t))\|_{X_0}^2 + |\beta| \|z(t)\|_{L^2(0, 1)}^2$ can strictly increase at
  positive times.

## Source correspondence

* `KdV-KdV-Boundary-time-dep-delay.tex` (`arXiv:2305.15532v1`):
  * Proposition 2.3 (`\label{pr:Diss}`, eq. (2.10) `\label{eq:EnDiss3}`, line 504):
    `not_hasDerivWithinAt_totalEnergy_phiMatrix_of_const_delay`.
  * Proposition 2.4 (`\label{pr:Kato}`, eq. (2.15) `\label{eq:Kato4}`, lines 584--588):
    `exists_classical_delay_norm_sq_gt_linear_observability`.
  * Proposition 2.4 (`\label{pr:Kato}`, eq. (2.12) `\label{eq:Katotr0}`, lines 542--547):
    `exists_classical_trace_integral_gt_unweighted_norm_sq`.
  * Proposition 2.4 (`\label{pr:Kato}`, eq. (2.11) `\label{eq:Kato1}`, lines 524--540):
    `exists_classical_unweighted_norm_sq_gt_initial`.
  * See `README.md` (`## Formalization Notes`) for details of the statement discrepancies.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2305_15532

/-! ### Section 1: Standing Parameter Witnesses and Smooth Sobolev Lift Helpers -/

private lemma one_lt_sqrt_three_mul_pi : (1 : ℝ) < Real.sqrt 3 * Real.pi := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  nlinarith [Real.two_le_pi]

private lemma isFeedbackGain_three_one_half : IsFeedbackGain 3 1 (1 / 2) := by
  rw [isFeedbackGain_def]; norm_num

private lemma linearPMap_congr_apply {X : Type*} [AddCommGroup X] [Module ℝ X]
    {A₁ A₂ : X →ₗ.[ℝ] X} (hA : A₁ = A₂) {x₁ : A₁.domain} {x₂ : A₂.domain}
    (hx : (x₁ : X) = (x₂ : X)) : A₁ x₁ = A₂ x₂ := by cases hA; exact congrArg A₁ (Subtype.ext hx)

private lemma delayL2_norm_le_of_ae_bound {u : DelayL2} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ ρ ∂volume.restrict (Ioo (0 : ℝ) 1), |u ρ| ≤ C) : ‖u‖ ≤ C := by
  refine le_of_sq_le_sq ?_ hC
  rw [← Lp.integral_norm_sq_eq_norm_sq u]
  have hint_u : Integrable (fun ρ ↦ ‖u ρ‖ ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hint_c : Integrable (fun _ : ℝ ↦ C ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hae : ∀ᵐ ρ ∂volume.restrict (Ioo (0 : ℝ) 1), ‖u ρ‖ ^ 2 ≤ C ^ 2 := by
    filter_upwards [h] with ρ hρ
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hρ 2
  calc ∫ ρ in Ioo (0 : ℝ) 1, ‖u ρ‖ ^ 2
      ≤ ∫ _ in Ioo (0 : ℝ) 1, C ^ 2 := integral_mono_ae hint_u hint_c hae
    _ = C ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
        ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]

private lemma exists_spatialH3_of_contDiff {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 3 g) :
    ∃ w : SpatialH3 L, (h3ValueL w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] g ∧
      h3Trace0 hL w = g 0 ∧ h3TraceL hL w = g L ∧
      h3DerivTrace0 hL w = deriv g 0 ∧ h3DerivTraceL hL w = deriv g L := by
  obtain ⟨w, hrep0, hrep1, _, _⟩ := exists_spatialH3_of_contDiffOn hL hg.contDiffOn
  have hun : UniqueDiffOn ℝ (Icc (0 : ℝ) L) := uniqueDiffOn_Icc hL
  have hder_eq : ∀ x ∈ Icc (0 : ℝ) L, derivWithin g (Icc (0 : ℝ) L) x = deriv g x :=
    fun x hx ↦ ((hg.differentiable (by norm_num) x).hasDerivAt.hasDerivWithinAt).derivWithin
      (hun x hx)
  have hval : (h3ValueL w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] g := by
    have hae := TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL (h3ToH1L w)
    rw [value_h3ToH1L] at hae
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hx, ← h3Rep0L_apply, hrep0 (projIcc 0 L hL.le x),
      projIcc_of_mem hL.le (Ioo_subset_Icc_self hmem)]
  exact ⟨w, hval, by rw [h3Trace0_apply, hrep0], by rw [h3TraceL_apply, hrep0],
    by rw [h3DerivTrace0_apply, hrep1, hder_eq 0 (left_mem_Icc.mpr hL.le)],
    by rw [h3DerivTraceL_apply, hrep1, hder_eq L (right_mem_Icc.mpr hL.le)]⟩

private lemma exists_delayH1_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ z : DelayH1, (∀ ρ : Icc (0 : ℝ) 1, delayRepL z ρ = f ρ) ∧
      (delayValueL z : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f ∧
      (delayDerivL z : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] deriv f ∧
      delayTrace0 z = f 0 ∧ delayTrace1 z = f 1 := by
  have hf_on : ContinuousOn f (Icc (0 : ℝ) 1) := hf.continuous.continuousOn
  have hm0 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hf_on.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hdf_on : ContinuousOn (deriv f) (Icc (0 : ℝ) 1) := (hf.continuous_deriv le_rfl).continuousOn
  have hgrad : (gradient f : ℝ → ℝ) = deriv f := funext fun _ ↦ gradient_eq_deriv'
  have hm1 : MemLp (gradient f) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [hgrad]
    exact hdf_on.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  obtain ⟨z, hz_val, hz_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
      (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2) hf.contDiffOn hm0 hm1
  have hz_grad' : (delayDerivL z : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] deriv f := by
    rw [delayDerivL_apply]
    filter_upwards [hz_grad] with ρ hρ; rw [hρ, gradient_eq_deriv']
  let c : C(Icc (0 : ℝ) 1, ℝ) := ⟨(Icc (0 : ℝ) 1).domRestrict f, hf_on.domRestrict⟩
  have hrep : delayRepL z = c := by
    rw [delayRepL_apply]
    refine (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one z c).2 ?_
    filter_upwards [hz_val, ae_restrict_mem measurableSet_Ioo] with ρ hρ hmem
    rw [hρ]; change f ρ = f (projIcc (0 : ℝ) 1 zero_le_one ρ).1
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
  have hrep_pt : ∀ ρ : Icc (0 : ℝ) 1, delayRepL z ρ = f ρ :=
    fun ρ ↦ congrArg (fun g : C(Icc (0 : ℝ) 1, ℝ) ↦ g ρ) hrep
  exact ⟨z, hrep_pt, by rwa [delayValueL_apply], hz_grad',
    by rw [delayTrace0_apply, hrep_pt], by rw [delayTrace1_apply, hrep_pt]⟩

private def phaseFstL (L : ℝ) : PhaseSpace L →L[ℝ] PairL2 L :=
  (ContinuousLinearMap.fst ℝ (PairL2 L) DelayL2).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PairL2 L) DelayL2).toContinuousLinearMap

private def phaseSndL (L : ℝ) : PhaseSpace L →L[ℝ] DelayL2 :=
  (ContinuousLinearMap.snd ℝ (PairL2 L) DelayL2).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PairL2 L) DelayL2).toContinuousLinearMap

private lemma exists_gt_of_hasDerivWithinAt_Ici_pos {F : ℝ → ℝ} {c : ℝ}
    (hd : HasDerivWithinAt F c (Ici (0 : ℝ)) 0) (hc : 0 < c) :
    ∃ t : ℝ, 0 < t ∧ F 0 < F t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd
  have hseq_nhds : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hseq_mem : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ∈ Ici (0 : ℝ) \ {0} := fun n ↦
    ⟨mem_Ici.mpr (by positivity), mem_compl_singleton_iff.mpr (ne_of_gt (by positivity))⟩
  obtain ⟨N, hN⟩ :=
    ((hd.comp (tendsto_nhdsWithin_iff.mpr ⟨hseq_nhds, Eventually.of_forall hseq_mem⟩)).eventually
      (Ioi_mem_nhds hc)).exists
  let t : ℝ := (1 : ℝ) / ((N : ℝ) + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  have hsl : 0 < t⁻¹ * (F t - F 0) := by
    simpa [slope_def_field, sub_zero, div_eq_inv_mul, t] using hN
  have hdiff : 0 < F t - F 0 := by
    have h := mul_pos ht hsl
    rwa [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at h
  exact ⟨t, ht, by linarith⟩

private lemma exists_unique_const_delay_classicalSolution {L M d α β τ₀ : ℝ}
    (hL : 0 < L) (hτ₀ : 0 < τ₀) (hd0 : 0 ≤ d)
    (_ : IsAdmissibleDelay M d (fun _ ↦ τ₀)) (hgain : IsFeedbackGain α β d)
    {u₀ : PhaseSpace L} (hu₀ : u₀ ∈ kdvDelayDomain hL α β) :
    ∃ u : ℝ → PhaseSpace L,
      IsKdvGlobalClassicalSolution hL α β (fun _ ↦ τ₀) u₀ u ∧
      (∀ v : ℝ → PhaseSpace L, IsKdvGlobalClassicalSolution hL α β (fun _ ↦ τ₀) u₀ v →
        EqOn v u (Ici (0 : ℝ))) ∧
      (∀ (T : ℝ), 0 < T → ∀ w w' : ℝ → PhaseSpace L,
        w 0 = u₀ → ContinuousOn w (Icc (0 : ℝ) T) → ContinuousOn w' (Icc (0 : ℝ) T) →
        (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt w (w' t) (Icc (0 : ℝ) T) t ∧
          ∃ hw : w t ∈ (kdvDelayOp hL α β τ₀ 0).domain, w' t = kdvDelayOp hL α β τ₀ 0 ⟨w t, hw⟩) →
        EqOn w u (Icc (0 : ℝ) T)) := by
  let τ : ℝ → ℝ := fun _ ↦ τ₀
  obtain ⟨S, hS_gen, _⟩ := exists_semigroup_kdvDelayOp hL hgain hτ₀ hd0
  have hdτ0 : derivWithin τ (Ici (0 : ℝ)) 0 = 0 :=
    congrFun (derivWithin_const (Ici (0 : ℝ)) τ₀) 0
  have hFam0 : kdvDelayOpFamily hL α β τ 0 = S.generator := by
    rw [kdvDelayOpFamily_of_nonneg hL α β τ le_rfl]; dsimp [τ]; rw [hdτ0, hS_gen]
  have hu₀_gen : u₀ ∈ S.generator.domain := by rw [hS_gen, kdvDelayOp_domain]; exact hu₀
  have hu₀_S : u₀ ∈ S.domain := by rwa [← S.generator_domain]
  let u : ℝ → PhaseSpace L := fun t ↦ S.realOperator t u₀
  let u' : ℝ → PhaseSpace L := fun t ↦ S.realOperator t (S.generator ⟨u₀, hu₀_gen⟩)
  have hut_S : ∀ t : ℝ, u t ∈ S.domain := fun _ ↦ S.realOperator_mem_domain hu₀_S
  have hut_dom0 : ∀ t : ℝ, u t ∈ (kdvDelayOpFamily hL α β τ 0).domain := fun t ↦ by
    rw [hFam0, S.generator_domain]; exact hut_S t
  let uz : ℝ → LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0) :=
    fun t ↦ ⟨⟨u t, hut_dom0 t⟩⟩
  have huz_cont : Continuous uz := by
    have hsub : Continuous (fun t ↦
        LinearEvolution.GraphSpace.toGraphLp (kdvDelayOpFamily hL α β τ 0) (uz t)) := by
      have heq : (fun t ↦
          LinearEvolution.GraphSpace.toGraphLp (kdvDelayOpFamily hL α β τ 0) (uz t)) =
          fun t ↦ WithLp.toLp 2 (u t, u' t) := by
        funext t
        refine (WithLp.equiv 2 (PhaseSpace L × PhaseSpace L)).injective (Prod.ext rfl ?_)
        have hgen_eq := linearPMap_congr_apply hFam0 (x₁ := ⟨u t, hut_dom0 t⟩)
          (x₂ := ⟨u t, by rw [S.generator_domain]; exact hut_S t⟩) rfl
        exact hgen_eq.trans (S.realOperator_generator_map ⟨u₀, hu₀_S⟩)
      rw [heq]
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseSpace L)
        (PhaseSpace L)).symm.continuous.comp
        ((S.continuous_realOperator_apply u₀).prodMk (S.continuous_realOperator_apply _))
    exact (LinearEvolution.GraphSpace.isometry_toGraphLp
      _).isUniformInducing.isInducing.continuous_iff.mpr hsub
  have hu_sol : IsKdvGlobalClassicalSolution hL α β τ u₀ u := by
    rw [isKdvGlobalClassicalSolution_def]
    refine ⟨by simp [u, S.realOperator_zero], uz, huz_cont.continuousOn, fun _ _ ↦ rfl,
      u', (S.continuous_realOperator_apply _).continuousOn, fun t ht ↦ ?_⟩
    have hd := S.realOperator_hasDerivWithinAt_Ici ⟨u₀, hu₀_S⟩ ht
    rw [S.realOperator_generator_map ⟨u₀, hu₀_S⟩] at hd
    have hdτ : derivWithin τ (Ici (0 : ℝ)) t = 0 :=
      congrFun (derivWithin_const (Ici (0 : ℝ)) τ₀) t
    have hut_dom : u t ∈ (kdvDelayOp hL α β (τ t) (derivWithin τ (Ici (0 : ℝ)) t)).domain := by
      rw [kdvDelayOp_domain]; exact (kdvDelayOpFamily_domain hL α β τ 0) ▸ hut_dom0 t
    refine ⟨hd, hut_dom, ?_⟩
    have hdom_eq : kdvDelayOp hL α β (τ t) (derivWithin τ (Ici (0 : ℝ)) t) = S.generator := by
      dsimp [τ]; rw [hdτ, hS_gen]
    have hgen_eq := linearPMap_congr_apply hdom_eq (x₁ := ⟨u t, hut_dom⟩)
      (x₂ := ⟨u t, by rw [S.generator_domain]; exact hut_S t⟩) rfl
    exact (S.realOperator_generator_map ⟨u₀, hu₀_S⟩).symm.trans hgen_eq.symm
  have huniq_Icc : ∀ (T : ℝ), 0 < T → ∀ w w' : ℝ → PhaseSpace L,
      w 0 = u₀ → ContinuousOn w (Icc (0 : ℝ) T) → ContinuousOn w' (Icc (0 : ℝ) T) →
      (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt w (w' t) (Icc (0 : ℝ) T) t ∧
        ∃ hw : w t ∈ (kdvDelayOp hL α β τ₀ 0).domain, w' t = kdvDelayOp hL α β τ₀ 0 ⟨w t, hw⟩) →
      EqOn w u (Icc (0 : ℝ) T) := by
    intro T hT w w' hw0 hw_cont hw'_cont hw_der
    obtain ⟨C, m, hW₀⟩ := LinearEvolution.exists_isKatoEvolutionFamily_const T S
    let wz : ℝ → LinearEvolution.GraphSpace S.generator := fun t ↦
      let p := projIcc (0 : ℝ) T hT.le t
      ⟨⟨w p.1, by rw [hS_gen]; exact (hw_der p.1 p.2).2.choose⟩⟩
    have hwz_cont : Continuous wz := by
      have hw_p : Continuous (fun t ↦ w (projIcc (0 : ℝ) T hT.le t).1) :=
        hw_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t ↦
          (projIcc (0 : ℝ) T hT.le t).2
      have hw'_p : Continuous (fun t ↦ w' (projIcc (0 : ℝ) T hT.le t).1) :=
        hw'_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t ↦
          (projIcc (0 : ℝ) T hT.le t).2
      have hsub : Continuous (fun t ↦ LinearEvolution.GraphSpace.toGraphLp S.generator (wz t)) := by
        have heq : (fun t ↦ LinearEvolution.GraphSpace.toGraphLp S.generator (wz t)) =
            fun t ↦ WithLp.toLp 2
              (w (projIcc (0 : ℝ) T hT.le t).1, w' (projIcc (0 : ℝ) T hT.le t).1) := by
          funext t; let p := projIcc (0 : ℝ) T hT.le t
          refine (WithLp.equiv 2 (PhaseSpace L × PhaseSpace L)).injective (Prod.ext rfl ?_)
          exact (linearPMap_congr_apply hS_gen (x₁ := (wz t).val)
            (x₂ := ⟨w p.1, (hw_der p.1 p.2).2.choose⟩) rfl).trans
              (hw_der p.1 p.2).2.choose_spec.symm
        rw [heq]
        exact (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseSpace L)
          (PhaseSpace L)).symm.continuous.comp (hw_p.prodMk hw'_p)
      exact (LinearEvolution.GraphSpace.isometry_toGraphLp
        _).isUniformInducing.isInducing.continuous_iff.mpr hsub
    have hsol_w : LinearEvolution.IsNonautClassicalSolutionOn T (fun _ ↦ S.generator)
        S.isClosed_generator (fun _ _ ↦ S.isClosed_generator) (fun _ _ ↦ rfl) u₀ (fun _ ↦ 0) w := by
      refine ⟨hw0, wz, hwz_cont.continuousOn,
        fun t ht ↦ by simp [wz, projIcc_of_mem hT.le ht], w', hw'_cont,
        fun t ht ↦ ⟨(hw_der t ht).1, ?_⟩⟩
      rw [add_zero, LinearEvolution.operatorOnGraphL_apply]
      obtain ⟨_, hw'_t⟩ := (hw_der t ht).2; rw [hw'_t]
      exact linearPMap_congr_apply hS_gen.symm
        (by simp [wz, LinearEvolution.graphInclL_apply, projIcc_of_mem hT.le ht])
    intro t ht; simpa [LinearEvolution.duhamelEvolution_zero_forcing, u] using
      hsol_w.eqOn_duhamelEvolution hW₀ continuousOn_const ht
  refine ⟨u, hu_sol, fun v hv t ht ↦ ?_, huniq_Icc⟩
  have ht0 : 0 ≤ t := mem_Ici.mp ht
  obtain ⟨hv0, _, _, _, v', hv'_cont, hv_der⟩ :=
    (isKdvGlobalClassicalSolution_def hL α β τ u₀ v).mp hv
  have hv_cont : ContinuousOn v (Icc (0 : ℝ) (t + 1)) := fun r hr ↦
    ((hv_der r hr.1).1.mono Icc_subset_Ici_self).continuousWithinAt
  refine huniq_Icc (t + 1) (by linarith) v v' hv0 hv_cont (hv'_cont.mono Icc_subset_Ici_self)
    (fun r hr ↦ ?_) ⟨ht0, by simp⟩
  obtain ⟨hd, hv_dom, hv'_val⟩ := hv_der r hr.1
  have hdτ : derivWithin τ (Ici (0 : ℝ)) r = 0 :=
    congrFun (derivWithin_const (Ici (0 : ℝ)) τ₀) r
  have hv_dom0 : v r ∈ (kdvDelayOp hL α β τ₀ 0).domain := by
    rw [kdvDelayOp_domain]; rwa [kdvDelayOp_domain] at hv_dom
  refine ⟨hd.mono Icc_subset_Ici_self, hv_dom0, ?_⟩
  rw [hv'_val]
  exact linearPMap_congr_apply (by dsimp [τ]; rw [hdτ]) rfl

/-! ### Section 2: Discrepancy 1 — Strict Energy Derivative Gap under Constant Delay -/

/-- Along a classical solution of the linearized KdV--KdV delay system on `(0, 1)` with admissible
constant delay `τ(t) = 1` (`d = 1 / 2`) and admissible feedback gains `(α, β) = (3, 1)`, the
right-hand derivative of `totalEnergy` at `t = 0` equals `-1 / 2`, whereas the boundary quadratic
form `(1 / 2) * quadForm2 (phiMatrix α β d)` evaluated on the initial traces equals `-1 / 4`,
documenting that the inequality `dτ/dt ≤ d` yields `≤` rather than `=` in the energy-derivative
formula whenever `dτ/dt < d` and `z(t, 1) ≠ 0`. -/
theorem not_hasDerivWithinAt_totalEnergy_phiMatrix_of_const_delay :
    ∃ (L M d α β : ℝ) (τ : ℝ → ℝ) (hL : 0 < L) (u₀ : PhaseSpace L) (u : ℝ → PhaseSpace L)
      (η₀ : SpatialH3 L) (z₀ : DelayH1),
      IsAdmissibleDelay M d τ ∧
      IsFeedbackGain α β d ∧
      L < Real.sqrt 3 * Real.pi ∧
      β ≠ 0 ∧
      u₀ ∈ kdvDelayDomain hL α β ∧
      IsKdvGlobalClassicalSolution hL α β τ u₀ u ∧
      (∀ v : ℝ → PhaseSpace L, IsKdvGlobalClassicalSolution hL α β τ u₀ v →
        EqOn v u (Ici (0 : ℝ))) ∧
      h3ValueL η₀ = u₀.fst.fst ∧
      delayValueL z₀ = u₀.snd ∧
      HasDerivWithinAt (fun t ↦ totalEnergy β (τ t) (u t)) (-(1 / 2 : ℝ)) (Ici (0 : ℝ)) 0 ∧
      (1 / 2 : ℝ) * quadForm2 (phiMatrix α β d) (h3DerivTraceL hL η₀) (delayTrace1 z₀) =
        -(1 / 4 : ℝ) ∧
      ¬ HasDerivWithinAt (fun t ↦ totalEnergy β (τ t) (u t))
        ((1 / 2 : ℝ) * quadForm2 (phiMatrix α β d) (h3DerivTraceL hL η₀) (delayTrace1 z₀))
        (Ici (0 : ℝ)) 0 := by
  have hL : (0 : ℝ) < 1 := zero_lt_one
  let τ : ℝ → ℝ := fun _ ↦ 1
  have hτ : IsAdmissibleDelay 1 (1 / 2) τ :=
    isAdmissibleDelay_const zero_lt_one le_rfl (by norm_num) (by norm_num)
  have hgain : IsFeedbackGain 3 1 (1 / 2) := isFeedbackGain_three_one_half
  let ωFun : ℝ → ℝ := fun x ↦ x ^ 2 - x
  have hω_cd : ContDiff ℝ 3 ωFun := (contDiff_id.pow 2).sub contDiff_id
  obtain ⟨ω₀, _, hω_t0, hω_t1, _, hω_d1⟩ := exists_spatialH3_of_contDiff hL hω_cd
  have hω_der1 : deriv ωFun 1 = 1 := by
    have hd : HasDerivAt ωFun (2 * (1 : ℝ) ^ (2 - 1) - 1) 1 :=
      (hasDerivAt_pow 2 (1 : ℝ)).fun_sub (hasDerivAt_id (1 : ℝ))
    rw [hd.deriv]; norm_num
  obtain ⟨z₀, _, _, _, hz_t0, hz_t1⟩ := exists_delayH1_of_contDiff (f := fun ρ : ℝ ↦ ρ) contDiff_id
  let η₀ : SpatialH3 1 := 0
  let u₀ : PhaseSpace 1 := WithLp.toLp 2 (WithLp.toLp 2 (0, h3ValueL ω₀), delayValueL z₀)
  have hω_h01 : h3ToH1L ω₀ ∈ SpatialH01Submodule 1 := by
    rw [h3ToH1L_mem_h01_iff hL, hω_t0, hω_t1]; dsimp [ωFun]; norm_num
  have hu₀ : u₀ ∈ kdvDelayDomain hL 3 1 := by
    rw [mem_kdvDelayDomain_iff]
    refine ⟨0, ω₀, z₀, map_zero _, rfl, rfl,
      by rw [map_zero]; exact Submodule.zero_mem _, hω_h01, map_zero _, ?_, ?_⟩
    · rw [hz_t0, map_zero]
    · rw [hω_d1, hω_der1, map_zero, hz_t1]; ring
  obtain ⟨u, hu_sol, hu_uniq, _⟩ := exists_unique_const_delay_classicalSolution hL zero_lt_one
    (by norm_num) hτ hgain hu₀
  obtain ⟨hu0, _, _, _, u', _, hu_der⟩ := (isKdvGlobalClassicalSolution_def hL 3 1 τ u₀ u).mp hu_sol
  obtain ⟨hd_u, hu_dom0, hu'_0⟩ := hu_der 0 le_rfl
  have hdτ0 : derivWithin τ (Ici (0 : ℝ)) 0 = 0 :=
    congrFun (derivWithin_const (Ici (0 : ℝ)) (1 : ℝ)) 0
  have hu'_eval : u' 0 =
      WithLp.toLp 2
        (WithLp.toLp 2 (-h3Deriv1L2L ω₀ - h3Deriv3L2L ω₀, 0),
          delayTransportMulL 1 0 (delayDerivL z₀)) := by
    rw [hu'_0]
    have hdom_eq : kdvDelayOp hL 3 1 (τ 0) (derivWithin τ (Ici (0 : ℝ)) 0) =
        kdvDelayOp hL 3 1 1 0 := by dsimp [τ]; rw [hdτ0]
    have hu0_mem : u 0 ∈ (kdvDelayOp hL 3 1 1 0).domain := by rwa [kdvDelayOp_domain, hu0]
    have h1 := linearPMap_congr_apply hdom_eq (x₁ := ⟨u 0, hu_dom0⟩) (x₂ := ⟨u 0, hu0_mem⟩) rfl
    rw [h1, kdvDelayOp_apply_of_lift hL 3 1 1 0 ⟨u 0, hu0_mem⟩ 0 ω₀ z₀
      (by change h3ValueL 0 = (u 0).fst.fst; rw [hu0, map_zero]; rfl)
      (by change h3ValueL ω₀ = (u 0).fst.snd; rw [hu0]; rfl)
      (by change delayValueL z₀ = (u 0).snd; rw [hu0]; rfl),
      map_zero, map_zero, neg_zero, sub_zero]
  have hd_fst : HasDerivWithinAt (fun t ↦ (u t).fst) ((u' 0).fst) (Ici (0 : ℝ)) 0 :=
    (phaseFstL 1).hasFDerivAt.comp_hasDerivWithinAt 0 hd_u
  have hd_snd : HasDerivWithinAt (fun t ↦ (u t).snd) ((u' 0).snd) (Ici (0 : ℝ)) 0 :=
    (phaseSndL 1).hasFDerivAt.comp_hasDerivWithinAt 0 hd_u
  have hinner_fst : ⟪(u 0).fst, (u' 0).fst⟫_ℝ = 0 := by
    rw [hu0, hu'_eval, WithLp.prod_inner_apply]
    change ⟪(0 : SpatialL2 1), -h3Deriv1L2L ω₀ - h3Deriv3L2L ω₀⟫_ℝ +
      ⟪h3ValueL ω₀, (0 : SpatialL2 1)⟫_ℝ = 0
    simp
  have hinner_snd : ⟪(u 0).snd, (u' 0).snd⟫_ℝ = -(1 / 2 : ℝ) := by
    rw [real_inner_comm, hu0, hu'_eval]
    change ⟪delayTransportMulL 1 0 (delayDerivL z₀), delayValueL z₀⟫_ℝ = -(1 / 2 : ℝ)
    have hibp := inner_delayTransportMulL_eq (τ_t := 1) (dτ_t := 0) one_ne_zero z₀
    rw [hz_t0, hz_t1] at hibp
    linarith
  have hd_energy : HasDerivWithinAt (fun t ↦ totalEnergy 1 (τ t) (u t))
      (-(1 / 2 : ℝ)) (Ici (0 : ℝ)) 0 := by
    have hfun : (fun t ↦ totalEnergy 1 (τ t) (u t)) =
        fun t ↦ (1 / 2 : ℝ) * ‖(u t).fst‖ ^ 2 + (|(1 : ℝ)| / 2) * 1 * ‖(u t).snd‖ ^ 2 := by
      ext t; rw [totalEnergy_def]
    rw [hfun]
    refine (((hd_fst.norm_sq).const_mul (1 / 2 : ℝ)).add
      ((hd_snd.norm_sq).const_mul ((|(1 : ℝ)| / 2) * 1))).congr_deriv ?_
    rw [hinner_fst, hinner_snd]; norm_num
  have hphi : (1 / 2 : ℝ) * quadForm2 (phiMatrix 3 1 (1 / 2))
      (h3DerivTraceL hL η₀) (delayTrace1 z₀) = -(1 / 4 : ℝ) := by
    rw [quadForm2_phiMatrix, show η₀ = 0 from rfl, map_zero, hz_t1]; norm_num
  have hnot_eq : ¬ HasDerivWithinAt (fun t ↦ totalEnergy 1 (τ t) (u t))
      ((1 / 2 : ℝ) * quadForm2 (phiMatrix 3 1 (1 / 2)) (h3DerivTraceL hL η₀) (delayTrace1 z₀))
      (Ici (0 : ℝ)) 0 := by
    intro hbad
    have h1 := ContinuousLinearMap.ext_iff.mp
      ((uniqueDiffOn_Ici 0 0 (mem_Ici.mpr le_rfl)).eq hd_energy hbad) 1
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h1; linarith [hphi]
  exact ⟨1, 1, 1 / 2, 3, 1, τ, hL, u₀, u, η₀, z₀, hτ, hgain, one_lt_sqrt_three_mul_pi,
    one_ne_zero, hu₀, hu_sol, hu_uniq, map_zero _, rfl, hd_energy, hphi, hnot_eq⟩

/-! ### Section 3: Smooth Cubic Splines and Transport Calculus in `DelayL2` -/

private def posCube (s : ℝ) : ℝ := if 0 ≤ s then s ^ 3 else 0
private def posCube1 (s : ℝ) : ℝ := if 0 ≤ s then 3 * s ^ 2 else 0
private def posCube2 (s : ℝ) : ℝ := max (6 * s) 0

private lemma hasDerivAt_posCube1 (s : ℝ) : HasDerivAt posCube1 (posCube2 s) s := by
  rcases lt_trichotomy 0 s with hs | rfl | hs
  · have hev : posCube1 =ᶠ[𝓝 s] fun r ↦ 3 * r ^ 2 := by
      filter_upwards [Ioi_mem_nhds hs] with r hr; simp [posCube1, hr.le]
    rw [show posCube2 s = 6 * s from max_eq_left (by linarith)]
    exact (((hasDerivAt_pow 2 s).const_mul (3 : ℝ)).congr_deriv (by ring)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope, show posCube2 0 = 0 by simp [posCube2] ]
    refine squeeze_zero_norm (a := fun r ↦ 3 * |r|) (fun r ↦ ?_) ?_
    · rw [Real.norm_eq_abs, slope_def_field, show posCube1 0 = 0 by simp [posCube1],
        sub_zero, sub_zero]
      by_cases hr : 0 ≤ r
      · simp only [posCube1, hr, ↓reduceIte]
        by_cases hr0 : r = 0
        · simp [hr0]
        · rw [show 3 * r ^ 2 / r = 3 * r by field_simp [hr0], abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      · simp [posCube1, hr]
    · exact (show Tendsto (fun r : ℝ ↦ 3 * |r|) (𝓝 0) (𝓝 0) by
        simpa using (continuous_abs.tendsto (0 : ℝ)).const_mul (3 : ℝ)).mono_left nhdsWithin_le_nhds
  · have hev : posCube1 =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with r hr; simp [posCube1, not_le.mpr hr]
    rw [show posCube2 s = 0 from max_eq_right (by linarith)]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_posCube (s : ℝ) : HasDerivAt posCube (posCube1 s) s := by
  rcases lt_trichotomy 0 s with hs | rfl | hs
  · have hev : posCube =ᶠ[𝓝 s] fun r ↦ r ^ 3 := by
      filter_upwards [Ioi_mem_nhds hs] with r hr; simp [posCube, hr.le]
    simp only [posCube1, hs.le, ↓reduceIte]
    exact (show HasDerivAt (fun r : ℝ ↦ r ^ 3) (3 * s ^ 2) s by
      simpa using hasDerivAt_pow 3 s).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope, show posCube1 0 = 0 by simp [posCube1] ]
    refine squeeze_zero_norm (a := fun r ↦ r ^ 2) (fun r ↦ ?_) ?_
    · rw [Real.norm_eq_abs, slope_def_field, show posCube 0 = 0 by simp [posCube],
        sub_zero, sub_zero]
      by_cases hr : 0 ≤ r
      · simp only [posCube, hr, ↓reduceIte]
        by_cases hr0 : r = 0
        · simp [hr0]
        · rw [show r ^ 3 / r = r ^ 2 by field_simp [hr0], abs_of_nonneg (sq_nonneg r)]
      · simp [posCube, hr, sq_nonneg]
    · exact (show Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝 0) (𝓝 0) by
        simpa using (continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · have hev : posCube =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with r hr; simp [posCube, not_le.mpr hr]
    simp only [posCube1, not_le.mpr hs, ↓reduceIte]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev

private lemma contDiff_posCube : ContDiff ℝ 2 posCube := by
  have hc2 : Continuous posCube2 := (continuous_const.mul continuous_id).max continuous_const
  have hd1 : Differentiable ℝ posCube1 := fun s ↦ (hasDerivAt_posCube1 s).differentiableAt
  have hder1 : deriv posCube1 = posCube2 := funext fun s ↦ (hasDerivAt_posCube1 s).deriv
  have hcd1 : ContDiff ℝ 1 posCube1 := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨hd1, by simp, by rw [hder1]; exact contDiff_zero.mpr hc2⟩
  have hd0 : Differentiable ℝ posCube := fun s ↦ (hasDerivAt_posCube s).differentiableAt
  have hder0 : deriv posCube = posCube1 := funext fun s ↦ (hasDerivAt_posCube s).deriv
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hd0, by simp, by rwa [hder0]⟩

private def bumpSpline (ρ : ℝ) : ℝ :=
  posCube (ρ - 1 / 8) * posCube (3 / 8 - ρ)

private lemma contDiff_bumpSpline : ContDiff ℝ 2 bumpSpline :=
  (contDiff_posCube.comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_posCube.comp (contDiff_const.sub contDiff_id))

private lemma bumpSpline_eq_zero_of_le {ρ : ℝ} (hρ : ρ ≤ 1 / 8) : bumpSpline ρ = 0 := by
  dsimp [bumpSpline, posCube]
  split_ifs with h1
  · rw [show ρ - 1 / 8 = 0 by linarith]; ring
  all_goals ring

private lemma bumpSpline_eq_zero_of_ge {ρ : ℝ} (hρ : 3 / 8 ≤ ρ) : bumpSpline ρ = 0 := by
  dsimp [bumpSpline, posCube]
  split_ifs with h1 h2
  · rw [show 3 / 8 - ρ = 0 by linarith]; ring
  all_goals ring

private lemma taylor_bound_of_contDiff_two {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {M₂ : ℝ} (hM₂_nn : 0 ≤ M₂) (hM₂ : ∀ x : ℝ, |deriv (deriv g) x| ≤ M₂) (r δ : ℝ) :
    |g (r + δ) - g r - δ * deriv g r| ≤ M₂ * δ ^ 2 := by
  have hg1_cd : ContDiff ℝ 1 (deriv g) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) g from hg)).2.2
  have hg1_diff : Differentiable ℝ (deriv g) := hg1_cd.differentiable one_ne_zero
  have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hlip1 : ∀ t : ℝ, |deriv g (r + t) - deriv g r| ≤ M₂ * |t| := fun t ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := univ) (f := deriv g) (C := M₂)
      (fun x _ ↦ (hg1_diff x).hasDerivAt.hasDerivWithinAt)
      (fun x _ ↦ by rw [Real.norm_eq_abs]; exact hM₂ x)
      convex_univ (mem_univ r) (mem_univ (r + t))
    simpa [Real.norm_eq_abs] using hmvt
  let φ : ℝ → ℝ := fun t ↦ g (r + t) - g r - t * deriv g r
  have hφ_der : ∀ t : ℝ, HasDerivAt φ (deriv g (r + t) - deriv g r) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ g (r + s)) (deriv g (r + t)) t := by
      have hc := (hg_diff (r + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add r)
      exact (show HasDerivAt (fun s : ℝ ↦ g (r + s)) (deriv g (r + t) * 1) t from hc).congr_deriv
        (mul_one _)
    have h2 : HasDerivAt (fun s : ℝ ↦ s * deriv g r) (deriv g r) t := by
      simpa using (hasDerivAt_id t).mul_const (deriv g r)
    exact ((h1.sub_const (g r)).fun_sub h2).congr_deriv (by ring)
  let seg : Set ℝ := uIcc 0 δ
  have hmvt_φ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := seg) (f := φ) (C := M₂ * |δ|)
    (fun t _ ↦ (hφ_der t).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs]
      have ht_le : |t| ≤ |δ| := by
        dsimp only [seg] at ht
        rcases le_total 0 δ with hδ | hδ
        · rw [uIcc_of_le hδ] at ht
          rw [abs_of_nonneg ht.1, abs_of_nonneg hδ]; exact ht.2
        · rw [uIcc_of_ge hδ] at ht
          rw [abs_of_nonpos ht.2, abs_of_nonpos hδ]; linarith [ht.1]
      exact (hlip1 t).trans (mul_le_mul_of_nonneg_left ht_le hM₂_nn))
    (convex_uIcc 0 δ) left_mem_uIcc right_mem_uIcc
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt_φ
  simpa [φ, mul_assoc, ← sq, sq_abs] using hmvt_φ

private lemma exists_global_bounds_of_compact_derivs {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {a b : ℝ} (hconst_le : ∀ x ≤ a, g x = g a) (hconst_ge : ∀ x ≥ b, g x = g b) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ x : ℝ, |deriv g x| ≤ M₁) ∧ (∀ x : ℝ, |deriv (deriv g) x| ≤ M₂) := by
  let A : ℝ := min a b - 1
  let B : ℝ := max a b + 1
  have hd1_zero_out : ∀ x : ℝ, x ∉ Icc A B → deriv g x = 0 ∧ deriv (deriv g) x = 0 := by
    intro x hx
    rcases not_and_or.mp (show ¬(A ≤ x ∧ x ≤ B) from hx) with hlt | hgt
    · have hxa : x < a := by dsimp [A] at hlt; linarith [min_le_left a b]
      have hev : g =ᶠ[𝓝 x] fun _ ↦ g a := by
        filter_upwards [Iio_mem_nhds hxa] with y hy using hconst_le y hy.le
      have hev1 : deriv g =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hxa] with y hy
        have hy_ev : g =ᶠ[𝓝 y] fun _ ↦ g a := by
          filter_upwards [Iio_mem_nhds hy] with z hz using hconst_le z hz.le
        exact ((hasDerivAt_const y (g a)).congr_of_eventuallyEq hy_ev).deriv
      exact ⟨((hasDerivAt_const x (g a)).congr_of_eventuallyEq hev).deriv,
        ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev1).deriv⟩
    · have hxb : b < x := by dsimp [B] at hgt; linarith [le_max_right a b]
      have hev : g =ᶠ[𝓝 x] fun _ ↦ g b := by
        filter_upwards [Ioi_mem_nhds hxb] with y hy using hconst_ge y hy.le
      have hev1 : deriv g =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hxb] with y hy
        have hy_ev : g =ᶠ[𝓝 y] fun _ ↦ g b := by
          filter_upwards [Ioi_mem_nhds hy] with z hz using hconst_ge z hz.le
        exact ((hasDerivAt_const y (g b)).congr_of_eventuallyEq hy_ev).deriv
      exact ⟨((hasDerivAt_const x (g b)).congr_of_eventuallyEq hev).deriv,
        ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev1).deriv⟩
  have hg1_cd : ContDiff ℝ 1 (deriv g) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) g from hg)).2.2
  have hc1 : Continuous (deriv g) := hg1_cd.continuous
  have hc2 : Continuous (deriv (deriv g)) := hg1_cd.continuous_deriv le_rfl
  obtain ⟨K₁, hK₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc A B) hc1.continuousOn
  obtain ⟨K₂, hK₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc A B) hc2.continuousOn
  refine ⟨max K₁ 0, max K₂ 0, le_max_right _ _, le_max_right _ _, fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x ∈ Icc A B
    · exact (Real.norm_eq_abs _ ▸ hK₁ x hx).trans (le_max_left _ _)
    · rw [(hd1_zero_out x hx).1, abs_zero]; exact le_max_right _ _
  · by_cases hx : x ∈ Icc A B
    · exact (Real.norm_eq_abs _ ▸ hK₂ x hx).trans (le_max_left _ _)
    · rw [(hd1_zero_out x hx).2, abs_zero]; exact le_max_right _ _

private lemma norm_bumpSpline_l2_pos :
    ∀ z₀ : DelayH1, (delayValueL z₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] bumpSpline →
      0 < ‖delayValueL z₀‖ := by
  intro z₀ hz₀
  have hsq : ‖delayValueL z₀‖ ^ 2 = ∫ ρ in Ioo (0 : ℝ) 1, (bumpSpline ρ) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (delayValueL z₀)]
    refine integral_congr_ae ?_
    filter_upwards [hz₀] with ρ hρ
    rw [Real.norm_eq_abs, sq_abs, hρ]
  have hint : IntegrableOn (fun ρ ↦ (bumpSpline ρ) ^ 2) (Ioo (0 : ℝ) 1) volume :=
    (contDiff_bumpSpline.continuous.pow 2).continuousOn.integrableOn_compact isCompact_Icc
      |>.mono_set Ioo_subset_Icc_self
  let subI : Set ℝ := Ioo (3 / 16 : ℝ) (5 / 16 : ℝ)
  have hsub : subI ⊆ Ioo (0 : ℝ) 1 := fun ρ hρ ↦ ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  let c₀ : ℝ := ((1 / 16 : ℝ) ^ 6) ^ 2
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hlow_pt : ∀ ρ ∈ subI, c₀ ≤ (bumpSpline ρ) ^ 2 := fun ρ hρ ↦ by
    have h1 : 1 / 16 ≤ ρ - 1 / 8 := by linarith [hρ.1]
    have h2 : 1 / 16 ≤ 3 / 8 - ρ := by linarith [hρ.2]
    have hb : (1 / 16 : ℝ) ^ 6 ≤ bumpSpline ρ := by
      dsimp [bumpSpline, posCube]
      split_ifs with ha hb'
      · have hp1 : (1 / 16 : ℝ) ^ 3 ≤ (ρ - 1 / 8) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
        have hp2 : (1 / 16 : ℝ) ^ 3 ≤ (3 / 8 - ρ) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
        calc (1 / 16 : ℝ) ^ 6 = (1 / 16 : ℝ) ^ 3 * (1 / 16 : ℝ) ^ 3 := by ring
          _ ≤ (ρ - 1 / 8) ^ 3 * (3 / 8 - ρ) ^ 3 :=
            mul_le_mul hp1 hp2 (by positivity) (by positivity)
      · linarith
      · linarith
      · linarith
    exact pow_le_pow_left₀ (by positivity) hb 2
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ c₀) subI volume :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have h1 : ∫ _ in subI, c₀ ≤ ∫ ρ in subI, (bumpSpline ρ) ^ 2 :=
    setIntegral_mono_on hconst_int (hint.mono_set hsub) measurableSet_Ioo hlow_pt
  have h2 : ∫ ρ in subI, (bumpSpline ρ) ^ 2 ≤ ∫ ρ in Ioo (0 : ℝ) 1, (bumpSpline ρ) ^ 2 :=
    setIntegral_mono_set hint (Eventually.of_forall fun ρ ↦ sq_nonneg (bumpSpline ρ))
      (Eventually.of_forall hsub)
  have hval_c : ∫ _ in subI, c₀ = (1 / 8 : ℝ) * c₀ := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
      show (5 / 16 : ℝ) - 3 / 16 = 1 / 8 by norm_num, ENNReal.toReal_ofReal (by norm_num),
      mul_comm]
  have hpos_int : 0 < (1 / 8 : ℝ) * c₀ := mul_pos (by norm_num) hc₀_pos
  rw [hval_c] at h1
  have hsq_pos : 0 < ‖delayValueL z₀‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (delayValueL z₀)]

/-! ### Section 4: Discrepancy 2 — Missing Exponent `2` in Final-Time Delay Observability -/

/-- For the admissible system `L = 1 < √3 π`, `M = 2`, `d = 1 / 2`, `τ(t) = 2`, `α = 3`, `β = 1`,
and `T = 1`, no constant `C₁ : ℝ` can satisfy the linear final-time observability bound
`‖u₀.snd‖ ^ 2 ≤ C₁ * (‖(u T).snd‖ + ∫ t in Ioo 0 T, (delayTrace1 (z t)) ^ 2)` across all
classical initial states `u₀ ∈ kdvDelayDomain hL α β`: scaling a compactly supported `C²` delay
wave transported inside `(0, 1)` without reaching `ρ = 1` keeps `delayTrace1 (z t) = 0` on
`[0, 1]` and `‖(u 1).snd‖ = ‖u₀.snd‖`, so the quadratic left-hand side outgrows the linear
right-hand side for large amplitude. -/
theorem exists_classical_delay_norm_sq_gt_linear_observability :
    ∃ (L M d α β T : ℝ) (τ : ℝ → ℝ) (hL : 0 < L),
      IsAdmissibleDelay M d τ ∧
      IsFeedbackGain α β d ∧
      L < Real.sqrt 3 * Real.pi ∧
      β ≠ 0 ∧
      0 < T ∧
      ∀ C₁ : ℝ,
        ∃ (u₀ : PhaseSpace L) (u : ℝ → PhaseSpace L) (z : ℝ → DelayH1),
          u₀ ∈ kdvDelayDomain hL α β ∧
          IsKdvGlobalClassicalSolution hL α β τ u₀ u ∧
          (∀ v : ℝ → PhaseSpace L, IsKdvGlobalClassicalSolution hL α β τ u₀ v →
            EqOn v u (Ici (0 : ℝ))) ∧
          ContinuousOn z (Icc (0 : ℝ) T) ∧
          (∀ t ∈ Icc (0 : ℝ) T, delayValueL (z t) = (u t).snd) ∧
          (∀ t ∈ Icc (0 : ℝ) T, delayTrace1 (z t) = 0) ∧
          ¬ (‖u₀.snd‖ ^ 2 ≤
            C₁ * (‖(u T).snd‖ + ∫ t in Ioo (0 : ℝ) T, (delayTrace1 (z t)) ^ 2)) := by
  have hL : (0 : ℝ) < 1 := zero_lt_one
  let τ : ℝ → ℝ := fun _ ↦ 2
  have hτ : IsAdmissibleDelay 2 (1 / 2) τ :=
    isAdmissibleDelay_const zero_lt_two le_rfl (by norm_num) (by norm_num)
  have hgain : IsFeedbackGain 3 1 (1 / 2) := isFeedbackGain_three_one_half
  obtain ⟨M₁, M₂, hM₁_nn, hM₂_nn, hM₁, hM₂⟩ :=
    exists_global_bounds_of_compact_derivs contDiff_bumpSpline (a := 1 / 8) (b := 3 / 8)
      (fun x hx ↦ by rw [bumpSpline_eq_zero_of_le hx, bumpSpline_eq_zero_of_le le_rfl])
      (fun x hx ↦ by rw [bumpSpline_eq_zero_of_ge hx, bumpSpline_eq_zero_of_ge le_rfl])
  obtain ⟨zBase, _, hzBase_val, _, _, _⟩ :=
    exists_delayH1_of_contDiff (contDiff_bumpSpline.of_le one_le_two)
  have hnorm_pos : 0 < ‖delayValueL zBase‖ := norm_bumpSpline_l2_pos zBase hzBase_val
  refine ⟨1, 2, 1 / 2, 3, 1, 1, τ, hL, hτ, hgain, one_lt_sqrt_three_mul_pi, one_ne_zero,
    zero_lt_one, fun C₁ ↦ ?_⟩
  let A : ℝ := (max C₁ 1 + 1) / ‖delayValueL zBase‖
  have hA_pos : 0 < A := div_pos (by linarith [le_max_right C₁ 1]) hnorm_pos
  have hex_z : ∀ t : ℝ, ∃ zt : DelayH1,
      (delayValueL zt : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun ρ ↦ A * bumpSpline (ρ - t / 2)) ∧
      (delayDerivL zt : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun ρ ↦ A * deriv bumpSpline (ρ - t / 2)) ∧
      delayTrace0 zt = A * bumpSpline (0 - t / 2) ∧
      delayTrace1 zt = A * bumpSpline (1 - t / 2) := fun t ↦ by
    let ft : ℝ → ℝ := fun ρ ↦ A * bumpSpline (ρ - t / 2)
    have hft : ContDiff ℝ 1 ft := contDiff_const.mul
      ((contDiff_bumpSpline.of_le one_le_two).comp (contDiff_id.sub contDiff_const))
    obtain ⟨zt, _, hval, hder, ht0, ht1⟩ := exists_delayH1_of_contDiff hft
    have hder_eq : ∀ ρ : ℝ, deriv ft ρ = A * deriv bumpSpline (ρ - t / 2) := fun ρ ↦ by
      have hc : HasDerivAt (bumpSpline ∘ fun s ↦ s - t / 2)
          (deriv bumpSpline (ρ - t / 2) * 1) ρ :=
        (contDiff_bumpSpline.differentiable (by norm_num) _).hasDerivAt.comp ρ
          ((hasDerivAt_id' ρ).sub_const (t / 2))
      simpa only [mul_one] using
        ((show HasDerivAt (fun s : ℝ ↦ bumpSpline (s - t / 2)) _ ρ from hc).const_mul A).deriv
    refine ⟨zt, hval, ?_, ht0, ht1⟩
    filter_upwards [hder] with ρ hρ; rw [hρ, hder_eq ρ]
  choose zCurve hz_val hz_der hz_t0 hz_t1 using hex_z
  have hz_tr0_Icc : ∀ t ∈ Icc (0 : ℝ) 1, delayTrace0 (zCurve t) = 0 := fun t ht ↦ by
    rw [hz_t0 t, bumpSpline_eq_zero_of_le (by linarith [ht.1]), mul_zero]
  have hz_tr1_Icc : ∀ t ∈ Icc (0 : ℝ) 1, delayTrace1 (zCurve t) = 0 := fun t ht ↦ by
    rw [hz_t1 t, bumpSpline_eq_zero_of_ge (by linarith [ht.2]), mul_zero]
  let v : ℝ → PhaseSpace 1 := fun t ↦ WithLp.toLp 2 (0, delayValueL (zCurve t))
  have hv_dom : ∀ t ∈ Icc (0 : ℝ) 1, v t ∈ kdvDelayDomain hL 3 1 := fun t ht ↦ by
    rw [mem_kdvDelayDomain_iff]
    exact ⟨0, 0, zCurve t, map_zero _, map_zero _, rfl,
      by rw [map_zero]; exact Submodule.zero_mem _,
      by rw [map_zero]; exact Submodule.zero_mem _, map_zero _,
      by rw [hz_tr0_Icc t ht, map_zero], by rw [map_zero, hz_tr1_Icc t ht]; ring⟩
  have hlip_val : ∀ r s : ℝ, ‖delayValueL (zCurve r) - delayValueL (zCurve s)‖ ≤
      (A * M₁ / 2) * |r - s| := fun r s ↦ by
    refine delayL2_norm_le_of_ae_bound (by positivity) ?_
    filter_upwards [Lp.coeFn_sub (delayValueL (zCurve r)) (delayValueL (zCurve s)),
      hz_val r, hz_val s] with ρ hsub hr hs
    rw [hsub, Pi.sub_apply, hr, hs]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := univ) (f := bumpSpline) (C := M₁)
      (fun x _ ↦ (contDiff_bumpSpline.differentiable (by norm_num) x).hasDerivAt.hasDerivWithinAt)
      (fun x _ ↦ by rw [Real.norm_eq_abs]; exact hM₁ x)
      convex_univ (mem_univ (ρ - s / 2)) (mem_univ (ρ - r / 2))
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      show (ρ - r / 2) - (ρ - s / 2) = -(r - s) / 2 by ring, abs_div, abs_neg,
      (show |(2 : ℝ)| = 2 by norm_num)] at hmvt
    calc |A * bumpSpline (ρ - r / 2) - A * bumpSpline (ρ - s / 2)|
        = A * |bumpSpline (ρ - r / 2) - bumpSpline (ρ - s / 2)| := by
          rw [← mul_sub, abs_mul, abs_of_pos hA_pos]
      _ ≤ A * (M₁ * (|r - s| / 2)) := mul_le_mul_of_nonneg_left hmvt hA_pos.le
      _ = (A * M₁ / 2) * |r - s| := by ring
  have hlip_der : ∀ r s : ℝ, ‖delayDerivL (zCurve r) - delayDerivL (zCurve s)‖ ≤
      (A * M₂ / 2) * |r - s| := fun r s ↦ by
    have h1_cd : ContDiff ℝ 1 (deriv bumpSpline) :=
      (contDiff_succ_iff_deriv.mp
        (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) bumpSpline from contDiff_bumpSpline)).2.2
    refine delayL2_norm_le_of_ae_bound (by positivity) ?_
    filter_upwards [Lp.coeFn_sub (delayDerivL (zCurve r)) (delayDerivL (zCurve s)),
      hz_der r, hz_der s] with ρ hsub hr hs
    rw [hsub, Pi.sub_apply, hr, hs]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := univ) (f := deriv bumpSpline) (C := M₂)
      (fun x _ ↦ (h1_cd.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt)
      (fun x _ ↦ by rw [Real.norm_eq_abs]; exact hM₂ x)
      convex_univ (mem_univ (ρ - s / 2)) (mem_univ (ρ - r / 2))
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      show (ρ - r / 2) - (ρ - s / 2) = -(r - s) / 2 by ring, abs_div, abs_neg,
      (show |(2 : ℝ)| = 2 by norm_num)] at hmvt
    calc |A * deriv bumpSpline (ρ - r / 2) - A * deriv bumpSpline (ρ - s / 2)|
        = A * |deriv bumpSpline (ρ - r / 2) - deriv bumpSpline (ρ - s / 2)| := by
          rw [← mul_sub, abs_mul, abs_of_pos hA_pos]
      _ ≤ A * (M₂ * (|r - s| / 2)) := mul_le_mul_of_nonneg_left hmvt hA_pos.le
      _ = (A * M₂ / 2) * |r - s| := by ring
  have hzCurve_cont : Continuous zCurve := by
    rw [continuous_iff_continuousAt]
    intro s
    rw [ContinuousAt, TauCeti.W1p.tendsto_iff_value_gradient]
    refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    · refine Metric.eventually_nhds_iff.mpr ⟨ε / (A * M₁ / 2 + 1), div_pos hε (by positivity),
        fun r hr ↦ ?_⟩
      rw [dist_eq_norm, ← delayValueL_apply, ← delayValueL_apply]
      calc ‖delayValueL (zCurve r) - delayValueL (zCurve s)‖
          ≤ (A * M₁ / 2) * |r - s| := hlip_val r s
        _ ≤ (A * M₁ / 2 + 1) * |r - s| := by nlinarith [abs_nonneg (r - s)]
        _ < (A * M₁ / 2 + 1) * (ε / (A * M₁ / 2 + 1)) := by
          rw [Real.dist_eq] at hr; exact mul_lt_mul_of_pos_left hr (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    · refine Metric.eventually_nhds_iff.mpr ⟨ε / (A * M₂ / 2 + 1), div_pos hε (by positivity),
        fun r hr ↦ ?_⟩
      rw [dist_eq_norm, ← delayDerivL_apply, ← delayDerivL_apply]
      calc ‖delayDerivL (zCurve r) - delayDerivL (zCurve s)‖
          ≤ (A * M₂ / 2) * |r - s| := hlip_der r s
        _ ≤ (A * M₂ / 2 + 1) * |r - s| := by nlinarith [abs_nonneg (r - s)]
        _ < (A * M₂ / 2 + 1) * (ε / (A * M₂ / 2 + 1)) := by
          rw [Real.dist_eq] at hr; exact mul_lt_mul_of_pos_left hr (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
  let v' : ℝ → PhaseSpace 1 :=
    fun t ↦ WithLp.toLp 2 (0, delayTransportMulL 2 0 (delayDerivL (zCurve t)))
  have hv_der : ∀ t : ℝ, HasDerivAt v (v' t) t := fun t ↦ by
    rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (g := fun r ↦ (A * M₂ / 4) * |r - t|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hrt
      have hrt' : r ≠ t := hrt
      rw [slope_def_module]
      have hnorm_smul : ‖(r - t)⁻¹ • (v r - v t) - v' t‖ =
          |r - t|⁻¹ * ‖(v r - v t) - (r - t) • v' t‖ := by
        have hrew : (r - t)⁻¹ • (v r - v t) - v' t =
            (r - t)⁻¹ • ((v r - v t) - (r - t) • v' t) := by
          rw [smul_sub, smul_sub, inv_smul_smul₀ (sub_ne_zero.mpr hrt')]
          module
        rw [hrew, norm_smul, Real.norm_eq_abs, abs_inv]
      rw [hnorm_smul]
      have hsnd_only : ‖(v r - v t) - (r - t) • v' t‖ =
          ‖(delayValueL (zCurve r) - delayValueL (zCurve t)) -
            (r - t) • delayTransportMulL 2 0 (delayDerivL (zCurve t))‖ := by
        have hsq := WithLp.prod_norm_sq_eq_of_L2 ((v r - v t) - (r - t) • v' t)
        have hfst0 : (((v r - v t) - (r - t) • v' t).fst : PairL2 1) = 0 := by simp [v, v']
        rw [hfst0, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      rw [hsnd_only]
      have hle_B : ‖(delayValueL (zCurve r) - delayValueL (zCurve t)) -
          (r - t) • delayTransportMulL 2 0 (delayDerivL (zCurve t))‖ ≤
            (A * M₂ / 4) * (r - t) ^ 2 := by
        refine delayL2_norm_le_of_ae_bound (by positivity) ?_
        filter_upwards [
          Lp.coeFn_sub (delayValueL (zCurve r) - delayValueL (zCurve t))
            ((r - t) • delayTransportMulL 2 0 (delayDerivL (zCurve t))),
          Lp.coeFn_sub (delayValueL (zCurve r)) (delayValueL (zCurve t)),
          Lp.coeFn_smul (r - t) (delayTransportMulL 2 0 (delayDerivL (zCurve t))),
          delayTransportMulL_ae 2 0 (delayDerivL (zCurve t)),
          hz_val r, hz_val t, hz_der t]
          with ρ hsub1 hsub2 hsm hmul hvr hvt hdt
        rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hsm, Pi.smul_apply, hmul,
          hvr, hvt, hdt, smul_eq_mul]
        have hrew_pt : (A * bumpSpline (ρ - r / 2) - A * bumpSpline (ρ - t / 2)) -
            (r - t) * (((0 * ρ - 1) / 2) * (A * deriv bumpSpline (ρ - t / 2))) =
            A * (bumpSpline ((ρ - t / 2) + (-(r - t) / 2)) - bumpSpline (ρ - t / 2) -
              (-(r - t) / 2) * deriv bumpSpline (ρ - t / 2)) := by
          have harg : ρ - r / 2 = (ρ - t / 2) + (-(r - t) / 2) := by ring
          rw [harg]; ring
        rw [hrew_pt, abs_mul, abs_of_pos hA_pos]
        have htay := taylor_bound_of_contDiff_two contDiff_bumpSpline hM₂_nn hM₂
          (ρ - t / 2) (-(r - t) / 2)
        calc A * |bumpSpline ((ρ - t / 2) + (-(r - t) / 2)) - bumpSpline (ρ - t / 2) -
              (-(r - t) / 2) * deriv bumpSpline (ρ - t / 2)|
            ≤ A * (M₂ * (-(r - t) / 2) ^ 2) := mul_le_mul_of_nonneg_left htay hA_pos.le
          _ = (A * M₂ / 4) * (r - t) ^ 2 := by ring
      calc |r - t|⁻¹ * ‖(delayValueL (zCurve r) - delayValueL (zCurve t)) -
              (r - t) • delayTransportMulL 2 0 (delayDerivL (zCurve t))‖
          ≤ |r - t|⁻¹ * ((A * M₂ / 4) * (r - t) ^ 2) :=
            mul_le_mul_of_nonneg_left hle_B (by positivity)
        _ = (A * M₂ / 4) * |r - t| := by
          rw [← sq_abs]
          have hne : |r - t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hrt')
          field_simp [hne]
    · have h0 : Tendsto (fun r : ℝ ↦ (A * M₂ / 4) * |r - t|) (𝓝 t)
          (𝓝 ((A * M₂ / 4) * |t - t|)) :=
        ((continuous_id.sub continuous_const).abs.const_mul (A * M₂ / 4)).tendsto t
      rw [sub_self, abs_zero, mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
  have hv_cont : Continuous v :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PairL2 1) DelayL2).symm.continuous.comp
      (continuous_const.prodMk (delayValueL.continuous.comp hzCurve_cont))
  have hv'_cont : Continuous v' :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PairL2 1) DelayL2).symm.continuous.comp
      (continuous_const.prodMk
        ((delayTransportMulL 2 0).continuous.comp (delayDerivL.continuous.comp hzCurve_cont)))
  obtain ⟨u, hu_sol, hu_uniq, huniq_Icc⟩ := exists_unique_const_delay_classicalSolution hL
    zero_lt_two (by norm_num) hτ hgain (hv_dom 0 (left_mem_Icc.mpr zero_le_one))
  have hv_eq_u : EqOn v u (Icc (0 : ℝ) 1) := huniq_Icc 1 zero_lt_one v v' rfl
    hv_cont.continuousOn hv'_cont.continuousOn fun t ht ↦ ⟨(hv_der t).hasDerivWithinAt,
      by rw [kdvDelayOp_domain]; exact hv_dom t ht, by
        rw [kdvDelayOp_apply_of_lift hL 3 1 2 0 ⟨v t, by rw [kdvDelayOp_domain]; exact hv_dom t ht⟩
          0 0 (zCurve t) (map_zero _) (map_zero _) rfl, map_zero, map_zero, neg_zero, sub_zero]
        exact WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 (Prod.ext rfl rfl)) rfl)⟩
  have hv0_norm : ‖(v 0).snd‖ = max C₁ 1 + 1 := by
    have hsm : delayValueL (zCurve 0) = A • delayValueL zBase := by
      apply Lp.ext
      filter_upwards [hz_val 0, Lp.coeFn_smul A (delayValueL zBase), hzBase_val] with ρ h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, show ρ - (0 : ℝ) / 2 = ρ by ring]
    change ‖delayValueL (zCurve 0)‖ = max C₁ 1 + 1
    rw [hsm, norm_smul, Real.norm_of_nonneg hA_pos.le]
    exact div_mul_cancel₀ (max C₁ 1 + 1) hnorm_pos.ne'
  have hv_norm_const : ‖(v 1).snd‖ = ‖(v 0).snd‖ := by
    have hder_sq : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun r ↦ ‖(v r).snd‖ ^ 2) 0 (Icc (0 : ℝ) 1) t := fun t ht ↦ by
      have hd_snd : HasDerivAt (fun r ↦ (v r).snd) ((v' t).snd) t :=
        (phaseSndL 1).hasFDerivAt.comp_hasDerivAt t (hv_der t)
      have hinner0 : ⟪(v t).snd, (v' t).snd⟫_ℝ = 0 := by
        rw [real_inner_comm]
        change ⟪delayTransportMulL 2 0 (delayDerivL (zCurve t)), delayValueL (zCurve t)⟫_ℝ = 0
        have hibp := inner_delayTransportMulL_eq (τ_t := 2) (dτ_t := 0) two_ne_zero (zCurve t)
        rw [hz_tr0_Icc t ht, hz_tr1_Icc t ht] at hibp; linarith
      exact (hd_snd.hasDerivWithinAt.norm_sq).congr_deriv (by rw [hinner0, mul_zero])
    have hder_Ici : ∀ t ∈ Ico (0 : ℝ) 1,
        HasDerivWithinAt (fun r ↦ ‖(v r).snd‖ ^ 2) 0 (Ici t) t := fun t ht ↦
      ((hder_sq t ⟨ht.1, ht.2.le⟩).mono (s := Ico t 1)
        (fun _ hr ↦ ⟨ht.1.trans hr.1, hr.2.le⟩)).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, ht.2, fun _ hr ↦ ⟨hr.2, hr.1⟩⟩)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| constant_of_has_deriv_right_zero
      (fun r hr ↦ (hder_sq r hr).continuousWithinAt) hder_Ici 1 (right_mem_Icc.mpr zero_le_one)
  refine ⟨v 0, u, zCurve, hv_dom 0 (left_mem_Icc.mpr zero_le_one), hu_sol, hu_uniq,
    hzCurve_cont.continuousOn, fun t ht ↦ by rw [← hv_eq_u ht]; rfl, hz_tr1_Icc, ?_⟩
  have hu1_norm : ‖(u 1).snd‖ = max C₁ 1 + 1 := by
    rw [← hv_eq_u (right_mem_Icc.mpr zero_le_one), hv_norm_const, hv0_norm]
  have hint0 : ∫ t in Ioo (0 : ℝ) 1, (delayTrace1 (zCurve t)) ^ 2 = 0 := by
    have hset : EqOn (fun t ↦ (delayTrace1 (zCurve t)) ^ 2) (fun _ ↦ 0) (Ioo (0 : ℝ) 1) :=
      fun t ht ↦ by dsimp only; rw [hz_tr1_Icc t (Ioo_subset_Icc_self ht), zero_pow two_ne_zero]
    rw [setIntegral_congr_fun measurableSet_Ioo hset, integral_zero]
  rw [hu1_norm, hv0_norm, hint0, add_zero]
  nlinarith [le_max_right C₁ 1, le_max_left C₁ 1]

/-! ### Section 5: Discrepancy 3 — Omitted Delay Constant in Boundary Trace Estimate -/

private def bsplineStep (s : ℝ) : ℝ :=
  (posCube s - 3 * posCube (s - 1) + 3 * posCube (s - 2) - posCube (s - 3)) / 6

private lemma contDiff_bsplineStep : ContDiff ℝ 2 bsplineStep :=
  (((contDiff_posCube.sub (contDiff_const.mul (contDiff_posCube.comp
      (contDiff_id.sub contDiff_const)))).add
    (contDiff_const.mul (contDiff_posCube.comp (contDiff_id.sub contDiff_const)))).sub
    (contDiff_posCube.comp (contDiff_id.sub contDiff_const))).div_const 6

private lemma bsplineStep_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) : bsplineStep s = 0 := by
  dsimp [bsplineStep, posCube]
  split_ifs with h0 h1 h2 h3
  all_goals first
    | linarith
    | (have hs0 : s = 0 := le_antisymm hs h0; subst hs0; norm_num)

private lemma bsplineStep_eq_one_of_ge_three {s : ℝ} (hs : 3 ≤ s) : bsplineStep s = 1 := by
  dsimp [bsplineStep, posCube]
  split_ifs with h0 h1 h2 h3
  all_goals linarith

private lemma bsplineStep_bounds (s : ℝ) : 0 ≤ bsplineStep s ∧ bsplineStep s ≤ 1 := by
  dsimp [bsplineStep, posCube]
  split_ifs with h0 h1 h2 h3
  all_goals try (exfalso; linarith)
  · exact ⟨by ring_nf; norm_num, by ring_nf; norm_num⟩
  · have hid : s ^ 3 - 3 * (s - 1) ^ 3 + 3 * (s - 2) ^ 3 - 0 = 6 - (3 - s) ^ 3 := by ring
    rw [hid]
    have h3s_nn : 0 ≤ (3 - s) ^ 3 := pow_nonneg (by linarith) 3
    have h3s_le : (3 - s) ^ 3 ≤ 1 := by
      simpa using pow_le_pow_left₀ (by linarith : 0 ≤ 3 - s) (by linarith : 3 - s ≤ 1) 3
    exact ⟨by linarith, by linarith⟩
  · have hid_lo : s ^ 3 - 3 * (s - 1) ^ 3 + 3 * 0 - 0 =
        1 + 3 * (s - 1) + (s - 1) ^ 2 * (5 - 2 * s) := by ring
    have hid_hi : 6 - (s ^ 3 - 3 * (s - 1) ^ 3 + 3 * 0 - 0) =
        1 + 3 * (2 - s) + (2 - s) ^ 2 * (2 * s - 1) := by ring
    exact ⟨by nlinarith [sq_nonneg (s - 1)], by nlinarith [sq_nonneg (2 - s)]⟩
  · have hs_le : s ^ 3 ≤ 1 := by
      simpa using pow_le_pow_left₀ h0 (by linarith : s ≤ 1) 3
    exact ⟨by linarith [pow_nonneg h0 3], by linarith⟩
  · norm_num

private def boundedDelayMulL (m : ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hm : Measurable m)
    (hbound : ∀ ρ ∈ Ioo (0 : ℝ) 1, |m ρ| ≤ B) : DelayL2 →L[ℝ] DelayL2 :=
  have hmem : ∀ u : DelayL2, MemLp (fun ρ ↦ m ρ * u ρ) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    fun u ↦ by
      refine MemLp.mono' ((Lp.memLp u).norm.const_smul B)
        (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
      simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound ρ hρ) (abs_nonneg _)
  LinearMap.mkContinuous
    { toFun := fun u ↦ (hmem u).toLp (fun ρ ↦ m ρ * u ρ)
      map_add' := fun u v ↦ by
        apply Lp.ext
        filter_upwards [(hmem (u + v)).coeFn_toLp,
          Lp.coeFn_add ((hmem u).toLp _) ((hmem v).toLp _),
          (hmem u).coeFn_toLp, (hmem v).coeFn_toLp, Lp.coeFn_add u v]
          with ρ huv hadd hu hv huv'
        rw [huv, hadd, Pi.add_apply, hu, hv, huv', Pi.add_apply]; ring
      map_smul' := fun c u ↦ by
        apply Lp.ext
        filter_upwards [(hmem (c • u)).coeFn_toLp, Lp.coeFn_smul c ((hmem u).toLp _),
          (hmem u).coeFn_toLp, Lp.coeFn_smul c u] with ρ hcu hsmul hu hcu'
        rw [RingHom.id_apply, hcu, hsmul, Pi.smul_apply, hu, hcu', Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]; ring }
    B fun u ↦ by
      change ‖(hmem u).toLp (fun ρ ↦ m ρ * u ρ)‖ ≤ B * ‖u‖
      calc ‖(hmem u).toLp (fun ρ ↦ m ρ * u ρ)‖ ≤ ‖B • u‖ := by
            refine Lp.norm_le_norm_of_ae_le ?_
            filter_upwards [(hmem u).coeFn_toLp, Lp.coeFn_smul B u,
              ae_restrict_mem measurableSet_Ioo] with ρ h1 h2 hρ
            rw [h1, h2, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
              abs_mul, abs_of_nonneg hB]
            exact mul_le_mul_of_nonneg_right (hbound ρ hρ) (abs_nonneg _)
        _ = B * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hB]

private lemma boundedDelayMulL_ae (m : ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hm : Measurable m)
    (hbound : ∀ ρ ∈ Ioo (0 : ℝ) 1, |m ρ| ≤ B) (u : DelayL2) :
    (boundedDelayMulL m B hB hm hbound u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun ρ ↦ m ρ * u ρ := by dsimp [boundedDelayMulL]; exact MemLp.coeFn_toLp _

private lemma integral_weight_delayH1_ibp (z : DelayH1) {w w' : ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) (hw' : ∀ ρ : ℝ, HasDerivAt w (w' ρ) ρ) :
    ∫ ρ in Ioo (0 : ℝ) 1,
        (w' ρ * (delayValueL z ρ) ^ 2 + 2 * w ρ * delayValueL z ρ * delayDerivL z ρ) =
      w 1 * (delayTrace1 z) ^ 2 - w 0 * (delayTrace0 z) ^ 2 := by
  set r : ℝ → ℝ := fun ρ ↦
    TauCeti.W1p.intervalRepresentativeL zero_lt_one z (projIcc 0 1 zero_le_one ρ)
  have hr_ac : AbsolutelyContinuousOnInterval r 0 1 :=
    TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one z
  have hid_ac : AbsolutelyContinuousOnInterval (fun ρ : ℝ ↦ ρ) 0 1 :=
    (contDiff_id.contDiffOn : ContDiffOn ℝ 1 (fun ρ : ℝ ↦ ρ) (uIcc 0 1)
      ).absolutelyContinuousOnInterval
  have hφ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ w p.1 * p.2 ^ 2) :=
    (hw.comp contDiff_fst).mul (contDiff_snd.pow 2)
  have hF_ac : AbsolutelyContinuousOnInterval (fun ρ ↦ w ρ * (r ρ) ^ 2) 0 1 :=
    (AbsolutelyContinuousOnInterval.prodMk hid_ac hr_ac).comp_of_contDiffAt
      (φ := fun p : ℝ × ℝ ↦ w p.1 * p.2 ^ 2) fun _ _ ↦ hφ.contDiffAt
  have hF_der : ∀ᵐ ρ, ρ ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (fun s ↦ w s * (r s) ^ 2)
        (w' ρ * (r ρ) ^ 2 + 2 * w ρ * r ρ * TauCeti.W1p.gradient z ρ) ρ := by
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one z]
      with ρ hρ hmem
    have hrρ : HasDerivAt r (TauCeti.W1p.gradient z ρ) ρ := hρ hmem
    have hsq : HasDerivAt (fun s ↦ (r s) ^ 2) (2 * r ρ * TauCeti.W1p.gradient z ρ) ρ := by
      simpa only [sq] using (hrρ.fun_mul hrρ).congr_deriv (by ring)
    exact ((hw' ρ).fun_mul hsq).congr_deriv (by ring)
  have hftc := hF_ac.integral_eq_sub_of_ae_hasDerivAt hF_der
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    at hftc
  have hcongr : ∫ ρ in Ioo (0 : ℝ) 1,
        (w' ρ * (delayValueL z ρ) ^ 2 + 2 * w ρ * delayValueL z ρ * delayDerivL z ρ) =
      ∫ ρ in Ioo (0 : ℝ) 1,
        (w' ρ * (r ρ) ^ 2 + 2 * w ρ * r ρ * TauCeti.W1p.gradient z ρ) := by
    rw [delayValueL_apply, delayDerivL_apply]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one z] with ρ hρ
    rw [hρ]
  rw [hcongr, hftc]
  simp only [r, projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one),
    projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one), ← delayRepL_apply,
    ← delayTrace0_apply, ← delayTrace1_apply]

/-- Along a classical solution of the linearized KdV--KdV delay system on `(0, 1)` with admissible
constant delay `τ(t) = 10` (`M = 10`, `d = 1 / 2`), admissible feedback gains `(α, β) = (3, 1)`,
and horizon `T = 10`, the boundary trace integral
`(∫ t in Ioo 0 T, (h3DerivTraceL hL (η t)) ^ 2) + ∫ t in Ioo 0 T, (delayTrace1 (z t)) ^ 2`
equals at least `10 * ‖u₀.snd‖ ^ 2` and strictly exceeds the unweighted initial squared norm
`‖u₀.fst‖ ^ 2 + ‖u₀.snd‖ ^ 2`, documenting the omitted delay and dissipation-gap constant when
bounding boundary traces by unweighted initial data. -/
theorem exists_classical_trace_integral_gt_unweighted_norm_sq :
    ∃ (L M d α β T : ℝ) (τ : ℝ → ℝ) (hL : 0 < L) (u₀ : PhaseSpace L) (u : ℝ → PhaseSpace L)
      (η : ℝ → SpatialH3 L) (z : ℝ → DelayH1),
      IsAdmissibleDelay M d τ ∧
      IsFeedbackGain α β d ∧
      L < Real.sqrt 3 * Real.pi ∧
      β ≠ 0 ∧
      0 < T ∧
      u₀ ∈ kdvDelayDomain hL α β ∧
      IsKdvGlobalClassicalSolution hL α β τ u₀ u ∧
      (∀ v : ℝ → PhaseSpace L, IsKdvGlobalClassicalSolution hL α β τ u₀ v →
        EqOn v u (Ici (0 : ℝ))) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        h3ValueL (η t) = (u t).fst.fst ∧ delayValueL (z t) = (u t).snd) ∧
      IntegrableOn (fun t ↦ (h3DerivTraceL hL (η t)) ^ 2) (Ioo (0 : ℝ) T) volume ∧
      IntegrableOn (fun t ↦ (delayTrace1 (z t)) ^ 2) (Ioo (0 : ℝ) T) volume ∧
      ¬ ((∫ t in Ioo (0 : ℝ) T, (h3DerivTraceL hL (η t)) ^ 2) +
          (∫ t in Ioo (0 : ℝ) T, (delayTrace1 (z t)) ^ 2) ≤
        ‖u₀.fst‖ ^ 2 + ‖u₀.snd‖ ^ 2) := by
  have hL : (0 : ℝ) < 1 := zero_lt_one
  let τ : ℝ → ℝ := fun _ ↦ 10
  have hτ : IsAdmissibleDelay 10 (1 / 2) τ :=
    isAdmissibleDelay_const (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hgain : IsFeedbackGain 3 1 (1 / 2) := isFeedbackGain_three_one_half
  obtain ⟨z₀, _, hz₀_val, _, hz₀_t0, hz₀_t1⟩ :=
    exists_delayH1_of_contDiff (contDiff_bumpSpline.of_le one_le_two)
  have hnorm_pos : 0 < ‖delayValueL z₀‖ := norm_bumpSpline_l2_pos z₀ hz₀_val
  have hz₀_tr0 : delayTrace0 z₀ = 0 := by rw [hz₀_t0, bumpSpline_eq_zero_of_le (by norm_num)]
  have hz₀_tr1 : delayTrace1 z₀ = 0 := by rw [hz₀_t1, bumpSpline_eq_zero_of_ge (by norm_num)]
  let u₀ : PhaseSpace 1 := WithLp.toLp 2 (0, delayValueL z₀)
  have hu₀ : u₀ ∈ kdvDelayDomain hL 3 1 := by
    rw [mem_kdvDelayDomain_iff]
    exact ⟨0, 0, z₀, map_zero _, map_zero _, rfl,
      by rw [map_zero]; exact Submodule.zero_mem _,
      by rw [map_zero]; exact Submodule.zero_mem _, map_zero _,
      by rw [hz₀_tr0, map_zero], by rw [map_zero, hz₀_tr1]; ring⟩
  obtain ⟨u, hu_sol, hu_uniq, _⟩ := exists_unique_const_delay_classicalSolution hL (by norm_num)
    (by norm_num) hτ hgain hu₀
  obtain ⟨hu0, uz, huz_cont, huz_eq, u', _, hu_der⟩ :=
    (isKdvGlobalClassicalSolution_def hL 3 1 τ u₀ u).mp hu_sol
  have hu_dom_all : ∀ t : ℝ, ∃ (ηt ωt : SpatialH3 1) (zt : DelayH1),
      0 ≤ t →
        h3ValueL ηt = (u t).fst.fst ∧
        h3ValueL ωt = (u t).fst.snd ∧
        delayValueL zt = (u t).snd ∧
        delayTrace0 zt = h3DerivTraceL hL ηt := fun t ↦ by
    by_cases ht : 0 ≤ t
    · obtain ⟨_, hu_dom_t, _⟩ := hu_der t ht
      rw [kdvDelayOp_domain, mem_kdvDelayDomain_iff] at hu_dom_t
      obtain ⟨ηt, ωt, zt, h1, h2, h3, _, _, _, htr0, _⟩ := hu_dom_t
      exact ⟨ηt, ωt, zt, fun _ ↦ ⟨h1, h2, h3, htr0⟩⟩
    · exact ⟨0, 0, 0, fun h ↦ absurd h ht⟩
  choose η ω z hlift using hu_dom_all
  have hz_cont : ContinuousOn z (Ici (0 : ℝ)) := by
    intro t ht
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    rw [ContinuousWithinAt, TauCeti.W1p.tendsto_iff_value_gradient]
    have hval_lim : Tendsto (fun r ↦ TauCeti.W1p.value (z r)) (𝓝[Ici 0] t)
        (𝓝 (TauCeti.W1p.value (z t))) := by
      have hc : ContinuousOn (fun r ↦ (phaseSndL 1) (LinearEvolution.graphInclL _ (uz r)))
          (Ici (0 : ℝ)) :=
        (phaseSndL 1).continuous.comp_continuousOn
          ((LinearEvolution.graphInclL _).continuous.comp_continuousOn huz_cont)
      refine (hc t ht).congr (fun r hr ↦ ?_) ?_
      · rw [← delayValueL_apply, (hlift r (mem_Ici.mp hr)).2.2.1, huz_eq r (mem_Ici.mp hr)]; rfl
      · rw [← delayValueL_apply, (hlift t ht0).2.2.1, huz_eq t ht0]; rfl
    have hgrad_lim : Tendsto (fun r ↦ TauCeti.W1p.gradient (z r)) (𝓝[Ici 0] t)
        (𝓝 (TauCeti.W1p.gradient (z t))) := by
      have hc : ContinuousOn (fun r ↦ graphDelayDerivL hL hτ hgain (uz r)) (Ici (0 : ℝ)) :=
        (graphDelayDerivL hL hτ hgain).continuous.comp_continuousOn huz_cont
      have h_eq : ∀ r : ℝ, 0 ≤ r →
          TauCeti.W1p.gradient (z r) = graphDelayDerivL hL hτ hgain (uz r) := fun r hr ↦ by
        rw [← delayDerivL_apply]
        exact (graphDelayDerivL_apply_of_lift hL hτ hgain (uz r) (z r)
          (by rw [← LinearEvolution.graphInclL_apply, huz_eq r hr]; exact (hlift r hr).2.2.1)).symm
      exact (hc t ht).congr (fun r hr ↦ h_eq r (mem_Ici.mp hr)) (h_eq t ht0)
    exact ⟨hval_lim, hgrad_lim⟩
  have htr1_cont : ContinuousOn (fun t ↦ delayTrace1 (z t)) (Ici (0 : ℝ)) :=
    delayTrace1.continuous.comp_continuousOn hz_cont
  have htr0_cont : ContinuousOn (fun t ↦ h3DerivTraceL hL (η t)) (Ici (0 : ℝ)) :=
    (delayTrace0.continuous.comp_continuousOn hz_cont).congr fun t ht ↦
      ((hlift t (mem_Ici.mp ht)).2.2.2).symm
  have hint_η : IntegrableOn (fun t ↦ (h3DerivTraceL hL (η t)) ^ 2) (Ioo (0 : ℝ) 10) volume :=
    ((htr0_cont.mono Icc_subset_Ici_self).pow 2).integrableOn_compact isCompact_Icc
      |>.mono_set Ioo_subset_Icc_self
  have hint_z : IntegrableOn (fun t ↦ (delayTrace1 (z t)) ^ 2) (Ioo (0 : ℝ) 10) volume :=
    ((htr1_cont.mono Icc_subset_Ici_self).pow 2).integrableOn_compact isCompact_Icc
      |>.mono_set Ioo_subset_Icc_self
  let ψ : ℝ → ℝ := fun r ↦ bsplineStep (24 * r)
  have hψ_cd : ContDiff ℝ 2 ψ := contDiff_bsplineStep.comp (contDiff_const.mul contDiff_id)
  have hψ_zero : ∀ r ≤ (0 : ℝ), ψ r = 0 :=
    fun r hr ↦ bsplineStep_eq_zero_of_nonpos (by linarith)
  have hψ_one : ∀ r ≥ (1 / 8 : ℝ), ψ r = 1 :=
    fun r hr ↦ bsplineStep_eq_one_of_ge_three (by linarith)
  have hψ_bds : ∀ r : ℝ, 0 ≤ ψ r ∧ ψ r ≤ 1 := fun r ↦ bsplineStep_bounds (24 * r)
  obtain ⟨N₁, N₂, hN₁_nn, hN₂_nn, hN₁, hN₂⟩ :=
    exists_global_bounds_of_compact_derivs hψ_cd (a := 0) (b := 1 / 8)
      (fun r hr ↦ by rw [hψ_zero r hr, hψ_zero 0 le_rfl])
      (fun r hr ↦ by rw [hψ_one r hr, hψ_one (1 / 8) le_rfl])
  have hψ_abs : ∀ r : ℝ, |ψ r| ≤ 1 := fun r ↦ by
    rw [abs_of_nonneg (hψ_bds r).1]; exact (hψ_bds r).2
  let WOp : ℝ → (DelayL2 →L[ℝ] DelayL2) := fun s ↦
    boundedDelayMulL (fun ρ ↦ ψ (ρ - s / 10)) 1 zero_le_one
      (hψ_cd.continuous.measurable.comp (measurable_id.sub measurable_const))
      (fun ρ _ ↦ hψ_abs (ρ - s / 10))
  have hψ1_cont : Continuous (deriv ψ) :=
    (contDiff_succ_iff_deriv.mp
      (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) ψ from hψ_cd)).2.2.continuous
  let WOp' : ℝ → (DelayL2 →L[ℝ] DelayL2) := fun s ↦
    boundedDelayMulL (fun ρ ↦ -(1 / 10 : ℝ) * deriv ψ (ρ - s / 10)) (N₁ / 10) (by positivity)
      (measurable_const.mul (hψ1_cont.measurable.comp (measurable_id.sub measurable_const)))
      (fun ρ _ ↦ by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
        linarith [hN₁ (ρ - s / 10)])
  have hWOp_der : ∀ s : ℝ, HasDerivAt WOp (WOp' s) s := fun s ↦ by
    rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (g := fun r ↦ (N₂ / 100) * |r - s|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hrs
      have hrs' : r ≠ s := hrs
      rw [slope_def_module]
      have hnorm_smul : ‖(r - s)⁻¹ • (WOp r - WOp s) - WOp' s‖ =
          |r - s|⁻¹ * ‖(WOp r - WOp s) - (r - s) • WOp' s‖ := by
        have hrew : (r - s)⁻¹ • (WOp r - WOp s) - WOp' s =
            (r - s)⁻¹ • ((WOp r - WOp s) - (r - s) • WOp' s) := by
          rw [smul_sub, smul_sub, inv_smul_smul₀ (sub_ne_zero.mpr hrs')]
          module
        rw [hrew, norm_smul, Real.norm_eq_abs, abs_inv]
      rw [hnorm_smul]
      have hop_bd : ‖(WOp r - WOp s) - (r - s) • WOp' s‖ ≤ (N₂ / 100) * (r - s) ^ 2 := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
        let K : ℝ := (N₂ / 100) * (r - s) ^ 2
        have hK_nn : 0 ≤ K := by dsimp [K]; positivity
        calc ‖(((WOp r - WOp s) - (r - s) • WOp' s) f)‖
            ≤ ‖K • f‖ := by
              refine Lp.norm_le_norm_of_ae_le ?_
              filter_upwards [
                Lp.coeFn_sub ((WOp r - WOp s) f) (((r - s) • WOp' s) f),
                Lp.coeFn_sub (WOp r f) (WOp s f),
                Lp.coeFn_smul (r - s) (WOp' s f),
                boundedDelayMulL_ae (fun ρ ↦ ψ (ρ - r / 10)) 1 zero_le_one _ _ f,
                boundedDelayMulL_ae (fun ρ ↦ ψ (ρ - s / 10)) 1 zero_le_one _ _ f,
                boundedDelayMulL_ae (fun ρ ↦ -(1 / 10 : ℝ) * deriv ψ (ρ - s / 10))
                  (N₁ / 10) _ _ _ f,
                Lp.coeFn_smul K f]
                with ρ hsub1 hsub2 hsm hwr hws hw' hKf
              simp only [sub_apply, smul_apply] at hsub1 ⊢
              dsimp only [WOp, WOp'] at hsub1 hsub2 hsm ⊢
              rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hsm, Pi.smul_apply,
                hwr, hws, hw', hKf, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
                Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nn]
              have hfac : (ψ (ρ - r / 10) * f ρ - ψ (ρ - s / 10) * f ρ) -
                  (r - s) * (-(1 / 10 : ℝ) * deriv ψ (ρ - s / 10) * f ρ) =
                  (ψ ((ρ - s / 10) + (-(r - s) / 10)) - ψ (ρ - s / 10) -
                    (-(r - s) / 10) * deriv ψ (ρ - s / 10)) * f ρ := by
                have harg : ρ - r / 10 = (ρ - s / 10) + (-(r - s) / 10) := by ring
                rw [harg]; ring
              rw [hfac, abs_mul]
              have htay := taylor_bound_of_contDiff_two hψ_cd hN₂_nn hN₂
                (ρ - s / 10) (-(r - s) / 10)
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              exact htay.trans_eq (by dsimp [K]; ring)
          _ = K * ‖f‖ := by rw [norm_smul, Real.norm_of_nonneg hK_nn]
      calc |r - s|⁻¹ * ‖(WOp r - WOp s) - (r - s) • WOp' s‖
          ≤ |r - s|⁻¹ * ((N₂ / 100) * (r - s) ^ 2) :=
            mul_le_mul_of_nonneg_left hop_bd (by positivity)
        _ = (N₂ / 100) * |r - s| := by
          rw [← sq_abs]
          have hne : |r - s| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hrs')
          field_simp [hne]
    · have h0 : Tendsto (fun r : ℝ ↦ (N₂ / 100) * |r - s|) (𝓝 s) (𝓝 ((N₂ / 100) * |s - s|)) :=
        ((continuous_id.sub continuous_const).abs.const_mul (N₂ / 100)).tendsto s
      rw [sub_self, abs_zero, mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
  let I : ℝ → ℝ := fun s ↦ 10 * ⟪WOp s ((u s).snd), (u s).snd⟫_ℝ
  have hI_der : ∀ s : ℝ, 0 ≤ s →
      HasDerivWithinAt I (-ψ (1 - s / 10) * (delayTrace1 (z s)) ^ 2) (Ici (0 : ℝ)) s := by
    intro s hs
    obtain ⟨hd_u, hu_dom_s, hu'_s⟩ := hu_der s hs
    have hd_snd : HasDerivWithinAt (fun r ↦ (u r).snd) ((u' s).snd) (Ici (0 : ℝ)) s :=
      (phaseSndL 1).hasFDerivAt.comp_hasDerivWithinAt s hd_u
    have hdτ : derivWithin τ (Ici (0 : ℝ)) s = 0 :=
      congrFun (derivWithin_const (Ici (0 : ℝ)) (10 : ℝ)) s
    have hu'_snd_eq : (u' s).snd = delayTransportMulL 10 0 (delayDerivL (z s)) := by
      rw [hu'_s]
      have hdom_eq : kdvDelayOp hL 3 1 (τ s) (derivWithin τ (Ici (0 : ℝ)) s) =
          kdvDelayOp hL 3 1 10 0 := by dsimp [τ]; rw [hdτ]
      have hus_mem : u s ∈ (kdvDelayOp hL 3 1 10 0).domain := by
        rw [kdvDelayOp_domain]; rwa [kdvDelayOp_domain] at hu_dom_s
      have h1 := linearPMap_congr_apply hdom_eq
        (x₁ := ⟨u s, hu_dom_s⟩) (x₂ := ⟨u s, hus_mem⟩) rfl
      rw [h1, kdvDelayOp_apply_of_lift hL 3 1 10 0 ⟨u s, hus_mem⟩ (η s) (ω s) (z s)
        (hlift s hs).1 (hlift s hs).2.1 (hlift s hs).2.2.1]; rfl
    have hd_w_apply : HasDerivWithinAt (fun r ↦ WOp r ((u r).snd))
        (WOp' s ((u s).snd) + WOp s ((u' s).snd)) (Ici (0 : ℝ)) s :=
      (hWOp_der s).hasDerivWithinAt.clm_apply hd_snd
    refine ((hd_w_apply.inner ℝ hd_snd).const_mul 10).congr_deriv ?_
    simp only [inner_add_left, hu'_snd_eq, ← (hlift s hs).2.2.1]
    set zv := delayValueL (z s); set zd := delayDerivL (z s)
    have hint1 : ⟪WOp s zv, delayTransportMulL 10 0 zd⟫_ℝ =
        ∫ ρ in Ioo (0 : ℝ) 1, ψ (ρ - s / 10) * zv ρ * (-(1 / 10 : ℝ) * zd ρ) := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [boundedDelayMulL_ae (fun ρ ↦ ψ (ρ - s / 10)) 1 zero_le_one _ _ zv,
        delayTransportMulL_ae 10 0 zd] with ρ h1 h2
      dsimp only [WOp]; rw [RCLike.inner_apply, conj_trivial, h1, h2]; ring
    have hint2 : ⟪WOp' s zv, zv⟫_ℝ =
        ∫ ρ in Ioo (0 : ℝ) 1, (-(1 / 10 : ℝ) * deriv ψ (ρ - s / 10)) * (zv ρ) ^ 2 := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [boundedDelayMulL_ae (fun ρ ↦ -(1 / 10 : ℝ) * deriv ψ (ρ - s / 10))
        (N₁ / 10) _ _ _ zv] with ρ h1
      dsimp only [WOp']; rw [RCLike.inner_apply, conj_trivial, h1]; ring
    have hint3 : ⟪WOp s (delayTransportMulL 10 0 zd), zv⟫_ℝ =
        ∫ ρ in Ioo (0 : ℝ) 1, ψ (ρ - s / 10) * zv ρ * (-(1 / 10 : ℝ) * zd ρ) := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [boundedDelayMulL_ae (fun ρ ↦ ψ (ρ - s / 10)) 1 zero_le_one _ _
          (delayTransportMulL 10 0 zd), delayTransportMulL_ae 10 0 zd] with ρ h1 h2
      dsimp only [WOp]; rw [RCLike.inner_apply, conj_trivial, h1, h2]; ring
    have hi1 : Integrable (fun ρ ↦ ψ (ρ - s / 10) * zv ρ * (-(1 / 10 : ℝ) * zd ρ))
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      refine (L2.integrable_inner (𝕜 := ℝ) (WOp s zv) (delayTransportMulL 10 0 zd)).congr ?_
      filter_upwards [boundedDelayMulL_ae (fun ρ ↦ ψ (ρ - s / 10)) 1 zero_le_one _ _ zv,
        delayTransportMulL_ae 10 0 zd] with ρ h1 h2
      dsimp only [WOp]; rw [RCLike.inner_apply, conj_trivial, h1, h2]; ring
    have hi2 : Integrable (fun ρ ↦ (-(1 / 10 : ℝ) * deriv ψ (ρ - s / 10)) * (zv ρ) ^ 2)
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      refine (L2.integrable_inner (𝕜 := ℝ) (WOp' s zv) zv).congr ?_
      filter_upwards [boundedDelayMulL_ae (fun ρ ↦ -(1 / 10 : ℝ) * deriv ψ (ρ - s / 10))
        (N₁ / 10) _ _ _ zv] with ρ h1
      dsimp only [WOp']; rw [RCLike.inner_apply, conj_trivial, h1]; ring
    have hibp := integral_weight_delayH1_ibp (z s)
      (w := fun ρ ↦ -ψ (ρ - s / 10)) (w' := fun ρ ↦ -deriv ψ (ρ - s / 10))
      ((hψ_cd.of_le one_le_two).comp (contDiff_id.sub contDiff_const)).neg (fun ρ ↦ by
        have hc : HasDerivAt (ψ ∘ fun r ↦ r - s / 10) (deriv ψ (ρ - s / 10) * 1) ρ :=
          (hψ_cd.differentiable (by norm_num) _).hasDerivAt.comp ρ
            ((hasDerivAt_id' ρ).sub_const (s / 10))
        exact (show HasDerivAt (fun r ↦ ψ (r - s / 10)) _ ρ from hc).fun_neg.congr_deriv (by ring))
    have hsum_int : 10 * ((∫ ρ in Ioo (0 : ℝ) 1,
          (-(1 / 10 : ℝ) * deriv ψ (ρ - s / 10)) * (zv ρ) ^ 2) +
          2 * ∫ ρ in Ioo (0 : ℝ) 1, ψ (ρ - s / 10) * zv ρ * (-(1 / 10 : ℝ) * zd ρ)) =
        ∫ ρ in Ioo (0 : ℝ) 1,
          (-deriv ψ (ρ - s / 10) * (zv ρ) ^ 2 + 2 * (-ψ (ρ - s / 10)) * zv ρ * zd ρ) := by
      rw [← MeasureTheory.integral_const_mul, ← integral_add hi2 (hi1.const_mul 2),
        ← MeasureTheory.integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    rw [hψ_zero (0 - s / 10) (by linarith)] at hibp; rw [hint1, hint2, hint3]
    linarith [hsum_int, hibp]
  have hI0 : I 0 = 10 * ‖u₀.snd‖ ^ 2 := by
    have hw0 : WOp 0 u₀.snd = u₀.snd := by
      apply Lp.ext
      filter_upwards [boundedDelayMulL_ae (fun ρ ↦ ψ (ρ - (0 : ℝ) / 10)) 1 zero_le_one _ _ u₀.snd,
        hz₀_val] with ρ h1 h2
      dsimp only [WOp]; rw [h1, show u₀.snd = delayValueL z₀ from rfl, h2,
        show ρ - (0 : ℝ) / 10 = ρ by ring]
      by_cases hρ : ρ < 1 / 8
      · rw [bumpSpline_eq_zero_of_le hρ.le, mul_zero]
      · push Not at hρ; rw [hψ_one ρ hρ, one_mul]
    dsimp [I]; rw [hu0, hw0, real_inner_self_eq_norm_sq]
  have hI10 : I 10 = 0 := by
    have hw10 : WOp 10 ((u 10).snd) = 0 := by
      apply Lp.ext
      filter_upwards [boundedDelayMulL_ae (fun ρ ↦ ψ (ρ - (10 : ℝ) / 10)) 1 zero_le_one _ _
          ((u 10).snd), Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
        ae_restrict_mem measurableSet_Ioo] with ρ h1 h0 hρ
      dsimp only [WOp]; rw [h1, h0, Pi.zero_apply, hψ_zero (ρ - 10 / 10) (by linarith [hρ.2]),
        zero_mul]
    dsimp [I]; rw [hw10, inner_zero_left, mul_zero]
  have hI_cont : ContinuousOn I (Icc (0 : ℝ) 10) := fun s hs ↦
    ((hI_der s hs.1).mono Icc_subset_Ici_self).continuousWithinAt
  have hI_right : ∀ s ∈ Ioo (0 : ℝ) 10,
      HasDerivWithinAt I (-ψ (1 - s / 10) * (delayTrace1 (z s)) ^ 2) (Ioi s) s :=
    fun s hs ↦ (hI_der s hs.1.le).mono fun _ hr ↦ hs.1.le.trans hr.le
  have hcont_rhs : ContinuousOn (fun s ↦ -ψ (1 - s / 10) * (delayTrace1 (z s)) ^ 2)
      (uIcc (0 : ℝ) 10) := by
    rw [uIcc_of_le (by norm_num)]
    exact ((hψ_cd.continuous.comp (continuous_const.sub
      (continuous_id.div_const 10))).neg.continuousOn).mul
        ((htr1_cont.mono Icc_subset_Ici_self).pow 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (by norm_num : (0 : ℝ) ≤ 10)
    hI_cont hI_right hcont_rhs.intervalIntegrable
  rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo,
    hI10, hI0, zero_sub] at hftc
  have hint_w : IntegrableOn (fun s ↦ ψ (1 - s / 10) * (delayTrace1 (z s)) ^ 2)
      (Ioo (0 : ℝ) 10) volume := by
    exact ((((hψ_cd.continuous.comp (continuous_const.sub
      (continuous_id.div_const 10))).continuousOn).mul
      ((htr1_cont.mono Icc_subset_Ici_self).pow 2)).integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hten_eq : ∫ s in Ioo (0 : ℝ) 10, ψ (1 - s / 10) * (delayTrace1 (z s)) ^ 2 =
      10 * ‖u₀.snd‖ ^ 2 := by
    have hneg : ∫ s in Ioo (0 : ℝ) 10, (-ψ (1 - s / 10) * (delayTrace1 (z s)) ^ 2) =
        -(∫ s in Ioo (0 : ℝ) 10, ψ (1 - s / 10) * (delayTrace1 (z s)) ^ 2) := by
      rw [← MeasureTheory.integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    linarith
  have htr1_ge : 10 * ‖u₀.snd‖ ^ 2 ≤ ∫ s in Ioo (0 : ℝ) 10, (delayTrace1 (z s)) ^ 2 := by
    rw [← hten_eq]
    exact setIntegral_mono_on hint_w hint_z measurableSet_Ioo fun s _ ↦
      mul_le_of_le_one_left (sq_nonneg _) (hψ_bds (1 - s / 10)).2
  have htr0_nn : 0 ≤ ∫ s in Ioo (0 : ℝ) 10, (h3DerivTraceL hL (η s)) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hu0_fst0 : ‖u₀.fst‖ = 0 := by simp [u₀]
  have hu0_snd_pos : 0 < ‖u₀.snd‖ ^ 2 := sq_pos_of_pos hnorm_pos
  refine ⟨1, 10, 1 / 2, 3, 1, 10, τ, hL, u₀, u, η, z, hτ, hgain, one_lt_sqrt_three_mul_pi,
    one_ne_zero, by norm_num, hu₀, hu_sol, hu_uniq,
    fun t ht ↦ ⟨(hlift t ht.1).1, (hlift t ht.1).2.2.1⟩, hint_η, hint_z, ?_⟩
  rw [hu0_fst0]; linarith

/-! ### Section 6: Discrepancy 4 — Strict Increase of Unweighted Norm for Small Delay -/

/-- Along a classical solution of the linearized KdV--KdV delay system on `(0, 1)` with admissible
constant delay `τ(t) = 1 / 10` (`M = 1`, `d = 1 / 2`) and admissible feedback gains
`(α, β) = (3, 1)`, there exist `u₀ ∈ kdvDelayDomain hL α β` and `t > 0` such that the unweighted
quantity `‖(u t).fst‖ ^ 2 + |β| * ‖(u t).snd‖ ^ 2` strictly exceeds its initial value,
documenting that the delay factor `τ` cannot be omitted from the phase-space energy bound. -/
theorem exists_classical_unweighted_norm_sq_gt_initial :
    ∃ (L M d α β : ℝ) (τ : ℝ → ℝ) (hL : 0 < L) (u₀ : PhaseSpace L) (u : ℝ → PhaseSpace L)
      (t : ℝ),
      IsAdmissibleDelay M d τ ∧
      IsFeedbackGain α β d ∧
      L < Real.sqrt 3 * Real.pi ∧
      β ≠ 0 ∧
      u₀ ∈ kdvDelayDomain hL α β ∧
      IsKdvGlobalClassicalSolution hL α β τ u₀ u ∧
      (∀ v : ℝ → PhaseSpace L, IsKdvGlobalClassicalSolution hL α β τ u₀ v →
        EqOn v u (Ici (0 : ℝ))) ∧
      0 < t ∧
      ¬ (‖(u t).fst‖ ^ 2 + |β| * ‖(u t).snd‖ ^ 2 ≤ ‖u₀.fst‖ ^ 2 + |β| * ‖u₀.snd‖ ^ 2) := by
  have hL : (0 : ℝ) < 1 := zero_lt_one
  let τ : ℝ → ℝ := fun _ ↦ 1 / 10
  have hτ : IsAdmissibleDelay 1 (1 / 2) τ :=
    isAdmissibleDelay_const (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hgain : IsFeedbackGain 3 1 (1 / 2) := isFeedbackGain_three_one_half
  let ηFun : ℝ → ℝ := fun x ↦ x ^ 3 - x ^ 2
  let ωFun : ℝ → ℝ := fun x ↦ -3 * x ^ 2 + 3 * x
  obtain ⟨η₀, _, hη_t0, hη_t1, hη_d0, hη_d1⟩ := exists_spatialH3_of_contDiff hL (g := ηFun)
    ((contDiff_id.pow 3).sub (contDiff_id.pow 2))
  obtain ⟨ω₀, _, hω_t0, hω_t1, _, hω_d1⟩ := exists_spatialH3_of_contDiff hL (g := ωFun)
    ((contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul contDiff_id))
  obtain ⟨z₀, _, _, _, hz_t0, hz_t1⟩ :=
    exists_delayH1_of_contDiff (f := fun ρ : ℝ ↦ 1 - ρ) (contDiff_const.sub contDiff_id)
  have hη_der0 : deriv ηFun 0 = 0 := by
    have hd : HasDerivAt ηFun (3 * (0 : ℝ) ^ (3 - 1) - 2 * (0 : ℝ) ^ (2 - 1)) 0 :=
      (hasDerivAt_pow 3 (0 : ℝ)).fun_sub (hasDerivAt_pow 2 (0 : ℝ))
    rw [hd.deriv]; norm_num
  have hη_der1 : deriv ηFun 1 = 1 := by
    have hd : HasDerivAt ηFun (3 * (1 : ℝ) ^ (3 - 1) - 2 * (1 : ℝ) ^ (2 - 1)) 1 :=
      (hasDerivAt_pow 3 (1 : ℝ)).fun_sub (hasDerivAt_pow 2 (1 : ℝ))
    rw [hd.deriv]; norm_num
  have hω_der1 : deriv ωFun 1 = -3 := by
    have hd : HasDerivAt ωFun (-3 * (2 * (1 : ℝ) ^ (2 - 1)) + 3 * 1) 1 :=
      ((hasDerivAt_pow 2 (1 : ℝ)).const_mul (-3)).fun_add ((hasDerivAt_id (1 : ℝ)).const_mul 3)
    rw [hd.deriv]; norm_num
  have hη_h01 : h3ToH1L η₀ ∈ SpatialH01Submodule 1 := by
    rw [h3ToH1L_mem_h01_iff hL, hη_t0, hη_t1]; dsimp [ηFun]; norm_num
  have hω_h01 : h3ToH1L ω₀ ∈ SpatialH01Submodule 1 := by
    rw [h3ToH1L_mem_h01_iff hL, hω_t0, hω_t1]; dsimp [ωFun]; norm_num
  let u₀ : PhaseSpace 1 := WithLp.toLp 2 (WithLp.toLp 2 (h3ValueL η₀, h3ValueL ω₀), delayValueL z₀)
  have hu₀ : u₀ ∈ kdvDelayDomain hL 3 1 := by
    rw [mem_kdvDelayDomain_iff]; refine ⟨η₀, ω₀, z₀, rfl, rfl, rfl, hη_h01, hω_h01, ?_, ?_, ?_⟩
    · rw [hη_d0, hη_der0]
    · rw [hz_t0, hη_d1, hη_der1]; norm_num
    · rw [hω_d1, hω_der1, hη_d1, hη_der1, hz_t1]; norm_num
  obtain ⟨u, hu_sol, hu_uniq, _⟩ := exists_unique_const_delay_classicalSolution hL (by norm_num)
    (by norm_num) hτ hgain hu₀
  obtain ⟨hu0, _, _, _, u', _, hu_der⟩ := (isKdvGlobalClassicalSolution_def hL 3 1 τ u₀ u).mp hu_sol
  obtain ⟨hd_u, hu_dom0, hu'_0⟩ := hu_der 0 le_rfl
  have hdτ0 : derivWithin τ (Ici (0 : ℝ)) 0 = 0 :=
    congrFun (derivWithin_const (Ici (0 : ℝ)) (1 / 10 : ℝ)) 0
  have hu'_eval : u' 0 = WithLp.toLp 2
      (WithLp.toLp 2 (-h3Deriv1L2L ω₀ - h3Deriv3L2L ω₀, -h3Deriv1L2L η₀ - h3Deriv3L2L η₀),
        delayTransportMulL (1 / 10) 0 (delayDerivL z₀)) := by
    rw [hu'_0]
    have hdom_eq : kdvDelayOp hL 3 1 (τ 0) (derivWithin τ (Ici (0 : ℝ)) 0) =
        kdvDelayOp hL 3 1 (1 / 10) 0 := by dsimp [τ]; rw [hdτ0]
    have hu0_mem : u 0 ∈ (kdvDelayOp hL 3 1 (1 / 10) 0).domain := by rwa [kdvDelayOp_domain, hu0]
    have h1 := linearPMap_congr_apply hdom_eq (x₁ := ⟨u 0, hu_dom0⟩) (x₂ := ⟨u 0, hu0_mem⟩) rfl
    rw [h1, kdvDelayOp_apply_of_lift hL 3 1 (1 / 10) 0 ⟨u 0, hu0_mem⟩ η₀ ω₀ z₀
      (by change h3ValueL η₀ = (u 0).fst.fst; rw [hu0]; rfl)
      (by change h3ValueL ω₀ = (u 0).fst.snd; rw [hu0]; rfl)
      (by change delayValueL z₀ = (u 0).snd; rw [hu0]; rfl)]
  have hd_fst : HasDerivWithinAt (fun t ↦ (u t).fst) ((u' 0).fst) (Ici (0 : ℝ)) 0 :=
    (phaseFstL 1).hasFDerivAt.comp_hasDerivWithinAt 0 hd_u
  have hd_snd : HasDerivWithinAt (fun t ↦ (u t).snd) ((u' 0).snd) (Ici (0 : ℝ)) 0 :=
    (phaseSndL 1).hasFDerivAt.comp_hasDerivWithinAt 0 hd_u
  have hinner_fst : ⟪(u 0).fst, (u' 0).fst⟫_ℝ = -3 := by
    rw [real_inner_comm, hu0, hu'_eval, WithLp.prod_inner_apply]
    change ⟪-h3Deriv1L2L ω₀ - h3Deriv3L2L ω₀, h3ValueL η₀⟫_ℝ +
      ⟪-h3Deriv1L2L η₀ - h3Deriv3L2L η₀, h3ValueL ω₀⟫_ℝ = -3
    rw [inner_kdvLinear_symm_eq hL hη_h01 hω_h01 (by rw [hη_d0, hη_der0]),
      hη_d1, hη_der1, hω_d1, hω_der1]; norm_num
  have hinner_snd : ⟪(u 0).snd, (u' 0).snd⟫_ℝ = 5 := by
    rw [real_inner_comm, hu0, hu'_eval]
    change ⟪delayTransportMulL (1 / 10) 0 (delayDerivL z₀), delayValueL z₀⟫_ℝ = 5
    have hibp := inner_delayTransportMulL_eq (τ_t := 1 / 10) (dτ_t := 0) (by norm_num) z₀
    rw [hz_t0, hz_t1] at hibp; linarith
  let F : ℝ → ℝ := fun t ↦ ‖(u t).fst‖ ^ 2 + |(1 : ℝ)| * ‖(u t).snd‖ ^ 2
  have hd_F : HasDerivWithinAt F 4 (Ici (0 : ℝ)) 0 := by
    refine (hd_fst.norm_sq.add ((hd_snd.norm_sq).const_mul |(1 : ℝ)|)).congr_deriv ?_
    rw [hinner_fst, hinner_snd]; norm_num
  obtain ⟨t, ht_pos, hFt⟩ := exists_gt_of_hasDerivWithinAt_Ici_pos hd_F (by norm_num)
  refine ⟨1, 1, 1 / 2, 3, 1, τ, hL, u₀, u, t, hτ, hgain, one_lt_sqrt_three_mul_pi, one_ne_zero,
    hu₀, hu_sol, hu_uniq, ht_pos, ?_⟩
  dsimp [F] at hFt; rw [hu0] at hFt; linarith

end Papers.arxiv_2305_15532

end
