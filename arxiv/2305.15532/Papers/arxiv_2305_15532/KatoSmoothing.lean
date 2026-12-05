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

public import Papers.arxiv_2305_15532.LinearTraces

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import Mathlib.Topology.DenseEmbedding
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Kato Smoothing and Boundary Observability for the Linear KdV--KdV System

This module establishes Proposition 2.4 (`\label{pr:Kato}`) from Capistrano-Filho, Chentouf,
Gonzalez Martinez, and Muñoz (`arXiv:2305.15532v1`), proved under standard Lean axioms (building
on the `GraphSpace` Sobolev lift and classical energy/Morawetz bounds from `LinearTraces` and the
nonautonomous evolution family from `CauchyWellPosedness`).

## Main declarations

* `kdvLinearDelayContL`, `kdvLinearBourgainL`, `kdvLinearTraceEtaXL`, `kdvLinearTraceZ1L`:
  continuous linear solution and boundary-trace operators from `PhaseSpace L` into
  `C([0, T], L²(0, 1))`, `BourgainSpace L T`, and `L²(0, T)`.
* `kdvLinearBourgainL_contPart_apply`, `kdvLinearOperators_ae_of_domain`,
  `kdvLinearBourgainL_h1Part_mem_h01`: agreement with mild solutions, classical Sobolev/trace
  compatibility on `kdvDelayDomain`, and a.e. `[H₀¹(0, L)]²` spatial regularity.
* `kdv_kato_energy_le`, `kdv_kato_trace_le_totalEnergy`, `kdv_kato_trace_le`,
  `kdv_kato_smoothing_le`, `kdv_kato_initial_spatial_le`, `kdv_kato_initial_delay_weighted_le`,
  `exists_kdv_kato_initial_delay_le`: all five a priori, trace, Kato smoothing, and initial-data
  observability estimates of Proposition 2.4 (`\label{eq:Kato1}`--`\label{eq:Kato4}`).

## Source correspondence

* `KdV-KdV-Boundary-time-dep-delay.tex` (`arXiv:2305.15532v1`):
  * Proposition 2.4 (`\label{pr:Kato}`):
    * `\label{eq:Kato1}`: `kdv_kato_energy_le`.
    * `\label{eq:Katotr0}`: `kdv_kato_trace_le_totalEnergy`, `kdv_kato_trace_le`.
    * `\label{eq:Kato2}`: `kdv_kato_smoothing_le`.
    * `\label{eq:Kato3}`: `kdv_kato_initial_spatial_le`.
    * `\label{eq:Kato4}`: `kdv_kato_initial_delay_weighted_le`, `exists_kdv_kato_initial_delay_le`.
  * See `README.md` (`## Formalization Notes`) for details of the repaired inequalities in
    `\label{eq:Kato1}`, `\label{eq:Katotr0}`, `\label{eq:Kato2}`, `\label{eq:Kato3}`, and
    `\label{eq:Kato4}`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2305_15532

private def phaseFstL (L : ℝ) : PhaseSpace L →L[ℝ] PairL2 L :=
  (ContinuousLinearMap.fst ℝ (PairL2 L) DelayL2).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PairL2 L) DelayL2).toContinuousLinearMap

private def phaseSndL (L : ℝ) : PhaseSpace L →L[ℝ] DelayL2 :=
  (ContinuousLinearMap.snd ℝ (PairL2 L) DelayL2).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PairL2 L) DelayL2).toContinuousLinearMap

private lemma integrable_Ioo_of_cont {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    Integrable f (volume.restrict (Ioo a b)) :=
  hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma integrable_Ioo_const_mul {a b : ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    Integrable (fun t ↦ c * f t) (volume.restrict (Ioo a b)) :=
  integrable_Ioo_of_cont (continuousOn_const.mul hf)

private lemma continuous_norm_sq_comp {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (Lmap : X →L[ℝ] Y) :
    Continuous fun x ↦ ‖Lmap x‖ ^ 2 :=
  (continuous_pow 2).comp Lmap.continuous.norm

private lemma continuous_add_fn {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x ↦ f x + g x :=
  hf.add hg

private lemma continuous_const_mul_fn {X : Type*} [TopologicalSpace X] (c : ℝ) {f : X → ℝ}
    (hf : Continuous f) : Continuous fun x ↦ c * f x :=
  continuous_const.mul hf

/-! ### Section 1: Classical Estimates on `kdvDelayDomain` -/

private lemma classical_kato_estimates {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    {u₀ : PhaseSpace L} (hu₀ : u₀ ∈ kdvDelayDomain hL α β) :
    ∃ uz : ℝ → LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0),
      ContinuousOn uz (Ici (0 : ℝ)) ∧
      (∀ t ≥ (0 : ℝ), LinearEvolution.graphInclL _ (uz t) = kdvLinearMildSol hL hτ hgain u₀ t) ∧
      (∀ s ∈ Icc (0 : ℝ) T,
        effEnergy α β (τ s) (kdvLinearMildSol hL hτ hgain u₀ s) +
          effTraceGap α β d * (∫ t in Ioo (0 : ℝ) s,
            ((graphEtaDerivTraceL hL hτ hgain (uz t)) ^ 2 +
              (graphDelayTrace1L hL hτ hgain (uz t)) ^ 2)) ≤ effEnergy α β (τ 0) u₀) ∧
      (∫ t in Ioo (0 : ℝ) T, ‖pairH1DerivL L (graphPairH1L hL hτ hgain (uz t))‖ ^ 2 ≤
        kdvKatoConst α β d (τ 0) L T * ‖u₀‖ ^ 2) ∧
      (‖u₀.fst‖ ^ 2 ≤
        (1 / T) * (∫ t in Ioo (0 : ℝ) T, ‖(kdvLinearMildSol hL hτ hgain u₀ t).fst‖ ^ 2) +
          (2 * α + |β|) * (∫ t in Ioo (0 : ℝ) T, (graphEtaDerivTraceL hL hτ hgain (uz t)) ^ 2) +
          |β| * (∫ t in Ioo (0 : ℝ) T, (graphDelayTrace1L hL hτ hgain (uz t)) ^ 2)) ∧
      (τ 0 * ‖u₀.snd‖ ^ 2 ≤
        τ T * ‖(kdvLinearMildSol hL hτ hgain u₀ T).snd‖ ^ 2 +
          ∫ t in Ioo (0 : ℝ) T,
            (1 - derivWithin τ (Ici (0 : ℝ)) t) * (graphDelayTrace1L hL hτ hgain (uz t)) ^ 2) := by
  let z₀ : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0) :=
    ⟨⟨u₀, by rwa [kdvDelayOpFamily_domain]⟩⟩
  obtain ⟨uz, huz_cont, huz_raw, u', _, hderiv⟩ :=
    (isGlobalKatoEvolutionFamily_kdvEvolutionFamily hL hτ hgain).2.2.2.2 z₀
  have hfun : (fun r ↦ kdvEvolutionFamily hL hτ hgain r 0 (LinearEvolution.graphInclL _ z₀)) =
      kdvLinearMildSol hL hτ hgain u₀ := funext fun r ↦ (kdvLinearMildSol_def hL hτ hgain u₀ r).symm
  have huz_eq : ∀ t ≥ (0 : ℝ),
      LinearEvolution.graphInclL _ (uz t) = kdvLinearMildSol hL hτ hgain u₀ t :=
    fun t ht ↦ (huz_raw t ht).trans (kdvLinearMildSol_def hL hτ hgain u₀ t).symm
  set u := kdvLinearMildSol hL hτ hgain u₀
  have hdu_Ici : ∀ t ≥ (0 : ℝ), HasDerivWithinAt u
      (LinearEvolution.operatorOnGraphL (isClosed_kdvDelayOpFamily hL hτ hgain 0)
        (isClosed_kdvDelayOpFamily hL hτ hgain t)
        (kdvDelayOpFamily_domain_eq hL α β τ t) (uz t) + WithLp.toLp 2 (0, 0))
      (Ici (0 : ℝ)) t := fun t ht ↦ by
    obtain ⟨hd, hu'_eq⟩ := hderiv t ht; rw [hfun] at hd
    rw [show (WithLp.toLp 2 (0, 0) : PhaseSpace L) = 0 from rfl, add_zero, ← hu'_eq]; exact hd
  set a : ℝ → ℝ := fun t ↦ graphEtaDerivTraceL hL hτ hgain (uz t)
  set b : ℝ → ℝ := fun t ↦ graphDelayTrace1L hL hτ hgain (uz t)
  have haT : ContinuousOn a (Icc 0 T) :=
    (graphEtaDerivTraceL hL hτ hgain).continuous.comp_continuousOn <|
      huz_cont.mono Icc_subset_Ici_self
  have hbT : ContinuousOn b (Icc 0 T) :=
    (graphDelayTrace1L hL hτ hgain).continuous.comp_continuousOn <|
      huz_cont.mono Icc_subset_Ici_self
  have hdτ_cont : ContinuousOn (derivWithin τ (Ici (0 : ℝ))) (Ici 0) :=
    hτ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  have hufst_sq : ContinuousOn (fun t ↦ ‖(u t).fst‖ ^ 2) (Icc 0 T) :=
    (((phaseFstL L).continuous.comp_continuousOn
      ((continuousOn_kdvLinearMildSol hL hτ hgain u₀).mono Icc_subset_Ici_self)).norm).pow 2
  have heff_bound : ∀ s ∈ Icc (0 : ℝ) T,
      effEnergy α β (τ s) (u s) +
        effTraceGap α β d * (∫ t in Ioo (0 : ℝ) s, (a t ^ 2 + b t ^ 2)) ≤
        effEnergy α β (τ 0) u₀ := fun s hs ↦ by
    have h := classical_effEnergy_trace_bound hL hτ hgain (huz_cont.mono Icc_subset_Ici_self)
      (fun t ht ↦ huz_eq t ht.1) continuousOn_const
      (fun t ht ↦ (hdu_Ici t ht.1).mono Icc_subset_Ici_self) hs
    simp only [inner_zero_right, integral_zero, add_zero] at h
    rwa [show u 0 = u₀ from kdvLinearMildSol_zero hL hτ hgain u₀] at h
  have hkato_bound :
      ∫ t in Ioo (0 : ℝ) T, ‖pairH1DerivL L (graphPairH1L hL hτ hgain (uz t))‖ ^ 2 ≤
        kdvKatoConst α β d (τ 0) L T * ‖u₀‖ ^ 2 := by
    have hmor := classical_morawetz_kato_bound hL hτ hgain hT (huz_cont.mono Icc_subset_Ici_self)
      (fun t ht ↦ huz_eq t ht.1) continuousOn_const
      (fun t ht ↦ (hdu_Ici t ht.1).mono Icc_subset_Ici_self)
    have hF0 : ∫ t in Ioo (0 : ℝ) T, (⟪(0 : PairL2 L).fst, coordMulL2L L (u t).fst.snd⟫_ℝ +
        ⟪(0 : PairL2 L).snd, coordMulL2L L (u t).fst.fst⟫_ℝ) = 0 := by
      have h01 : (0 : PairL2 L).fst = 0 := rfl; have h02 : (0 : PairL2 L).snd = 0 := rfl
      simp [h01, h02]
    have heff_s : ∀ s ∈ Icc (0 : ℝ) T, (1 / 2 : ℝ) * ‖(u s).fst‖ ^ 2 ≤ effEnergy α β (τ 0) u₀ := by
      intro s hs; have h1 := heff_bound s hs
      have htr_nn : 0 ≤ effTraceGap α β d * ∫ t in Ioo (0 : ℝ) s, (a t ^ 2 + b t ^ 2) :=
        mul_nonneg (effTraceGap_pos hgain).le <|
          setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity
      have hdel_nn : 0 ≤ (effGain α β / 2) * τ s * ‖(u s).snd‖ ^ 2 := by
        have := effGain_pos hgain; have := hτ.tau_pos hs.1; positivity
      rw [effEnergy_def] at h1; linarith
    have hend0 : |⟪(u 0).fst.fst, coordMulL2L L (u 0).fst.snd⟫_ℝ| ≤ L * effEnergy α β (τ 0) u₀ :=
      (morawetz_abs_le hL.le (u 0).fst).trans <| by nlinarith [heff_s 0 ⟨le_rfl, hT.le⟩, hL.le]
    have hendT : |⟪(u T).fst.fst, coordMulL2L L (u T).fst.snd⟫_ℝ| ≤ L * effEnergy α β (τ 0) u₀ :=
      (morawetz_abs_le hL.le (u T).fst).trans <| by nlinarith [heff_s T ⟨hT.le, le_rfl⟩, hL.le]
    have hint_kin : (1 / 2 : ℝ) * (∫ t in Ioo (0 : ℝ) T, ‖(u t).fst‖ ^ 2) ≤
        T * effEnergy α β (τ 0) u₀ := by
      rw [← integral_const_mul]
      have hfin : volume (Ioo (0 : ℝ) T) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
      calc ∫ t in Ioo (0 : ℝ) T, (1 / 2 : ℝ) * ‖(u t).fst‖ ^ 2
          ≤ ∫ _ in Ioo (0 : ℝ) T, effEnergy α β (τ 0) u₀ :=
            integral_mono_ae (integrable_Ioo_const_mul _ hufst_sq) (integrableOn_const hfin) <| by
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
              exact heff_s t (Ioo_subset_Icc_self ht)
        _ = T * effEnergy α β (τ 0) u₀ := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
              ENNReal.toReal_ofReal hT.le]
    have htr_le : (∫ t in Ioo (0 : ℝ) T, (a t ^ 2 + b t ^ 2)) ≤
        kdvTraceConst α β d (τ 0) * ‖u₀‖ ^ 2 := by
      have hT_eff := heff_bound T ⟨hT.le, le_rfl⟩
      have hET_nn : 0 ≤ effEnergy α β (τ T) (u T) := by
        rw [effEnergy_def]; have := effGain_pos hgain; have := hτ.tau_pos hT.le; positivity
      rw [kdvTraceConst_def, div_mul_eq_mul_div, le_div_iff₀ (effTraceGap_pos hgain)]
      have h0 := effEnergy_zero_le_norm_sq α β (τ 0) u₀
      have hgap : effTraceGap α β d * (∫ t in Ioo (0 : ℝ) T, (a t ^ 2 + b t ^ 2)) ≤
          effEnergy α β (τ 0) u₀ := by linarith
      nlinarith [mul_comm (∫ t in Ioo (0 : ℝ) T, (a t ^ 2 + b t ^ 2)) (effTraceGap α β d)]
    have hm1 : (2 * L + T) * effEnergy α β (τ 0) u₀ ≤
        (2 * L + T) * (max (1 / 2) (effGain α β * τ 0 / 2) * ‖u₀‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (effEnergy_zero_le_norm_sq α β (τ 0) u₀) (by positivity)
    have hm2 : (α ^ 2 + 1 / 2) * L * (∫ t in Ioo (0 : ℝ) T, (a t ^ 2 + b t ^ 2)) ≤
        (α ^ 2 + 1 / 2) * L * (kdvTraceConst α β d (τ 0) * ‖u₀‖ ^ 2) :=
      mul_le_mul_of_nonneg_left htr_le (by positivity)
    rw [hF0, add_zero] at hmor
    have hKeq : (3 / 2 : ℝ) * (kdvKatoConst α β d (τ 0) L T * ‖u₀‖ ^ 2) =
        (2 * L + T) * (max (1 / 2) (effGain α β * τ 0 / 2) * ‖u₀‖ ^ 2) +
          (α ^ 2 + 1 / 2) * L * (kdvTraceConst α β d (τ 0) * ‖u₀‖ ^ 2) := by
      rw [kdvKatoConst_def]; ring
    dsimp [a, b] at hend0 hendT hint_kin hm2; linarith
  have hkato3 : ‖u₀.fst‖ ^ 2 ≤
      (1 / T) * (∫ t in Ioo (0 : ℝ) T, ‖(u t).fst‖ ^ 2) +
        (2 * α + |β|) * (∫ t in Ioo (0 : ℝ) T, a t ^ 2) +
        |β| * (∫ t in Ioo (0 : ℝ) T, b t ^ 2) := by
    let Q : ℝ → ℝ := fun t ↦ (T - t) * ((1 / 2 : ℝ) * ‖(u t).fst‖ ^ 2)
    let Q' : ℝ → ℝ := fun t ↦
      -(1 / 2 : ℝ) * ‖(u t).fst‖ ^ 2 + (T - t) * (-α * a t ^ 2 + β * a t * b t)
    have hQ'_cont : ContinuousOn Q' (Icc 0 T) :=
      (continuousOn_const.mul hufst_sq).add <| (continuousOn_const.sub continuousOn_id).mul <|
        (continuousOn_const.mul (haT.pow 2)).add ((continuousOn_const.mul haT).mul hbT)
    have hQ_ftc := integral_Ioo_eq_sub_of_hasDerivWithinAt_Icc hT.le Q Q' (fun t ht ↦ by
      have hkin := hasDerivWithinAt_weightedEnergy_of_kdvDelayOp hL hτ hgain Icc_subset_Ici_self ht
        0 (uz t) (huz_eq t ht.1) 0 ((hdu_Ici t ht.1).mono Icc_subset_Ici_self)
      have hkin' : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ‖(u s).fst‖ ^ 2)
          (-α * a t ^ 2 + β * a t * b t) (Icc 0 T) t := by simpa [a, b] using hkin
      have hTt : HasDerivWithinAt (fun s ↦ T - s) (-1) (Icc 0 T) t :=
        ((hasDerivAt_const t T).sub (hasDerivAt_id t)).hasDerivWithinAt.congr_deriv (by ring)
      exact (hTt.mul hkin').congr_deriv (by dsimp [Q']; ring)) hQ'_cont
    have hf : Integrable (fun t ↦ (1 / 2 : ℝ) * ‖(u t).fst‖ ^ 2)
        (volume.restrict (Ioo (0 : ℝ) T)) := integrable_Ioo_const_mul (1 / 2 : ℝ) hufst_sq
    have ha : Integrable (fun t ↦ T * (α + |β| / 2) * a t ^ 2)
        (volume.restrict (Ioo (0 : ℝ) T)) :=
      integrable_Ioo_const_mul (T * (α + |β| / 2)) ((continuous_pow 2).comp_continuousOn haT)
    have hb : Integrable (fun t ↦ T * (|β| / 2) * b t ^ 2)
        (volume.restrict (Ioo (0 : ℝ) T)) :=
      integrable_Ioo_const_mul (T * (|β| / 2)) ((continuous_pow 2).comp_continuousOn hbT)
    let domQ : ℝ → ℝ := fun t ↦
      (1 / 2 : ℝ) * ‖(u t).fst‖ ^ 2 + T * (α + |β| / 2) * a t ^ 2 + T * (|β| / 2) * b t ^ 2
    have hfa : Integrable (fun t ↦ (1 / 2 : ℝ) * ‖(u t).fst‖ ^ 2 + T * (α + |β| / 2) * a t ^ 2)
        (volume.restrict (Ioo (0 : ℝ) T)) := hf.add ha
    have hint_le : ∫ t in Ioo (0 : ℝ) T, -Q' t ≤ ∫ t in Ioo (0 : ℝ) T, domQ t := by
      refine integral_mono_ae (integrable_Ioo_of_cont (by simpa using hQ'_cont.neg))
        (hfa.add hb) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have h1 : α * a t ^ 2 - β * a t * b t ≤ (α + |β| / 2) * a t ^ 2 + (|β| / 2) * b t ^ 2 := by
        have hab : -(β * a t * b t) ≤ |β| * |a t| * |b t| := by
          simpa [abs_mul] using neg_le_abs (β * a t * b t)
        have hsq : 2 * |a t| * |b t| ≤ a t ^ 2 + b t ^ 2 := by
          nlinarith [sq_nonneg (|a t| - |b t|), sq_abs (a t), sq_abs (b t)]
        nlinarith [abs_nonneg β]
      have hnn : 0 ≤ (α + |β| / 2) * a t ^ 2 + (|β| / 2) * b t ^ 2 := by
        have := hgain.alpha_pos; positivity
      have hmul : (T - t) * (α * a t ^ 2 - β * a t * b t) ≤
          T * ((α + |β| / 2) * a t ^ 2 + (|β| / 2) * b t ^ 2) :=
        (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht.2.le)).trans
          (mul_le_mul_of_nonneg_right (by linarith [ht.1]) hnn)
      dsimp [Q', domQ]; linarith
    have hLHS : ∫ t in Ioo (0 : ℝ) T, -Q' t = (T / 2) * ‖u₀.fst‖ ^ 2 := by
      rw [integral_neg, hQ_ftc]; dsimp [Q]
      rw [show u 0 = u₀ from kdvLinearMildSol_zero hL hτ hgain u₀]; ring
    have hRHS : ∫ t in Ioo (0 : ℝ) T, domQ t =
        (1 / 2 : ℝ) * (∫ t in Ioo (0 : ℝ) T, ‖(u t).fst‖ ^ 2) +
          T * (α + |β| / 2) * (∫ t in Ioo (0 : ℝ) T, a t ^ 2) +
          T * (|β| / 2) * (∫ t in Ioo (0 : ℝ) T, b t ^ 2) := by
      change ∫ t in Ioo (0 : ℝ) T, ((1 / 2 : ℝ) * ‖(u t).fst‖ ^ 2 +
        T * (α + |β| / 2) * a t ^ 2 + T * (|β| / 2) * b t ^ 2) = _
      rw [integral_add hfa hb, integral_add hf ha, integral_const_mul, integral_const_mul,
        integral_const_mul]
    have hmul_T : T * ((1 / T) * (∫ t in Ioo (0 : ℝ) T, ‖(u t).fst‖ ^ 2) +
          (2 * α + |β|) * (∫ t in Ioo (0 : ℝ) T, a t ^ 2) +
          |β| * (∫ t in Ioo (0 : ℝ) T, b t ^ 2)) =
        (∫ t in Ioo (0 : ℝ) T, ‖(u t).fst‖ ^ 2) +
          2 * (T * (α + |β| / 2) * (∫ t in Ioo (0 : ℝ) T, a t ^ 2)) +
          2 * (T * (|β| / 2) * (∫ t in Ioo (0 : ℝ) T, b t ^ 2)) := by field_simp [hT.ne']
    have hle_T : T * ‖u₀.fst‖ ^ 2 ≤
        (∫ t in Ioo (0 : ℝ) T, ‖(u t).fst‖ ^ 2) +
          2 * (T * (α + |β| / 2) * (∫ t in Ioo (0 : ℝ) T, a t ^ 2)) +
          2 * (T * (|β| / 2) * (∫ t in Ioo (0 : ℝ) T, b t ^ 2)) := by linarith
    exact le_of_mul_le_mul_left (hle_T.trans_eq hmul_T.symm) hT
  have hkato4 : τ 0 * ‖u₀.snd‖ ^ 2 ≤
      τ T * ‖(u T).snd‖ ^ 2 +
        ∫ t in Ioo (0 : ℝ) T, (1 - derivWithin τ (Ici (0 : ℝ)) t) * b t ^ 2 := by
    let R : ℝ → ℝ := fun t ↦ τ t * ‖(u t).snd‖ ^ 2
    let R' : ℝ → ℝ := fun t ↦ a t ^ 2 - (1 - derivWithin τ (Ici (0 : ℝ)) t) * b t ^ 2
    have hR'_cont : ContinuousOn R' (Icc 0 T) :=
      (haT.pow 2).sub <|
        (continuousOn_const.sub (hdτ_cont.mono Icc_subset_Ici_self)).mul (hbT.pow 2)
    have hR_ftc := integral_Ioo_eq_sub_of_hasDerivWithinAt_Icc hT.le R R' (fun t ht ↦ by
      have h0 := hasDerivWithinAt_weightedEnergy_of_kdvDelayOp hL hτ hgain Icc_subset_Ici_self ht
        0 (uz t) (huz_eq t ht.1) 0 ((hdu_Ici t ht.1).mono Icc_subset_Ici_self)
      have h2 := hasDerivWithinAt_weightedEnergy_of_kdvDelayOp hL hτ hgain Icc_subset_Ici_self ht
        2 (uz t) (huz_eq t ht.1) 0 ((hdu_Ici t ht.1).mono Icc_subset_Ici_self)
      exact ((h2.sub h0).congr (fun s _ ↦ by dsimp [R]; ring) (by dsimp [R]; ring)).congr_deriv
        (by simp only [inner_zero_right, add_zero]; dsimp [R', a, b]; ring)) hR'_cont
    have hint_wb : Integrable (fun t ↦ (1 - derivWithin τ (Ici (0 : ℝ)) t) * b t ^ 2)
        (volume.restrict (Ioo (0 : ℝ) T)) :=
      integrable_Ioo_of_cont
        ((continuousOn_const.sub (hdτ_cont.mono Icc_subset_Ici_self)).mul (hbT.pow 2))
    have hmono := integral_mono_ae hint_wb.neg (integrable_Ioo_of_cont hR'_cont) <|
      Eventually.of_forall fun t ↦ by dsimp [R']; nlinarith [sq_nonneg (a t)]
    rw [Pi.neg_def, integral_neg, hR_ftc] at hmono; dsimp [R, b] at hmono
    rw [show u 0 = u₀ from kdvLinearMildSol_zero hL hτ hgain u₀] at hmono; linarith
  exact ⟨uz, huz_cont, huz_eq, heff_bound, hkato_bound, hkato3, hkato4⟩

/-! ### Section 2: Continuous Linear Bourgain and Trace Extension Operators -/

private def compContMapL {K X Y : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Lmap : X →L[ℝ] Y) : C(K, X) →L[ℝ] C(K, Y) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun t ↦ Lmap (f t), Lmap.continuous.comp f.continuous⟩
      map_add' := fun f g ↦ ContinuousMap.ext fun t ↦ map_add Lmap (f t) (g t)
      map_smul' := fun c f ↦ ContinuousMap.ext fun t ↦ map_smul Lmap c (f t) }
    ‖Lmap‖ fun f ↦ (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦
      (Lmap.le_opNorm (f t)).trans <|
        mul_le_mul_of_nonneg_left (f.norm_coe_le_norm t) (norm_nonneg _)

private def kdvLinearMildContL {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T) :
    PhaseSpace L →L[ℝ] C(Icc (0 : ℝ) T, PhaseSpace L) :=
  let hW := exists_isKatoEvolutionFamily_kdvEvolutionFamily hL hτ hgain hT
  let hWf := hW.choose_spec.choose_spec
  let B : ℝ := hW.choose * Real.exp (|hW.choose_spec.choose| * T)
  LinearMap.mkContinuous
    { toFun := fun u₀ ↦ ⟨fun t ↦ kdvLinearMildSol hL hτ hgain u₀ t.1,
        (continuousOn_kdvLinearMildSol hL hτ hgain u₀).mono Icc_subset_Ici_self
          |>.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
      map_add' := fun u v ↦ ContinuousMap.ext fun t ↦ by
        simp only [ContinuousMap.add_apply, ContinuousMap.coe_mk, kdvLinearMildSol_def, map_add]
      map_smul' := fun c u ↦ ContinuousMap.ext fun t ↦ by
        simp only [RingHom.id_apply, ContinuousMap.smul_apply, ContinuousMap.coe_mk,
          kdvLinearMildSol_def, map_smul] }
    B fun u₀ ↦ (ContinuousMap.norm_le _
      (mul_nonneg (mul_nonneg (zero_le_one.trans hWf.one_le_const) (Real.exp_nonneg _))
        (norm_nonneg u₀))).mpr fun t ↦ by
      change ‖kdvLinearMildSol hL hτ hgain u₀ t.1‖ ≤ B * ‖u₀‖
      rw [kdvLinearMildSol_def]
      exact (ContinuousLinearMap.le_opNorm _ _).trans <|
        mul_le_mul_of_nonneg_right (hWf.norm_le_exp_abs le_rfl t.2.1 t.2.2) (norm_nonneg u₀)

/-- Continuous linear map `u₀ ↦ (t ↦ (kdvLinearMildSol hL hτ hgain u₀ t).snd)` from `PhaseSpace L`
into `C([0, T], L²(0, 1))` (`0 < T`). -/
def kdvLinearDelayContL {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T) :
    PhaseSpace L →L[ℝ] C(Icc (0 : ℝ) T, DelayL2) :=
  (compContMapL (phaseSndL L)).comp (kdvLinearMildContL hL hτ hgain hT)

@[simp]
theorem kdvLinearDelayContL_apply {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (t : Icc (0 : ℝ) T) :
    kdvLinearDelayContL hL hτ hgain hT u₀ t = (kdvLinearMildSol hL hτ hgain u₀ t.1).snd := by rfl

private def kdvLinearContPartL {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T) :
    PhaseSpace L →L[ℝ] C(Icc (0 : ℝ) T, PairL2 L) :=
  (compContMapL (phaseFstL L)).comp (kdvLinearMildContL hL hτ hgain hT)

private noncomputable def classicalGraphCurve {L M d α β : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    (x : kdvDelayDomain hL α β) :
    ℝ → LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0) :=
  (classical_kato_estimates hL hτ hgain zero_lt_one x.2).choose

private lemma classicalGraphCurve_spec {L M d α β : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    (x : kdvDelayDomain hL α β) :
    ContinuousOn (classicalGraphCurve hL hτ hgain x) (Ici 0) ∧
      ∀ t ≥ (0 : ℝ), LinearEvolution.graphInclL _ (classicalGraphCurve hL hτ hgain x t) =
        kdvLinearMildSol hL hτ hgain x.1 t :=
  ⟨(classical_kato_estimates hL hτ hgain zero_lt_one x.2).choose_spec.1,
    (classical_kato_estimates hL hτ hgain zero_lt_one x.2).choose_spec.2.1⟩

private lemma classicalGraphCurve_eq_of_incl {L M d α β : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    (x : kdvDelayDomain hL α β)
    {uz : ℝ → LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)}
    (huz : ∀ t ≥ (0 : ℝ), LinearEvolution.graphInclL _ (uz t) = kdvLinearMildSol hL hτ hgain x.1 t)
    {t : ℝ} (ht : 0 ≤ t) : classicalGraphCurve hL hτ hgain x t = uz t :=
  LinearEvolution.graphInclL_injective _ <|
    ((classicalGraphCurve_spec hL hτ hgain x).2 t ht).trans (huz t ht).symm

private lemma memLp_classicalGraphCurve_comp {L M d α β : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (T : ℝ)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Lmap : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0) →L[ℝ] Y)
    (x : kdvDelayDomain hL α β) :
    MemLp (fun t ↦ Lmap (classicalGraphCurve hL hτ hgain x t)) 2 (volume.restrict (Ioo 0 T)) :=
  ((Lmap.continuous.comp_continuousOn <|
    (classicalGraphCurve_spec hL hτ hgain x).1.mono Icc_subset_Ici_self
    ).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2)

private lemma domainH1Part_compat {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (x : kdvDelayDomain hL α β) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∃ ht : t ∈ Icc (0 : ℝ) T,
        pairH1ValueL L (((memLp_classicalGraphCurve_comp hL hτ hgain T
          (graphPairH1L hL hτ hgain) x).toLp _) t) =
          kdvLinearContPartL hL hτ hgain hT x.1 ⟨t, ht⟩ := by
  filter_upwards [(memLp_classicalGraphCurve_comp hL hτ hgain T
    (graphPairH1L hL hτ hgain) x).coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t ht hmem
  refine ⟨Ioo_subset_Icc_self hmem, ?_⟩
  rw [ht, pairH1ValueL_graphPairH1L, (classicalGraphCurve_spec hL hτ hgain x).2 t hmem.1.le]; rfl

private def domainBourgainVal {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (x : kdvDelayDomain hL α β) : BourgainSpace L T :=
  { contPart := kdvLinearContPartL hL hτ hgain hT x.1
    h1Part := (memLp_classicalGraphCurve_comp hL hτ hgain T (graphPairH1L hL hτ hgain) x).toLp _
    compat := domainH1Part_compat hL hτ hgain hT x }

private lemma domainBourgainL_norm_le {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (x : kdvDelayDomain hL α β) :
    ‖domainBourgainVal hL hτ hgain hT x‖ ≤
      (‖kdvLinearContPartL hL hτ hgain hT‖ + Real.sqrt (kdvKatoConst α β d (τ 0) L T)) * ‖x‖ := by
  rw [BourgainSpace.norm_eq, BourgainSpace.derivPart_def]
  have hx : ‖x.1‖ = ‖x‖ := rfl
  have hc : ‖kdvLinearContPartL hL hτ hgain hT x.1‖ ≤ ‖kdvLinearContPartL hL hτ hgain hT‖ * ‖x‖ :=
    hx ▸ ContinuousLinearMap.le_opNorm _ x.1
  obtain ⟨uz, _, huz_eq, _, hkato, _, _⟩ := classical_kato_estimates hL hτ hgain hT x.2
  have hderiv_sq : ‖(pairH1DerivL L).compLpL 2 (volume.restrict (Ioo 0 T))
      (domainBourgainVal hL hτ hgain hT x).h1Part‖ ^ 2 ≤
        (Real.sqrt (kdvKatoConst α β d (τ 0) L T) * ‖x‖) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, mul_pow, Real.sq_sqrt (kdvKatoConst_pos hL hT hgain).le]
    have hcongr : ∫ t in Ioo 0 T,
        ‖((pairH1DerivL L).compLpL 2 (volume.restrict (Ioo 0 T))
          (domainBourgainVal hL hτ hgain hT x).h1Part) t‖ ^ 2 =
        ∫ t in Ioo 0 T, ‖pairH1DerivL L (graphPairH1L hL hτ hgain (uz t))‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [ContinuousLinearMap.coeFn_compLpL (pairH1DerivL L)
          (domainBourgainVal hL hτ hgain hT x).h1Part,
        (memLp_classicalGraphCurve_comp hL hτ hgain T (graphPairH1L hL hτ hgain) x).coeFn_toLp,
        ae_restrict_mem measurableSet_Ioo] with t h1 h2 hmem
      rw [h1]
      change ‖pairH1DerivL L (((memLp_classicalGraphCurve_comp _ _ _ _ _ x).toLp _) t)‖ ^ 2 = _
      rw [h2, classicalGraphCurve_eq_of_incl hL hτ hgain x huz_eq hmem.1.le]
    rw [hcongr, ← hx]; exact hkato
  have hd := le_of_sq_le_sq hderiv_sq (by positivity)
  change ‖kdvLinearContPartL hL hτ hgain hT x.1‖ + _ ≤ _; linarith

private def domainBourgainL {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T) :
    kdvDelayDomain hL α β →L[ℝ] BourgainSpace L T :=
  LinearMap.mkContinuous
    { toFun := domainBourgainVal hL hτ hgain hT
      map_add' := fun x y ↦ BourgainSpace.ext_contPart (map_add _ x.1 y.1)
      map_smul' := fun c x ↦ BourgainSpace.ext_contPart (map_smul _ c x.1) }
    (‖kdvLinearContPartL hL hτ hgain hT‖ + Real.sqrt (kdvKatoConst α β d (τ 0) L T))
    (domainBourgainL_norm_le hL hτ hgain hT)

private lemma domainTraceL_norm_le {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (trL : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0) →L[ℝ] ℝ)
    (htr_le : ∀ z, (trL z) ^ 2 ≤
      (graphEtaDerivTraceL hL hτ hgain z) ^ 2 + (graphDelayTrace1L hL hτ hgain z) ^ 2)
    (x : kdvDelayDomain hL α β) :
    ‖(memLp_classicalGraphCurve_comp hL hτ hgain T trL x).toLp _‖ ≤
      Real.sqrt (kdvTraceConst α β d (τ 0)) * ‖x‖ := by
  obtain ⟨uz, huz_cont, huz_eq, heff, _, _, _⟩ := classical_kato_estimates hL hτ hgain hT x.2
  refine le_of_sq_le_sq ?_ (by positivity)
  let hm := memLp_classicalGraphCurve_comp hL hτ hgain T trL x
  change ‖hm.toLp _‖ ^ 2 ≤ _
  rw [← Lp.integral_norm_sq_eq_norm_sq, mul_pow, Real.sq_sqrt (kdvTraceConst_pos hgain).le]
  have hcongr : ∫ t in Ioo 0 T, ‖(hm.toLp _) t‖ ^ 2 = ∫ t in Ioo 0 T, (trL (uz t)) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [ht, classicalGraphCurve_eq_of_incl hL hτ hgain x huz_eq hmem.1.le, Real.norm_eq_abs, sq_abs]
  rw [hcongr]
  have huzT : ContinuousOn uz (Icc 0 T) := huz_cont.mono Icc_subset_Ici_self
  have htr_i := integrable_Ioo_of_cont ((trL.continuous.comp_continuousOn huzT).pow 2)
  have hab_i := integrable_Ioo_of_cont
    ((((graphEtaDerivTraceL hL hτ hgain).continuous.comp_continuousOn huzT).pow 2).add
      (((graphDelayTrace1L hL hτ hgain).continuous.comp_continuousOn huzT).pow 2))
  have hle_ab := integral_mono_ae htr_i hab_i (Eventually.of_forall fun t ↦ htr_le (uz t))
  have hT_eff := heff T ⟨hT.le, le_rfl⟩
  have hET_nn : 0 ≤ effEnergy α β (τ T) (kdvLinearMildSol hL hτ hgain x.1 T) := by
    rw [effEnergy_def]; have := effGain_pos hgain; have := hτ.tau_pos hT.le; positivity
  have hgap := effTraceGap_pos hgain
  have hmul : effTraceGap α β d * (∫ t in Ioo 0 T, (trL (uz t)) ^ 2) ≤
      max (1 / 2) (effGain α β * τ 0 / 2) * ‖x‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hle_ab hgap.le).trans
      ((by linarith : effTraceGap α β d * (∫ t in Ioo 0 T,
        ((graphEtaDerivTraceL hL hτ hgain (uz t)) ^ 2 +
          (graphDelayTrace1L hL hτ hgain (uz t)) ^ 2)) ≤ effEnergy α β (τ 0) x.1).trans
        (effEnergy_zero_le_norm_sq α β (τ 0) x.1))
  rw [kdvTraceConst_def, div_mul_eq_mul_div, le_div_iff₀ hgap]; linarith

private def domainTraceL {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (trL : LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0) →L[ℝ] ℝ)
    (htr_le : ∀ z, (trL z) ^ 2 ≤
      (graphEtaDerivTraceL hL hτ hgain z) ^ 2 + (graphDelayTrace1L hL hτ hgain z) ^ 2) :
    kdvDelayDomain hL α β →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (memLp_classicalGraphCurve_comp hL hτ hgain T trL x).toLp _
      map_add' := fun x y ↦ by
        apply Lp.ext
        filter_upwards [(memLp_classicalGraphCurve_comp hL hτ hgain T trL (x + y)).coeFn_toLp,
          Lp.coeFn_add ((memLp_classicalGraphCurve_comp hL hτ hgain T trL x).toLp _)
            ((memLp_classicalGraphCurve_comp hL hτ hgain T trL y).toLp _),
          (memLp_classicalGraphCurve_comp hL hτ hgain T trL x).coeFn_toLp,
          (memLp_classicalGraphCurve_comp hL hτ hgain T trL y).coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with t hxy hadd hx hy hmem
        have hsum : classicalGraphCurve hL hτ hgain (x + y) t =
            classicalGraphCurve hL hτ hgain x t + classicalGraphCurve hL hτ hgain y t := by
          apply LinearEvolution.graphInclL_injective
          rw [(classicalGraphCurve_spec hL hτ hgain (x + y)).2 t hmem.1.le, map_add,
            (classicalGraphCurve_spec hL hτ hgain x).2 t hmem.1.le,
            (classicalGraphCurve_spec hL hτ hgain y).2 t hmem.1.le]
          simp [kdvLinearMildSol_def, map_add]
        rw [hxy, hadd, Pi.add_apply, hx, hy, hsum, map_add]
      map_smul' := fun c x ↦ by
        apply Lp.ext
        filter_upwards [(memLp_classicalGraphCurve_comp hL hτ hgain T trL (c • x)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_classicalGraphCurve_comp hL hτ hgain T trL x).toLp _),
          (memLp_classicalGraphCurve_comp hL hτ hgain T trL x).coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with t hcx hsm hx hmem
        have hsc : classicalGraphCurve hL hτ hgain (c • x) t =
            c • classicalGraphCurve hL hτ hgain x t := by
          apply LinearEvolution.graphInclL_injective
          rw [(classicalGraphCurve_spec hL hτ hgain (c • x)).2 t hmem.1.le, map_smul,
            (classicalGraphCurve_spec hL hτ hgain x).2 t hmem.1.le]
          simp [kdvLinearMildSol_def, map_smul]
        rw [RingHom.id_apply, hcx, hsm, Pi.smul_apply, hx, hsc, map_smul] }
    (Real.sqrt (kdvTraceConst α β d (τ 0)))
    (domainTraceL_norm_le hL hτ hgain hT trL htr_le)

private lemma denseRange_kdvDelayDomain_subtypeL {L : ℝ} (hL : 0 < L) (α β : ℝ) :
    DenseRange (kdvDelayDomain hL α β).subtypeL := by
  rw [DenseRange, Submodule.coe_subtypeL, Submodule.coe_subtype, Subtype.range_val]
  exact dense_kdvDelayDomain hL α β

private lemma isUniformInducing_kdvDelayDomain_subtypeL {L : ℝ} (hL : 0 < L) (α β : ℝ) :
    IsUniformInducing (kdvDelayDomain hL α β).subtypeL := isometry_subtype_coe.isUniformInducing

/-- Continuous linear Bourgain-space solution operator `PhaseSpace L →L[ℝ] BourgainSpace L T`
(`0 < T`) for the homogeneous linear KdV--KdV delay system (`\label{pr:Kato}`). -/
def kdvLinearBourgainL {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T) :
    PhaseSpace L →L[ℝ] BourgainSpace L T :=
  have : Fact (0 < T) := ⟨hT⟩
  (domainBourgainL hL hτ hgain hT).extend (kdvDelayDomain hL α β).subtypeL

/-- Continuous linear right-endpoint trace operator `u₀ ↦ η_x(·, L) ∈ L²(0, T)` on `PhaseSpace L`.
-/
def kdvLinearTraceEtaXL {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T) :
    PhaseSpace L →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
  (domainTraceL hL hτ hgain hT (graphEtaDerivTraceL hL hτ hgain) fun z ↦ by
    linarith [sq_nonneg (graphDelayTrace1L hL hτ hgain z)]).extend
      (kdvDelayDomain hL α β).subtypeL

/-- Continuous linear delayed boundary trace operator `u₀ ↦ z(·, 1) ∈ L²(0, T)` on `PhaseSpace L`.
-/
def kdvLinearTraceZ1L {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T) :
    PhaseSpace L →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
  (domainTraceL hL hτ hgain hT (graphDelayTrace1L hL hτ hgain) fun z ↦ by
    linarith [sq_nonneg (graphEtaDerivTraceL hL hτ hgain z)]).extend
      (kdvDelayDomain hL α β).subtypeL

/-- For every `u₀ : PhaseSpace L` and `t ∈ [0, T]`, `contPart` of `kdvLinearBourgainL ... u₀`
equals `(kdvLinearMildSol hL hτ hgain u₀ t).fst`. -/
@[simp]
theorem kdvLinearBourgainL_contPart_apply {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (t : Icc (0 : ℝ) T) :
    (kdvLinearBourgainL hL hτ hgain hT u₀).contPart t =
      (kdvLinearMildSol hL hτ hgain u₀ t.1).fst := by
  have : Fact (0 < T) := ⟨hT⟩
  have hcont : Continuous
      fun u : PhaseSpace L ↦ (kdvLinearBourgainL hL hτ hgain hT u).contPart := by
    simp_rw [← bourgainContPartL_apply]
    exact ((bourgainContPartL L T).comp (kdvLinearBourgainL hL hτ hgain hT)).continuous
  have hEq : (kdvLinearBourgainL hL hτ hgain hT u₀).contPart =
      kdvLinearContPartL hL hτ hgain hT u₀ := by
    refine (denseRange_kdvDelayDomain_subtypeL hL α β).induction_on u₀
      (isClosed_eq hcont (kdvLinearContPartL hL hτ hgain hT).continuous) fun x ↦ ?_
    unfold kdvLinearBourgainL
    rw [ContinuousLinearMap.extend_eq _ (denseRange_kdvDelayDomain_subtypeL hL α β)
      (isUniformInducing_kdvDelayDomain_subtypeL hL α β)]; rfl
  exact congrArg (fun f : C(Icc (0 : ℝ) T, PairL2 L) ↦ f t) hEq

/-- Classical Sobolev and boundary-trace compatibility on `kdvDelayDomain hL α β`. -/
theorem kdvLinearOperators_ae_of_domain {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    {u₀ : PhaseSpace L} (hu₀ : u₀ ∈ kdvDelayDomain hL α β)
    {uz : ℝ → LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)}
    (huz : ∀ t ∈ Icc (0 : ℝ) T,
      LinearEvolution.graphInclL _ (uz t) = kdvLinearMildSol hL hτ hgain u₀ t) :
    ((kdvLinearBourgainL hL hτ hgain hT u₀).h1Part : ℝ → PairH1 L) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) T)] (fun t ↦ graphPairH1L hL hτ hgain (uz t)) ∧
      (kdvLinearTraceEtaXL hL hτ hgain hT u₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
        (fun t ↦ graphEtaDerivTraceL hL hτ hgain (uz t)) ∧
      (kdvLinearTraceZ1L hL hτ hgain hT u₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
        (fun t ↦ graphDelayTrace1L hL hτ hgain (uz t)) := by
  have : Fact (0 < T) := ⟨hT⟩
  let x : kdvDelayDomain hL α β := ⟨u₀, hu₀⟩
  have hx_eq : (kdvDelayDomain hL α β).subtypeL x = u₀ := rfl
  have hb : kdvLinearBourgainL hL hτ hgain hT u₀ = domainBourgainL hL hτ hgain hT x := by
    rw [← hx_eq]; exact ContinuousLinearMap.extend_eq _ (denseRange_kdvDelayDomain_subtypeL hL α β)
      (isUniformInducing_kdvDelayDomain_subtypeL hL α β) x
  have he : kdvLinearTraceEtaXL hL hτ hgain hT u₀ =
      domainTraceL hL hτ hgain hT (graphEtaDerivTraceL hL hτ hgain)
        (fun z ↦ by linarith [sq_nonneg (graphDelayTrace1L hL hτ hgain z)]) x := by
    rw [← hx_eq]; exact ContinuousLinearMap.extend_eq _ (denseRange_kdvDelayDomain_subtypeL hL α β)
      (isUniformInducing_kdvDelayDomain_subtypeL hL α β) x
  have hz : kdvLinearTraceZ1L hL hτ hgain hT u₀ =
      domainTraceL hL hτ hgain hT (graphDelayTrace1L hL hτ hgain)
        (fun z ↦ by linarith [sq_nonneg (graphEtaDerivTraceL hL hτ hgain z)]) x := by
    rw [← hx_eq]; exact ContinuousLinearMap.extend_eq _ (denseRange_kdvDelayDomain_subtypeL hL α β)
      (isUniformInducing_kdvDelayDomain_subtypeL hL α β) x
  have huz_cl : ∀ t ∈ Ioo (0 : ℝ) T, classicalGraphCurve hL hτ hgain x t = uz t := fun t ht ↦
    LinearEvolution.graphInclL_injective _ <|
      ((classicalGraphCurve_spec hL hτ hgain x).2 t ht.1.le).trans
        (huz t (Ioo_subset_Icc_self ht)).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hb]; dsimp [domainBourgainL, domainBourgainVal]
    filter_upwards [(memLp_classicalGraphCurve_comp hL hτ hgain T
      (graphPairH1L hL hτ hgain) x).coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [ht, huz_cl t hmem]
  · rw [he]; dsimp [domainTraceL]
    filter_upwards [(memLp_classicalGraphCurve_comp hL hτ hgain T
      (graphEtaDerivTraceL hL hτ hgain) x).coeFn_toLp,
      ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [ht, huz_cl t hmem]
  · rw [hz]; dsimp [domainTraceL]
    filter_upwards [(memLp_classicalGraphCurve_comp hL hτ hgain T
      (graphDelayTrace1L hL hτ hgain) x).coeFn_toLp,
      ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [ht, huz_cl t hmem]

/-- For every `u₀ : PhaseSpace L`, `h1Part t` of `kdvLinearBourgainL ... u₀` belongs almost
everywhere on `(0, T)` to `[H₀¹(0, L)]²`. -/
theorem kdvLinearBourgainL_h1Part_mem_h01 {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ((kdvLinearBourgainL hL hτ hgain hT u₀).h1Part t).fst ∈ SpatialH01Submodule L ∧
        ((kdvLinearBourgainL hL hτ hgain hT u₀).h1Part t).snd ∈ SpatialH01Submodule L := by
  let μT := volume.restrict (Ioo (0 : ℝ) T)
  let trPairL : PairH1 L →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
    ((TauCeti.W1p.intervalTraceL hL).prodMap (TauCeti.W1p.intervalTraceL hL)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialH1 L) (SpatialH1 L)).toContinuousLinearMap
  have hcont_tr : Continuous fun u : PhaseSpace L ↦
      trPairL.compLpL 2 μT (kdvLinearBourgainL hL hτ hgain hT u).h1Part := by
    simp_rw [← bourgainH1PartL_apply hT.le]
    exact (((trPairL.compLpL 2 μT).comp
      ((bourgainH1PartL hT.le).comp (kdvLinearBourgainL hL hτ hgain hT)))).continuous
  have hvanish : trPairL.compLpL 2 μT (kdvLinearBourgainL hL hτ hgain hT u₀).h1Part = 0 := by
    refine (denseRange_kdvDelayDomain_subtypeL hL α β).induction_on u₀
      (isClosed_eq hcont_tr continuous_const) fun x ↦ ?_
    simp only [Submodule.subtypeL_apply]
    obtain ⟨hae, _, _⟩ := kdvLinearOperators_ae_of_domain hL hτ hgain hT x.2
      (uz := classicalGraphCurve hL hτ hgain x)
      (fun t ht ↦ (classicalGraphCurve_spec hL hτ hgain x).2 t ht.1)
    apply Lp.ext
    filter_upwards [ContinuousLinearMap.coeFn_compLpL trPairL
      (kdvLinearBourgainL hL hτ hgain hT x.1).h1Part, hae,
      Lp.coeFn_zero ((ℝ × ℝ) × (ℝ × ℝ)) 2 μT] with t hcomp hpt hz
    rw [hcomp, hpt, hz, Pi.zero_apply]
    obtain ⟨h0η, h0ω, _, _, _⟩ :=
      graphLift_boundary_conditions hL hτ hgain (classicalGraphCurve hL hτ hgain x t)
    change (TauCeti.W1p.intervalTraceL hL (graphPairH1L hL hτ hgain _).fst,
      TauCeti.W1p.intervalTraceL hL (graphPairH1L hL hτ hgain _).snd) = (0, 0)
    rw [graphPairH1L_fst, graphPairH1L_snd]
    exact Prod.ext
      ((TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hL _).mp h0η)
      ((TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hL _).mp h0ω)
  have hae0 : (trPairL.compLpL 2 μT (kdvLinearBourgainL hL hτ hgain hT u₀).h1Part :
      ℝ → (ℝ × ℝ) × (ℝ × ℝ)) =ᵐ[μT] 0 :=
    hvanish ▸ Lp.coeFn_zero ((ℝ × ℝ) × (ℝ × ℝ)) 2 μT
  filter_upwards [ContinuousLinearMap.coeFn_compLpL trPairL
    (kdvLinearBourgainL hL hτ hgain hT u₀).h1Part, hae0] with t hcomp hz
  rw [hcomp, Pi.zero_apply] at hz
  exact ⟨(TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hL _).mpr
      (congrArg Prod.fst hz),
    (TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hL _).mpr
      (congrArg Prod.snd hz)⟩

private lemma norm_sq_kdvLinearTraces_of_domain {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    {u₀ : PhaseSpace L} (hu₀ : u₀ ∈ kdvDelayDomain hL α β)
    {uz : ℝ → LinearEvolution.GraphSpace (kdvDelayOpFamily hL α β τ 0)}
    (huz_cont : ContinuousOn uz (Ici (0 : ℝ)))
    (huz : ∀ t ≥ (0 : ℝ), LinearEvolution.graphInclL _ (uz t) = kdvLinearMildSol hL hτ hgain u₀ t) :
    ‖kdvLinearTraceEtaXL hL hτ hgain hT u₀‖ ^ 2 =
        (∫ t in Ioo (0 : ℝ) T, (graphEtaDerivTraceL hL hτ hgain (uz t)) ^ 2) ∧
      ‖kdvLinearTraceZ1L hL hτ hgain hT u₀‖ ^ 2 =
        (∫ t in Ioo (0 : ℝ) T, (graphDelayTrace1L hL hτ hgain (uz t)) ^ 2) ∧
      ‖kdvLinearTraceEtaXL hL hτ hgain hT u₀‖ ^ 2 + ‖kdvLinearTraceZ1L hL hτ hgain hT u₀‖ ^ 2 =
        ∫ t in Ioo (0 : ℝ) T,
          ((graphEtaDerivTraceL hL hτ hgain (uz t)) ^ 2 +
            (graphDelayTrace1L hL hτ hgain (uz t)) ^ 2) := by
  obtain ⟨_, hae_eta, hae_z1⟩ :=
    kdvLinearOperators_ae_of_domain hL hτ hgain hT hu₀ (fun t ht ↦ huz t ht.1)
  have h1 : ‖kdvLinearTraceEtaXL hL hτ hgain hT u₀‖ ^ 2 =
      ∫ t in Ioo (0 : ℝ) T, (graphEtaDerivTraceL hL hτ hgain (uz t)) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
    filter_upwards [hae_eta] with t ht; rw [ht, Real.norm_eq_abs, sq_abs]
  have h2 : ‖kdvLinearTraceZ1L hL hτ hgain hT u₀‖ ^ 2 =
      ∫ t in Ioo (0 : ℝ) T, (graphDelayTrace1L hL hτ hgain (uz t)) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
    filter_upwards [hae_z1] with t ht; rw [ht, Real.norm_eq_abs, sq_abs]
  have huzT : ContinuousOn uz (Icc 0 T) := huz_cont.mono Icc_subset_Ici_self
  have ha_int : Integrable (fun t ↦ (graphEtaDerivTraceL hL hτ hgain (uz t)) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) T)) :=
    integrable_Ioo_of_cont
      (((graphEtaDerivTraceL hL hτ hgain).continuous.comp_continuousOn huzT).pow 2)
  have hb_int : Integrable (fun t ↦ (graphDelayTrace1L hL hτ hgain (uz t)) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) T)) :=
    integrable_Ioo_of_cont
      (((graphDelayTrace1L hL hτ hgain).continuous.comp_continuousOn huzT).pow 2)
  exact ⟨h1, h2, by rw [h1, h2, ← integral_add ha_int hb_int]⟩

/-! ### Section 3: Proposition 2.4 (`\label{pr:Kato}`) Linear A Priori & Observability Bounds -/

/-- **Proposition 2.4(1) (Repaired `\label{eq:Kato1}`)**: energy bounds on `[0, T]`. -/
theorem kdv_kato_energy_le {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    (u₀ : PhaseSpace L) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (‖(kdvLinearMildSol hL hτ hgain u₀ t).fst‖ ^ 2 +
        |β| * τ t * ‖(kdvLinearMildSol hL hτ hgain u₀ t).snd‖ ^ 2 ≤
      ‖u₀.fst‖ ^ 2 + |β| * τ 0 * ‖u₀.snd‖ ^ 2) ∧
    (‖(kdvLinearMildSol hL hτ hgain u₀ t).fst‖ ^ 2 +
        |β| * τ 0 * ‖(kdvLinearMildSol hL hτ hgain u₀ t).snd‖ ^ 2 ≤
      ‖u₀.fst‖ ^ 2 + |β| * τ 0 * ‖u₀.snd‖ ^ 2) := by
  have hanti := antitoneOn_totalEnergy_kdvLinearMildSol hL hτ hgain u₀
    (le_rfl : (0 : ℝ) ∈ Ici (0 : ℝ)) (mem_Ici.mpr ht.1) ht.1
  dsimp only at hanti; rw [kdvLinearMildSol_zero, totalEnergy_def, totalEnergy_def] at hanti
  have h1 : ‖(kdvLinearMildSol hL hτ hgain u₀ t).fst‖ ^ 2 +
      |β| * τ t * ‖(kdvLinearMildSol hL hτ hgain u₀ t).snd‖ ^ 2 ≤
      ‖u₀.fst‖ ^ 2 + |β| * τ 0 * ‖u₀.snd‖ ^ 2 := by linarith
  have hτ0 : τ 0 ≤ τ t := hτ.tau_zero_le ht.1
  have hnn : 0 ≤ |β| * ‖(kdvLinearMildSol hL hτ hgain u₀ t).snd‖ ^ 2 := by positivity
  exact ⟨h1, by nlinarith⟩

/-- **Proposition 2.4(2a) (Repaired `\label{eq:Katotr0}` for `β ≠ 0`)**. -/
theorem kdv_kato_trace_le_totalEnergy {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (hβ : β ≠ 0) (u₀ : PhaseSpace L) :
    phiGap α β d *
        (‖kdvLinearTraceEtaXL hL hτ hgain hT u₀‖ ^ 2 +
          ‖kdvLinearTraceZ1L hL hτ hgain hT u₀‖ ^ 2) ≤ totalEnergy β (τ 0) u₀ := by
  have hcont_lhs := continuous_const_mul_fn (phiGap α β d) <|
    continuous_add_fn (continuous_norm_sq_comp (kdvLinearTraceEtaXL hL hτ hgain hT))
      (continuous_norm_sq_comp (kdvLinearTraceZ1L hL hτ hgain hT))
  have hcont_rhs : Continuous fun u : PhaseSpace L ↦ totalEnergy β (τ 0) u := by
    simp only [totalEnergy_def]
    exact continuous_add_fn (continuous_const_mul_fn _ (continuous_norm_sq_comp (phaseFstL L)))
      (continuous_const_mul_fn _ (continuous_norm_sq_comp (phaseSndL L)))
  refine (denseRange_kdvDelayDomain_subtypeL hL α β).induction_on u₀
    (isClosed_le hcont_lhs hcont_rhs) fun x ↦ ?_
  simp only [Submodule.subtypeL_apply]
  obtain ⟨uz, huz_cont, huz_eq, heff, _, _, _⟩ := classical_kato_estimates hL hτ hgain hT x.2
  obtain ⟨_, _, hsum⟩ := norm_sq_kdvLinearTraces_of_domain hL hτ hgain hT x.2 huz_cont huz_eq
  have hT_eff := heff T ⟨hT.le, le_rfl⟩
  rw [effEnergy_eq_totalEnergy hβ, effEnergy_eq_totalEnergy hβ,
    show effTraceGap α β d = phiGap α β d by simp [effTraceGap_def, hβ], ← hsum] at hT_eff
  linarith [totalEnergy_nonneg β (hτ.tau_pos hT.le).le (kdvLinearMildSol hL hτ hgain x.1 T)]

/-- **Proposition 2.4(2b) (Repaired `\label{eq:Katotr0}` for all `α, β`, including `β = 0`)**. -/
theorem kdv_kato_trace_le {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) :
    ‖kdvLinearTraceEtaXL hL hτ hgain hT u₀‖ ^ 2 +
        ‖kdvLinearTraceZ1L hL hτ hgain hT u₀‖ ^ 2 ≤
      kdvTraceConst α β d (τ 0) * (‖u₀.fst‖ ^ 2 + ‖u₀.snd‖ ^ 2) := by
  have hcont_lhs := continuous_add_fn
    (continuous_norm_sq_comp (kdvLinearTraceEtaXL hL hτ hgain hT))
    (continuous_norm_sq_comp (kdvLinearTraceZ1L hL hτ hgain hT))
  have hcont_rhs := continuous_const_mul_fn (kdvTraceConst α β d (τ 0)) <|
    continuous_add_fn (continuous_norm_sq_comp (phaseFstL L))
      (continuous_norm_sq_comp (phaseSndL L))
  refine (denseRange_kdvDelayDomain_subtypeL hL α β).induction_on u₀
    (isClosed_le hcont_lhs hcont_rhs) fun x ↦ ?_
  simp only [Submodule.subtypeL_apply]
  obtain ⟨uz, huz_cont, huz_eq, heff, _, _, _⟩ := classical_kato_estimates hL hτ hgain hT x.2
  obtain ⟨_, _, hsum⟩ := norm_sq_kdvLinearTraces_of_domain hL hτ hgain hT x.2 huz_cont huz_eq
  have hT_eff := heff T ⟨hT.le, le_rfl⟩; rw [← hsum] at hT_eff
  have hET_nn : 0 ≤ effEnergy α β (τ T) (kdvLinearMildSol hL hτ hgain x.1 T) := by
    rw [effEnergy_def]; have := effGain_pos hgain; have := hτ.tau_pos hT.le; positivity
  have h0 := effEnergy_zero_le_norm_sq α β (τ 0) x.1
  rw [WithLp.prod_norm_sq_eq_of_L2 x.1] at h0
  rw [kdvTraceConst_def, div_mul_eq_mul_div, le_div_iff₀ (effTraceGap_pos hgain)]
  have hgap : effTraceGap α β d *
      (‖kdvLinearTraceEtaXL hL hτ hgain hT x.1‖ ^ 2 +
        ‖kdvLinearTraceZ1L hL hτ hgain hT x.1‖ ^ 2) ≤ effEnergy α β (τ 0) x.1 := by linarith
  linarith

/-- **Proposition 2.4(3) (Kato Smoothing `\label{eq:Kato2}`)**: `L²(0, T; [H¹(0, L)]²)` derivative
bound. -/
theorem kdv_kato_smoothing_le {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) :
    ‖(kdvLinearBourgainL hL hτ hgain hT u₀).derivPart‖ ^ 2 ≤
      kdvKatoConst α β d (τ 0) L T * (‖u₀.fst‖ ^ 2 + ‖u₀.snd‖ ^ 2) := by
  have hcont_lhs : Continuous fun u : PhaseSpace L ↦
      ‖(kdvLinearBourgainL hL hτ hgain hT u).derivPart‖ ^ 2 := by
    refine (continuous_pow 2).comp (Continuous.norm ?_)
    rw [show (fun u : PhaseSpace L ↦ (kdvLinearBourgainL hL hτ hgain hT u).derivPart) =
        fun u ↦ (bourgainDerivPartL hT.le) ((kdvLinearBourgainL hL hτ hgain hT) u) from
      funext fun u ↦ (bourgainDerivPartL_apply hT.le _).symm]
    exact ((bourgainDerivPartL hT.le).comp (kdvLinearBourgainL hL hτ hgain hT)).continuous
  have hcont_rhs := continuous_const_mul_fn (kdvKatoConst α β d (τ 0) L T) <|
    continuous_add_fn (continuous_norm_sq_comp (phaseFstL L))
      (continuous_norm_sq_comp (phaseSndL L))
  refine (denseRange_kdvDelayDomain_subtypeL hL α β).induction_on u₀
    (isClosed_le hcont_lhs hcont_rhs) fun x ↦ ?_
  simp only [Submodule.subtypeL_apply]
  obtain ⟨uz, _, huz_eq, _, hkato, _, _⟩ := classical_kato_estimates hL hτ hgain hT x.2
  obtain ⟨hae_h1, _, _⟩ := kdvLinearOperators_ae_of_domain hL hτ hgain hT x.2
    (fun t ht ↦ huz_eq t ht.1)
  have hnorm_d : ‖(kdvLinearBourgainL hL hτ hgain hT x.1).derivPart‖ ^ 2 =
      ∫ t in Ioo (0 : ℝ) T, ‖pairH1DerivL L (graphPairH1L hL hτ hgain (uz t))‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, BourgainSpace.derivPart_def]; refine integral_congr_ae ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (pairH1DerivL L)
      (kdvLinearBourgainL hL hτ hgain hT x.1).h1Part, hae_h1] with t hcomp hpt
    rw [hcomp, hpt]
  rw [hnorm_d, ← WithLp.prod_norm_sq_eq_of_L2 x.1]; exact hkato

private lemma integral_norm_sq_mildSol_fst_eq {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u : PhaseSpace L) :
    ∫ t in Ioo (0 : ℝ) T, ‖(kdvLinearMildSol hL hτ hgain u t).fst‖ ^ 2 =
      ‖(pairH1ValueL L).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T))
        (kdvLinearBourgainL hL hτ hgain hT u).h1Part‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (pairH1ValueL L)
    (kdvLinearBourgainL hL hτ hgain hT u).h1Part,
    (kdvLinearBourgainL hL hτ hgain hT u).compat] with t hcomp ⟨ht, hcompat⟩
  rw [hcomp, hcompat, kdvLinearBourgainL_contPart_apply]

/-- **Proposition 2.4(4) (Repaired `\label{eq:Kato3}` — Initial `X₀` Observability)**. -/
theorem kdv_kato_initial_spatial_le {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) :
    ‖u₀.fst‖ ^ 2 ≤
      (1 / T) * (∫ t in Ioo (0 : ℝ) T, ‖(kdvLinearMildSol hL hτ hgain u₀ t).fst‖ ^ 2) +
        (2 * α + |β|) * ‖kdvLinearTraceEtaXL hL hτ hgain hT u₀‖ ^ 2 +
        |β| * ‖kdvLinearTraceZ1L hL hτ hgain hT u₀‖ ^ 2 := by
  let μT := volume.restrict (Ioo (0 : ℝ) T)
  have hcont_int : Continuous fun u : PhaseSpace L ↦
      ∫ t in Ioo (0 : ℝ) T, ‖(kdvLinearMildSol hL hτ hgain u t).fst‖ ^ 2 := by
    rw [funext (integral_norm_sq_mildSol_fst_eq hL hτ hgain hT)]
    simp_rw [← bourgainH1PartL_apply hT.le]
    exact continuous_norm_sq_comp
      (((pairH1ValueL L).compLpL 2 μT).comp
        ((bourgainH1PartL hT.le).comp (kdvLinearBourgainL hL hτ hgain hT)))
  have hcont_rhs := continuous_add_fn
    (continuous_add_fn (continuous_const_mul_fn (1 / T) hcont_int)
      (continuous_const_mul_fn (2 * α + |β|)
        (continuous_norm_sq_comp (kdvLinearTraceEtaXL hL hτ hgain hT))))
    (continuous_const_mul_fn |β| (continuous_norm_sq_comp (kdvLinearTraceZ1L hL hτ hgain hT)))
  refine (denseRange_kdvDelayDomain_subtypeL hL α β).induction_on u₀
    (isClosed_le (continuous_norm_sq_comp (phaseFstL L)) hcont_rhs) fun x ↦ ?_
  simp only [Submodule.subtypeL_apply]
  obtain ⟨uz, huz_cont, huz_eq, _, _, hkato3, _⟩ := classical_kato_estimates hL hτ hgain hT x.2
  obtain ⟨hnorm_eta, hnorm_z1, _⟩ :=
    norm_sq_kdvLinearTraces_of_domain hL hτ hgain hT x.2 huz_cont huz_eq
  rw [hnorm_eta, hnorm_z1]; exact hkato3

private def sqrtOneSubDerivTauC {M d T : ℝ} {τ : ℝ → ℝ}
    (hτ : IsAdmissibleDelay M d τ) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ Real.sqrt (1 - derivWithin τ (Ici (0 : ℝ)) t.1),
    Real.continuous_sqrt.comp <| continuous_const.sub <|
      (hτ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono
        Icc_subset_Ici_self |>.comp_continuous continuous_subtype_val fun t ↦ t.2⟩

private lemma memLp_contMulIoo {T : ℝ} (hT : 0 < T) (m : C(Icc (0 : ℝ) T, ℝ))
    (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    MemLp (fun t ↦ m (projIcc 0 T hT.le t) * g t) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  refine MemLp.mono' ((Lp.memLp g).norm.const_smul ‖m‖)
    ((m.continuous.comp continuous_projIcc).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable g)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
  simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using m.norm_coe_le_norm _)
    (abs_nonneg _)

private def contMulIooL {T : ℝ} (hT : 0 < T) (m : C(Icc (0 : ℝ) T, ℝ)) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) T)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_contMulIoo hT m g).toLp (fun t ↦ m (projIcc 0 T hT.le t) * g t)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(memLp_contMulIoo hT m (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_contMulIoo hT m f).toLp _) ((memLp_contMulIoo hT m g).toLp _),
          (memLp_contMulIoo hT m f).coeFn_toLp, (memLp_contMulIoo hT m g).coeFn_toLp,
          Lp.coeFn_add f g] with t hfg hadd hf hg hfg'
        rw [hfg, hadd, Pi.add_apply, hf, hg, hfg', Pi.add_apply]; ring
      map_smul' := fun c g ↦ by
        apply Lp.ext
        filter_upwards [(memLp_contMulIoo hT m (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_contMulIoo hT m g).toLp _),
          (memLp_contMulIoo hT m g).coeFn_toLp, Lp.coeFn_smul c g] with t hcg hsm hg hcg'
        rw [RingHom.id_apply, hcg, hsm, Pi.smul_apply, hg, hcg', Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]; ring }
    ‖m‖ fun g ↦ by
      calc ‖(memLp_contMulIoo hT m g).toLp _‖
          ≤ ‖‖m‖ • g‖ := by
            refine Lp.norm_le_norm_of_ae_le ?_
            filter_upwards [(memLp_contMulIoo hT m g).coeFn_toLp, Lp.coeFn_smul ‖m‖ g] with t h1 h2
            rw [h1, h2, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
              Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg m)]
            exact mul_le_mul_of_nonneg_right
              (by simpa [Real.norm_eq_abs] using m.norm_coe_le_norm _) (abs_nonneg _)
        _ = ‖m‖ * ‖g‖ := by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg m)]

private lemma norm_sq_sqrtOneSubDerivTauMulL {M d T : ℝ} {τ : ℝ → ℝ}
    (hτ : IsAdmissibleDelay M d τ) (hT : 0 < T)
    (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    ‖contMulIooL hT (sqrtOneSubDerivTauC hτ) g‖ ^ 2 =
      ∫ t in Ioo (0 : ℝ) T, (1 - derivWithin τ (Ici (0 : ℝ)) t) * (g t) ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
  dsimp [contMulIooL]
  filter_upwards [(memLp_contMulIoo hT (sqrtOneSubDerivTauC hτ) g).coeFn_toLp,
    ae_restrict_mem measurableSet_Ioo] with t ht hmem
  have htIcc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hmem
  rw [ht, projIcc_of_mem hT.le htIcc]
  change ‖sqrtOneSubDerivTauC hτ ⟨t, htIcc⟩ * g t‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, mul_pow]
  change (Real.sqrt (1 - derivWithin τ (Ici (0 : ℝ)) t)) ^ 2 * (g t) ^ 2 = _
  rw [Real.sq_sqrt (by linarith [hτ.derivWithin_le htIcc.1, hτ.d_lt_one])]

/-- **Proposition 2.4(5a) (Exact Transport Delay Observability `\label{eq:Kato4}`)**:
`τ(0) * ‖u₀.snd‖² ≤ τ(T) * ‖(u T).snd‖² + ∫_0^T (1 - τ'(t)) * z(t, 1)² dt`. -/
theorem kdv_kato_initial_delay_weighted_le {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) :
    τ 0 * ‖u₀.snd‖ ^ 2 ≤
      τ T * ‖(kdvLinearMildSol hL hτ hgain u₀ T).snd‖ ^ 2 +
        ∫ t in Ioo (0 : ℝ) T,
          (1 - derivWithin τ (Ici (0 : ℝ)) t) * (kdvLinearTraceZ1L hL hτ hgain hT u₀ t) ^ 2 := by
  have hcont_int : Continuous fun u : PhaseSpace L ↦
      ∫ t in Ioo (0 : ℝ) T,
        (1 - derivWithin τ (Ici (0 : ℝ)) t) * (kdvLinearTraceZ1L hL hτ hgain hT u t) ^ 2 := by
    rw [show (fun u : PhaseSpace L ↦ ∫ t in Ioo (0 : ℝ) T,
        (1 - derivWithin τ (Ici (0 : ℝ)) t) * (kdvLinearTraceZ1L hL hτ hgain hT u t) ^ 2) =
        fun u ↦ ‖contMulIooL hT (sqrtOneSubDerivTauC hτ)
          (kdvLinearTraceZ1L hL hτ hgain hT u)‖ ^ 2 from
      funext fun u ↦ (norm_sq_sqrtOneSubDerivTauMulL hτ hT _).symm]
    exact continuous_norm_sq_comp
      ((contMulIooL hT (sqrtOneSubDerivTauC hτ)).comp (kdvLinearTraceZ1L hL hτ hgain hT))
  have hcont_end : Continuous fun u : PhaseSpace L ↦ ‖(kdvLinearMildSol hL hτ hgain u T).snd‖ ^ 2 :=
    continuous_norm_sq_comp
      ((ContinuousMap.evalCLM ℝ (⟨T, hT.le, le_rfl⟩ : Icc (0 : ℝ) T)).comp
        (kdvLinearDelayContL hL hτ hgain hT))
  refine (denseRange_kdvDelayDomain_subtypeL hL α β).induction_on u₀
    (isClosed_le (continuous_const_mul_fn (τ 0) (continuous_norm_sq_comp (phaseSndL L)))
      (continuous_add_fn (continuous_const_mul_fn (τ T) hcont_end) hcont_int)) fun x ↦ ?_
  simp only [Submodule.subtypeL_apply]
  obtain ⟨uz, _, huz_eq, _, _, _, hkato4⟩ := classical_kato_estimates hL hτ hgain hT x.2
  obtain ⟨_, _, hae_z1⟩ := kdvLinearOperators_ae_of_domain hL hτ hgain hT x.2
    (fun t ht ↦ huz_eq t ht.1)
  have hcongr : ∫ t in Ioo (0 : ℝ) T,
      (1 - derivWithin τ (Ici (0 : ℝ)) t) * (kdvLinearTraceZ1L hL hτ hgain hT x.1 t) ^ 2 =
      ∫ t in Ioo (0 : ℝ) T,
        (1 - derivWithin τ (Ici (0 : ℝ)) t) * (graphDelayTrace1L hL hτ hgain (uz t)) ^ 2 := by
    refine integral_congr_ae ?_; filter_upwards [hae_z1] with t ht; rw [ht]
  rw [hcongr]; exact hkato4

/-- **Proposition 2.4(5b) (Repaired `\label{eq:Kato4}` Norm Bound)**: there exists `C₁ > 0` such
that `‖u₀.snd‖² ≤ C₁ * (‖(u T).snd‖² + ‖z(·, 1)‖_{L²(0, T)}²)` for all `u₀ : PhaseSpace L`. -/
theorem exists_kdv_kato_initial_delay_le {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T) :
    ∃ C₁ > 0, ∀ u₀ : PhaseSpace L,
      ‖u₀.snd‖ ^ 2 ≤
        C₁ * (‖(kdvLinearMildSol hL hτ hgain u₀ T).snd‖ ^ 2 +
          ‖kdvLinearTraceZ1L hL hτ hgain hT u₀‖ ^ 2) := by
  let S := contMulIooL hT (sqrtOneSubDerivTauC hτ)
  let B : ℝ := ‖S‖ ^ 2
  let C₁ : ℝ := max M (B + 1) / τ 0
  have hτ0 : 0 < τ 0 := hτ.tau_zero_pos
  refine ⟨C₁, div_pos (lt_of_lt_of_le hτ.M_pos (le_max_left _ _)) hτ0, fun u₀ ↦ ?_⟩
  have hw := kdv_kato_initial_delay_weighted_le hL hτ hgain hT u₀
  rw [← norm_sq_sqrtOneSubDerivTauMulL hτ hT] at hw
  have h1 : τ T * ‖(kdvLinearMildSol hL hτ hgain u₀ T).snd‖ ^ 2 ≤
      max M (B + 1) * ‖(kdvLinearMildSol hL hτ hgain u₀ T).snd‖ ^ 2 :=
    mul_le_mul_of_nonneg_right ((hτ.tau_le_M hT.le).trans (le_max_left _ _)) (sq_nonneg _)
  have h2 : ‖S (kdvLinearTraceZ1L hL hτ hgain hT u₀)‖ ^ 2 ≤
      max M (B + 1) * ‖kdvLinearTraceZ1L hL hτ hgain hT u₀‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (ContinuousLinearMap.le_opNorm S (kdvLinearTraceZ1L hL hτ hgain hT u₀)) 2
    rw [mul_pow] at hsq
    exact hsq.trans <| mul_le_mul_of_nonneg_right
      ((by dsimp [B]; linarith : ‖S‖ ^ 2 ≤ B + 1).trans (le_max_right _ _)) (sq_nonneg _)
  dsimp [C₁, S] at h2 ⊢
  rw [div_mul_eq_mul_div, le_div_iff₀ hτ0]; linarith

end Papers.arxiv_2305_15532

end
