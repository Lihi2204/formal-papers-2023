module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Vasin, "A T(L) theorem for the
   Calder\'{o}n--Zygmund operators in BMO($\mathbb{R}^d$)", arXiv:2308.10887,
   https://arxiv.org/abs/2308.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10887.CalderonCommutatorHilbertOne

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Calderón Commutator Lemma 4.1: $\mathcal{C}_{A, Q} 1 = \mathcal{H}_Q A' + C(Q)$

This module formalizes Lemma 4.1 (`main.tex` §4.1, lines 582–629) for the first Calderón commutator
associated to an $L$-Lipschitz profile $A : \mathbb{R} \to \mathbb{R}$:

1. Identifying $\mathcal{C}_{A, Q} 1 = \mathrm{Re}\, H(A') + C_1(Q)$ almost everywhere on $Q$
   via the localized David–Journé pairing (`hilbertOfDeriv_t1_pairing_eq`) and smooth cutoffs.
2. Combining with `ae_localCZBounded_hilbert1D_deriv_sub_hilbertOfDeriv_eq_const` to obtain
   Lemma 4.1: $\mathcal{C}_{A, Q} 1(x) = \mathcal{H}_Q A'(x) + C(Q)$ almost everywhere on $Q$.
3. Deducing the oscillation reduction
   $\|\mathcal{C}_{A, Q} 1\|_Q = \|\mathcal{H}_Q(A' - A'_{2Q})\|_Q$ (`main.tex` lines 625–629).

All results are proved in Lean with standard axioms.

## Main declarations

* `ae_localCZBounded_calderonCommutator1D_const_one_eq_hilbert1D_add_const`:
  Lemma 4.1 ($\mathcal{C}_{A, Q} 1 = \mathcal{H}_Q A' + C(Q)$ a.e. on $Q$).
* `ae_localCZBounded_calderonCommutatorRaw1D_const_one_eq_hilbertRaw1D_add_const`:
  raw-kernel version of Lemma 4.1.
* `cubeOsc_localCZBounded_calderonCommutator1D_const_one_eq`:
  oscillation reduction $\|\mathcal{C}_{A, Q} 1\|_Q = \|\mathcal{H}_Q(A' - A'_{2Q})\|_Q$.

## Source correspondence

* `main.tex`: §4.1 (lines 582–629, Lemma 4.1 and oscillation
  reduction).
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2308_10887

local notation "RSpace" d:arg => EuclideanSpace ℝ (Fin d)

private lemma exists_cutoff_testFunction_one_on_Icc (c ℓ : ℝ) (hℓ : 0 < ℓ) :
    ∃ η : 𝓓((⊤ : Opens ℝ), ℝ),
      (∀ y ∈ Set.Icc (c - ℓ) (c + ℓ), η y = 1) ∧
      tsupport (η : ℝ → ℝ) ⊆ Metric.ball c (2 * ℓ) := by
  let β : ContDiffBump c := ⟨ℓ, 3 / 2 * ℓ, hℓ, by linarith⟩
  let η : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨β, β.contDiff, β.hasCompactSupport, subset_univ _⟩
  refine ⟨η, fun y hy ↦ β.one_of_mem_closedBall ?_, fun y hy ↦ ?_⟩
  · rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [hy.1, hy.2]
  · have hmem : y ∈ tsupport (β : ℝ → ℝ) := hy
    rw [β.tsupport_eq, Metric.mem_closedBall] at hmem
    dsimp [β] at hmem
    rw [Metric.mem_ball]; exact hmem.trans_lt (by linarith)

private lemma ae_calderonCommutatorL2_sub_interval_eq_integral
    (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A) (η : 𝓓((⊤ : Opens ℝ), ℝ))
    {c ℓ : ℝ} (hℓ : 0 < ℓ) (hη_one : ∀ y ∈ Set.Icc (c - ℓ) (c + ℓ), η y = 1)
    (hη_supp : tsupport (η : ℝ → ℝ) ⊆ Metric.ball c (2 * ℓ)) :
    let a := c - ℓ
    let b := c + ℓ
    let s := Metric.closedBall c (2 * ℓ) \ Metric.ball c ℓ
    ∀ᵐ x : ℝ, x ∈ Metric.ball c (ℓ / 2) →
      calderonCommutatorL2 A hA (MeasureTheory.testFunctionToLpComplex η -
          intervalIndicatorL2 a b) x =
        ∫ y in s, calderonCommutatorKernel A x y *
          ((η y : ℂ) - (Set.Icc a b).indicator (fun _ ↦ (1 : ℂ)) y) := by
  intro a b s
  have hs_comp : IsCompact s := (isCompact_closedBall c (2 * ℓ)).diff Metric.isOpen_ball
  let u : Lp ℂ 2 (volume : Measure ℝ) :=
    MeasureTheory.testFunctionToLpComplex η - intervalIndicatorL2 a b
  have hu_ae : (u : ℝ → ℂ) =ᵐ[volume] fun y ↦
      (η y : ℂ) - (Set.Icc a b).indicator (fun _ ↦ (1 : ℂ)) y := by
    filter_upwards
      [Lp.coeFn_sub (MeasureTheory.testFunctionToLpComplex η) (intervalIndicatorL2 a b),
      MeasureTheory.coeFn_testFunctionToLpComplex η, coeFn_intervalIndicatorL2 a b] with y hs h1 h2
    rw [hs, Pi.sub_apply, h1, h2]
  have hu_van : ∀ᵐ y : ℝ, y ∉ s → u y = 0 := by
    filter_upwards [hu_ae] with y hy hnot
    rw [hy]
    by_cases hy_ball : y ∈ Metric.ball c ℓ
    · have hy_icc : y ∈ Set.Icc a b := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy_ball; constructor <;> linarith
      simp [hη_one y hy_icc, hy_icc]
    · have hy_not_cb : y ∉ Metric.closedBall c (2 * ℓ) := fun hc ↦ hnot ⟨hc, hy_ball⟩
      have hy_not_supp : y ∉ tsupport (η : ℝ → ℝ) := fun hm ↦
        hy_not_cb (Metric.ball_subset_closedBall (hη_supp hm))
      have hy_not_icc : y ∉ Set.Icc a b := fun hm ↦ hy_not_cb (by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [hm.1, hm.2])
      simp [image_eq_zero_of_notMem_tsupport hy_not_supp, hy_not_icc]
  have hrep := (isCalderonZygmundOperator_calderonCommutatorL2 A hA).2.1 u s hs_comp hu_van
  filter_upwards [hrep] with x hx hx_ball
  have hx_not_s : x ∉ s := fun hm ↦ by
    have hx_lt : dist x c < ℓ / 2 := by simpa [Metric.mem_ball] using hx_ball
    have hx_ge : ℓ ≤ dist x c := by simpa [Metric.mem_ball, not_lt] using hm.2
    linarith
  have hx' := hx hx_not_s
  change (calderonCommutatorL2 A hA u : ℝ → ℂ) x =
    ∫ y : ℝ, (calderonCommutatorKernel A x y • ContinuousLinearMap.id ℝ ℂ) (u y) at hx'
  rw [hx', ← integral_indicator hs_comp.measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [hu_ae, hu_van] with y hy_ae hy_van
  by_cases hys : y ∈ s
  · simp [hys, hy_ae]
  · simp [hys, hy_van hys]

private lemma integrableOn_calderon_tail_real (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A)
    (Q : Cube 1) {x : ℝ} (hx_ball : x ∈ Metric.ball (Q.c 0) (Q.ℓ / 2)) :
    IntegrableOn
      (fun y : ℝ ↦ Real.pi⁻¹ * ((A x - A y) / (x - y) ^ 2 - (A (Q.c 0) - A y) / (Q.c 0 - y) ^ 2))
      (Set.Icc (Q.c 0 - Q.ℓ) (Q.c 0 + Q.ℓ))ᶜ volume := by
  set c := Q.c 0; set ℓ := Q.ℓ; set a := c - ℓ; set b := c + ℓ
  set D := Q.dilate 2 two_pos
  have hmemQ : e1D.symm x ∈ Q.toSet := by
    rw [cube1D_toSet_eq_preimage Q, mem_preimage, e1D.apply_symm_apply]
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx_ball
    exact ⟨by linarith [hx_ball.1], by linarith [hx_ball.2]⟩
  obtain ⟨C₀, C, δ, hK⟩ := (isVasinCZOperator_calderonCommutator1D A hA).1
  have hint1 := integrableOn_sub_center_mul_of_memCubeBMO hK (memCubeBMO_const 1) Q hmemQ
  have hint_ind := (integrable_indicator_iff D.measurableSet_toSet.compl).2 hint1
  have hcov := (measurePreserving_e1D_symm.integrable_comp_emb
    e1DMeas.symm.measurableEmbedding).2 hint_ind
  rw [← integrable_indicator_iff measurableSet_Icc.compl]
  refine hcov.congr (.of_forall fun y ↦ ?_)
  have hmem : e1D.symm y ∈ D.toSetᶜ ↔ y ∈ (Set.Icc a b)ᶜ := by
    rw [mem_compl_iff, mem_compl_iff, cube1D_dilate_two_toSet_eq_preimage Q,
      mem_preimage, e1D.apply_symm_apply]
  dsimp only [Function.comp_apply]
  by_cases hy : y ∈ (Set.Icc a b)ᶜ
  · rw [indicator_of_mem hy, indicator_of_mem (hmem.2 hy)]
    simp [calderonCommutatorKernel1D_def, transportKernel1D_apply, calderonCommutatorKernelReal_def,
      c]; ring
  · rw [indicator_of_notMem hy, indicator_of_notMem (mt hmem.1 hy)]

private lemma integrable_calderon_sub_mul_one_sub_eta (A : ℝ → ℝ) {L : ℝ≥0}
    (hA : LipschitzWith L A) (η : 𝓓((⊤ : Opens ℝ), ℝ)) {c ℓ x : ℝ} (hℓ : 0 < ℓ)
    (hη_one : ∀ y ∈ Set.Icc (c - ℓ) (c + ℓ), η y = 1)
    (hx_ball : x ∈ Metric.ball c (ℓ / 2)) :
    Integrable (fun y : ℝ ↦ (calderonCommutatorKernel A x y - calderonCommutatorKernel A c y) *
      (1 - (η y : ℂ))) volume := by
  have h1 := isStandardCZKernel_calderonCommutatorKernel hA
  have hsm : StronglyMeasurable fun y : ℝ ↦
      (calderonCommutatorKernel A x y - calderonCommutatorKernel A c y) * (1 - (η y : ℂ)) :=
    ((h1.2.1.comp_measurable (measurable_const.prodMk measurable_id)).sub
      (h1.2.1.comp_measurable (measurable_const.prodMk measurable_id))).mul
      (measurable_const.sub
        (Complex.measurable_ofReal.comp η.continuous.measurable)).stronglyMeasurable
  let B : ℝ := 1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖
  let K0 : ℝ := 14 * Real.pi⁻¹ * (L : ℝ) * (ℓ / 2) * B
  have hbound : ∀ y : ℝ, ‖(calderonCommutatorKernel A x y - calderonCommutatorKernel A c y) *
      (1 - (η y : ℂ))‖ ≤
      (Set.Icc (c - ℓ) (c + ℓ))ᶜ.indicator (fun y : ℝ ↦ K0 * |y - c| ^ (-(2 : ℝ))) y := fun y ↦ by
    by_cases hy : y ∈ Set.Icc (c - ℓ) (c + ℓ)
    · simp [hη_one y hy, hy]
    · have hy_ge : ℓ < |y - c| := by
        rw [Set.mem_Icc, not_and_or, not_le] at hy
        rcases hy with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hxc : dist x c < ℓ / 2 := by simpa [Metric.mem_ball] using hx_ball
      rw [Real.dist_eq] at hxc
      have h2d : 2 * dist x c < dist c y := by
        rw [Real.dist_eq, Real.dist_eq, abs_sub_comm c y]; linarith
      have hsm_k := h1.2.2.2.2.2 x c y h2d
      rw [Module.finrank_self, Nat.cast_one, show -((1 : ℝ) + 1) = -(2 : ℝ) by ring,
        NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat,
        Real.coe_toNNReal _ (inv_nonneg.mpr Real.pi_pos.le),
        Real.dist_eq, Real.dist_eq, Real.rpow_one, abs_sub_comm c y] at hsm_k
      have hη_bd : ‖1 - (η y : ℂ)‖ ≤ B := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        calc |1 - η y| ≤ |1| + |η y| := abs_sub _ _
          _ ≤ 1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖ := by
              rw [abs_one]; gcongr
              exact BoundedContinuousFunction.norm_coe_le_norm (η : BoundedContinuousFunction ℝ ℝ) y
      rw [norm_mul, indicator_of_mem (show y ∈ (Set.Icc (c - ℓ) (c + ℓ))ᶜ from hy)]
      calc ‖calderonCommutatorKernel A x y - calderonCommutatorKernel A c y‖ * ‖1 - (η y : ℂ)‖
          ≤ (Real.pi⁻¹ * (14 * (L : ℝ)) * (|x - c| * |y - c| ^ (-(2 : ℝ)))) * B := by
            refine mul_le_mul hsm_k hη_bd (norm_nonneg _) (by positivity)
        _ ≤ (Real.pi⁻¹ * (14 * (L : ℝ)) * ((ℓ / 2) * |y - c| ^ (-(2 : ℝ)))) * B := by
            have hxc' : |x - c| < ℓ / 2 := by simpa [Real.dist_eq] using hxc
            gcongr
        _ = K0 * |y - c| ^ (-(2 : ℝ)) := by dsimp [K0]; ring
  have hint_dom : Integrable ((Set.Icc (c - ℓ) (c + ℓ))ᶜ.indicator
      fun y : ℝ ↦ K0 * |y - c| ^ (-(2 : ℝ))) volume := by
    rw [integrable_indicator_iff measurableSet_Icc.compl]
    have hcomp_ball : (Set.Icc (c - ℓ) (c + ℓ))ᶜ ⊆ (Metric.ball c ℓ)ᶜ := fun y hy hm ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hm
      exact hy ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hball_int : IntegrableOn (fun y : ℝ ↦ |y| ^ (-(2 : ℝ))) (Metric.ball (0 : ℝ) ℓ)ᶜ volume :=
      integrableOn_abs_rpow_neg_two_compl_ball hℓ
    have hshift : IntegrableOn (fun y : ℝ ↦ |y - c| ^ (-(2 : ℝ))) (Metric.ball c ℓ)ᶜ volume := by
      have hmp := measurePreserving_sub_right volume c
      have hemb := (Homeomorph.subRight c).measurableEmbedding
      have h1 := (hmp.integrableOn_comp_preimage hemb).2 hball_int
      refine h1.mono_set fun y hy ↦ ?_
      simpa [Metric.mem_ball, Real.dist_eq] using hy
    exact IntegrableOn.mono_set (hshift.const_mul K0) hcomp_ball
  exact hint_dom.mono' hsm.aestronglyMeasurable (.of_forall hbound)

private lemma integral_localCZBounded_calderonCommutator1D_sub_hilbertOfDeriv_mul_eq_zero
    (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A) (Q : Cube 1) (ψ : 𝓓((⊤ : Opens ℝ), ℝ))
    (hmean : ∫ x : ℝ, ψ x = 0)
    (hsupp : tsupport (ψ : ℝ → ℝ) ⊆ Metric.ball (Q.c 0) (Q.ℓ / 2)) :
    ∫ x : ℝ, (localCZBounded (calderonCommutator1D A hA) (calderonCommutatorKernel1D A) Q
        (fun _ ↦ 1) (e1D.symm x) - (hilbertOfDeriv A hA x).re) * ψ x = 0 := by
  set c := Q.c 0; set ℓ := Q.ℓ; set a := c - ℓ; set b := c + ℓ
  have hℓ : 0 < ℓ := Q.ℓ_pos
  obtain ⟨η, hη_one, hη_supp⟩ := exists_cutoff_testFunction_one_on_Icc c ℓ hℓ
  have hη_ball : ∀ y ∈ Metric.ball c (2 * (ℓ / 2)), η y = 1 := fun y hy ↦ by
    apply hη_one
    rw [Metric.mem_ball, Real.dist_eq, abs_lt, show 2 * (ℓ / 2) = ℓ by ring] at hy
    constructor <;> linarith
  have ht1 := hilbertOfDeriv_t1_pairing_eq A hA ψ η c (ℓ / 2) (half_pos hℓ) hmean hsupp hη_ball
  set s := Metric.closedBall c (2 * ℓ) \ Metric.ball c ℓ
  have hs_meas : MeasurableSet s := measurableSet_closedBall.diff measurableSet_ball
  have hC_ind : calderonCommutator1D A hA (indicatorTwoCubeLp Q (fun _ ↦ 1)) =
      realToL21D (calderonCommutatorL2Real A hA
        (l2ToReal1D (indicatorTwoCubeLp Q (fun _ ↦ 1)))) := rfl
  have hC_ae : ∀ᵐ x : ℝ,
      (calderonCommutator1D A hA (indicatorTwoCubeLp Q (fun _ ↦ 1)) : RSpace 1 → ℝ) (e1D.symm x) =
        (calderonCommutatorL2 A hA (intervalIndicatorL2 a b) x).re := by
    have h1 := measurePreserving_e1D_symm.quasiMeasurePreserving.ae
      (coeFn_realToL21D (calderonCommutatorL2Real A hA
        (l2ToReal1D (indicatorTwoCubeLp Q (fun _ ↦ 1)))))
    have h2 := coeFn_calderonCommutatorL2Real A hA
      (l2ToReal1D (indicatorTwoCubeLp Q (fun _ ↦ 1)))
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hC_ind, hx1]
    simp only [e1D_symm_apply, Fin.isValue] at hx2 ⊢
    rw [hx2, l2ToReal1D_indicatorTwoCubeLp_one Q]
  have htail_eq : ∀ x ∈ Metric.ball c (ℓ / 2),
      ((localCZTail (calderonCommutatorKernel1D A) Q (fun _ ↦ 1) (e1D.symm x) : ℝ) : ℂ) =
        ∫ y in (Set.Icc a b)ᶜ,
          (calderonCommutatorKernel A x y - calderonCommutatorKernel A c y) := by
    intro x hx_ball
    have hint_real := integrableOn_calderon_tail_real A hA Q hx_ball
    have hreal_eq : localCZTail (calderonCommutatorKernel1D A) Q (fun _ ↦ 1) (e1D.symm x) =
        ∫ y in (Set.Icc a b)ᶜ,
          Real.pi⁻¹ * ((A x - A y) / (x - y) ^ 2 - (A c - A y) / (c - y) ^ 2) := by
      have hmp_meas : MeasurePreserving (e1DMeas.symm : ℝ → RSpace 1) volume volume :=
        measurePreserving_e1D_symm
      rw [localCZTail_def, ← integral_indicator (Q.dilate 2 two_pos).measurableSet_toSet.compl,
        ← integral_indicator measurableSet_Icc.compl, ← hmp_meas.integral_comp']
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      have hmem : e1D.symm y ∈ (Q.dilate 2 two_pos).toSetᶜ ↔ y ∈ (Set.Icc a b)ᶜ := by
        rw [mem_compl_iff, mem_compl_iff, cube1D_dilate_two_toSet_eq_preimage Q,
          mem_preimage, e1D.apply_symm_apply]
      change (Q.dilate 2 two_pos).toSetᶜ.indicator _ (e1D.symm y) = (Set.Icc a b)ᶜ.indicator _ y
      by_cases hy : y ∈ (Set.Icc a b)ᶜ
      · rw [indicator_of_mem hy, indicator_of_mem (hmem.2 hy)]
        simp [calderonCommutatorKernel1D_def, transportKernel1D_apply,
          calderonCommutatorKernelReal_def, c]; ring
      · rw [indicator_of_notMem hy, indicator_of_notMem (mt hmem.1 hy)]
    rw [hreal_eq]
    have hclm := Complex.ofRealCLM.integral_comp_comm hint_real
    simp only [Complex.ofRealCLM_apply] at hclm
    rw [← hclm]
    refine setIntegral_congr_fun measurableSet_Icc.compl fun y _ ↦ ?_
    simp [calderonCommutatorKernel_apply]; ring
  have hs_ann_int : ∀ z ∈ Metric.ball c (ℓ / 2), IntegrableOn
      (fun y : ℝ ↦ calderonCommutatorKernel A z y *
        ((η y : ℂ) - (Set.Icc a b).indicator (fun _ ↦ (1 : ℂ)) y))
      s volume := fun z hz ↦ by
    have hbd : ∀ y ∈ s, ‖calderonCommutatorKernel A z y *
        ((η y : ℂ) - (Set.Icc a b).indicator (fun _ ↦ (1 : ℂ)) y)‖ ≤
        Real.pi⁻¹ * (L : ℝ) * (ℓ / 2)⁻¹ * (1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖ + 1) := by
      intro y hy
      have hzc : |z - c| < ℓ / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hz
      have hyc : ℓ ≤ |y - c| := by simpa [s, Metric.mem_ball, Real.dist_eq, not_lt] using hy.2
      have hzy : ℓ / 2 ≤ |z - y| := by
        have htri := dist_triangle y z c
        simp only [Real.dist_eq] at htri
        rw [abs_sub_comm y z] at htri
        linarith
      have hlip : |A z - A y| ≤ (L : ℝ) * |z - y| := by
        simpa [Real.dist_eq] using hA.dist_le_mul z y
      rw [norm_mul, calderonCommutatorKernel_apply, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos), abs_div, abs_pow]
      have hk : Real.pi⁻¹ * (|A z - A y| / |z - y| ^ 2) ≤ Real.pi⁻¹ * (L : ℝ) * (ℓ / 2)⁻¹ := by
        calc Real.pi⁻¹ * (|A z - A y| / |z - y| ^ 2)
            ≤ Real.pi⁻¹ * (((L : ℝ) * |z - y|) / |z - y| ^ 2) := by gcongr
          _ = Real.pi⁻¹ * (L : ℝ) * |z - y|⁻¹ := by
              rw [sq]; field_simp [(by linarith : |z - y| ≠ 0)]
          _ ≤ Real.pi⁻¹ * (L : ℝ) * (ℓ / 2)⁻¹ := by gcongr
      have hu : ‖(η y : ℂ) - (Set.Icc a b).indicator (fun _ ↦ (1 : ℂ)) y‖ ≤
          1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖ + 1 := by
        have hηn : ‖(η y : ℂ)‖ ≤ ‖(η : BoundedContinuousFunction ℝ ℝ)‖ := by
          rw [Complex.norm_real]
          exact BoundedContinuousFunction.norm_coe_le_norm (η : BoundedContinuousFunction ℝ ℝ) y
        have hi1 : ‖(Set.Icc a b).indicator (fun _ : ℝ ↦ (1 : ℂ)) y‖ ≤ 1 := by
          by_cases hm : y ∈ Set.Icc a b <;> simp [hm]
        calc ‖(η y : ℂ) - (Set.Icc a b).indicator (fun _ ↦ (1 : ℂ)) y‖
            ≤ ‖(η y : ℂ)‖ + ‖(Set.Icc a b).indicator (fun _ ↦ (1 : ℂ)) y‖ := norm_sub_le _ _
          _ ≤ 1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖ + 1 := by linarith
      exact mul_le_mul hk hu (norm_nonneg _) (by positivity)
    have hsm : StronglyMeasurable fun y : ℝ ↦ calderonCommutatorKernel A z y *
        ((η y : ℂ) - (Set.Icc a b).indicator (fun _ ↦ (1 : ℂ)) y) :=
      ((isStandardCZKernel_calderonCommutatorKernel hA).2.1.comp_measurable
        (measurable_const.prodMk measurable_id)).mul
        ((Complex.measurable_ofReal.comp η.continuous.measurable).sub
          (measurable_const.indicator measurableSet_Icc)).stronglyMeasurable
    refine (integrableOn_const (C := Real.pi⁻¹ * (L : ℝ) * (ℓ / 2)⁻¹ *
        (1 + ‖(η : BoundedContinuousFunction ℝ ℝ)‖ + 1))
        ((isCompact_closedBall c (2 * ℓ)).diff Metric.isOpen_ball).measure_lt_top.ne).mono'
        hsm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hs_meas] with y hy; exact hbd y hy
  set C_ann : ℂ := ∫ y in s, calderonCommutatorKernel A c y *
    ((η y : ℂ) - (Set.Icc a b).indicator (fun _ ↦ (1 : ℂ)) y)
  have him_one : ∀ᵐ x : ℝ, (calderonCommutatorL2 A hA (intervalIndicatorL2 a b) x).im = 0 := by
    have h := calderonCommutatorL2_real_im_eq_zero A hA
      (l2ToReal1D (indicatorTwoCubeLp Q (fun _ ↦ 1)))
    rwa [l2ToReal1D_indicatorTwoCubeLp_one Q] at h
  have hdiff_c : ∀ᵐ x : ℝ, x ∈ Metric.ball c (ℓ / 2) →
      calderonCommutatorL2 A hA (MeasureTheory.testFunctionToLpComplex η) x +
        (∫ y : ℝ, (calderonCommutatorKernel A x y - calderonCommutatorKernel A c y) *
          (1 - (η y : ℂ))) =
        ((localCZBounded (calderonCommutator1D A hA) (calderonCommutatorKernel1D A) Q (fun _ ↦ 1)
            (e1D.symm x) : ℝ) : ℂ) + C_ann := by
    have hsub := ae_calderonCommutatorL2_sub_interval_eq_integral A hA η hℓ hη_one hη_supp
    have hmap_add : calderonCommutatorL2 A hA (MeasureTheory.testFunctionToLpComplex η) =
        calderonCommutatorL2 A hA (intervalIndicatorL2 a b) +
          calderonCommutatorL2 A hA
            (MeasureTheory.testFunctionToLpComplex η - intervalIndicatorL2 a b) := by
      rw [← map_add, add_sub_cancel]
    have hae_add := Lp.coeFn_add (calderonCommutatorL2 A hA (intervalIndicatorL2 a b))
      (calderonCommutatorL2 A hA
        (MeasureTheory.testFunctionToLpComplex η - intervalIndicatorL2 a b))
    filter_upwards [hsub, hC_ae, him_one, hae_add] with x hxsub hxC hxim hxadd hx_ball
    have hsplit_1 :
        (calderonCommutatorL2 A hA (MeasureTheory.testFunctionToLpComplex η) : ℝ → ℂ) x =
        calderonCommutatorL2 A hA (intervalIndicatorL2 a b) x +
          ∫ y in s, calderonCommutatorKernel A x y *
            ((η y : ℂ) - (Set.Icc a b).indicator (fun _ ↦ (1 : ℂ)) y) := by
      rw [hmap_add, hxadd, Pi.add_apply, hxsub hx_ball]
    have hint_compl : IntegrableOn
        (fun y : ℝ ↦ calderonCommutatorKernel A x y - calderonCommutatorKernel A c y)
        (Set.Icc a b)ᶜ volume := by
      have hreal := integrableOn_calderon_tail_real A hA Q hx_ball
      exact (Complex.ofRealCLM.integrable_comp hreal).congr (.of_forall fun y ↦ by
        simp [Complex.ofRealCLM_apply, calderonCommutatorKernel_apply]; ring)
    have hint_ind1 : Integrable (fun y : ℝ ↦
        (Set.Icc a b)ᶜ.indicator (fun _ ↦ (1 : ℂ)) y *
          (calderonCommutatorKernel A x y - calderonCommutatorKernel A c y)) volume := by
      rw [show (fun y : ℝ ↦ (Set.Icc a b)ᶜ.indicator (fun _ ↦ (1 : ℂ)) y *
          (calderonCommutatorKernel A x y - calderonCommutatorKernel A c y)) =
          (Set.Icc a b)ᶜ.indicator (fun y ↦
            calderonCommutatorKernel A x y - calderonCommutatorKernel A c y) from by
        ext y; by_cases hy : y ∈ (Set.Icc a b)ᶜ <;> simp [hy]]
      exact (integrable_indicator_iff measurableSet_Icc.compl).2 hint_compl
    have hint_ind2 : Integrable (s.indicator fun y : ℝ ↦
        (calderonCommutatorKernel A x y - calderonCommutatorKernel A c y) *
          ((η y : ℂ) - (Set.Icc a b).indicator (fun _ ↦ (1 : ℂ)) y)) volume := by
      rw [integrable_indicator_iff hs_meas]
      exact ((hs_ann_int x hx_ball).sub (hs_ann_int c (Metric.mem_ball_self (half_pos hℓ))))
        |>.congr_fun (fun y _ ↦ by simp only [Pi.sub_apply]; ring) hs_meas
    have hpt_y : ∀ y : ℝ, (calderonCommutatorKernel A x y - calderonCommutatorKernel A c y) *
        (1 - (η y : ℂ)) =
        (Set.Icc a b)ᶜ.indicator (fun _ ↦ (1 : ℂ)) y *
          (calderonCommutatorKernel A x y - calderonCommutatorKernel A c y) -
        s.indicator (fun y : ℝ ↦
          (calderonCommutatorKernel A x y - calderonCommutatorKernel A c y) *
            ((η y : ℂ) - (Set.Icc a b).indicator (fun _ ↦ (1 : ℂ)) y)) y := fun y ↦ by
      by_cases hy_icc : y ∈ Set.Icc a b
      · have hy_not_c : y ∉ (Set.Icc a b)ᶜ := fun hm ↦ hm hy_icc
        by_cases hys : y ∈ s
        · rw [indicator_of_notMem hy_not_c, indicator_of_mem hys, indicator_of_mem hy_icc,
            hη_one y hy_icc]; simp
        · rw [indicator_of_notMem hy_not_c, indicator_of_notMem hys, hη_one y hy_icc]; simp
      · have hy_c : y ∈ (Set.Icc a b)ᶜ := hy_icc
        by_cases hys : y ∈ s
        · rw [indicator_of_mem hy_c, indicator_of_mem hys, indicator_of_notMem hy_icc]; ring
        · have hy_not_ball : y ∉ Metric.ball c ℓ := fun hb ↦ hy_icc (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb; constructor <;> linarith)
          have hy_not_cb : y ∉ Metric.closedBall c (2 * ℓ) := fun hcb ↦ hys ⟨hcb, hy_not_ball⟩
          have hy_not_supp : y ∉ tsupport (η : ℝ → ℝ) := fun hm ↦
            hy_not_cb (Metric.ball_subset_closedBall (hη_supp hm))
          rw [indicator_of_mem hy_c, indicator_of_notMem hys,
            image_eq_zero_of_notMem_tsupport hy_not_supp]; simp
    have htail_eta : ∫ y : ℝ, (calderonCommutatorKernel A x y - calderonCommutatorKernel A c y) *
        (1 - (η y : ℂ)) =
        (∫ y in (Set.Icc a b)ᶜ,
          (calderonCommutatorKernel A x y - calderonCommutatorKernel A c y)) -
        ((∫ y in s, calderonCommutatorKernel A x y *
            ((η y : ℂ) - (Set.Icc a b).indicator (fun _ ↦ (1 : ℂ)) y)) - C_ann) := by
      simp_rw [hpt_y]
      rw [integral_sub hint_ind1 hint_ind2]
      congr 1
      · rw [← integral_indicator measurableSet_Icc.compl]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ (Set.Icc a b)ᶜ <;> simp [hy]
      · rw [integral_indicator hs_meas,
          ← integral_sub (hs_ann_int x hx_ball) (hs_ann_int c (Metric.mem_ball_self (half_pos hℓ)))]
        refine setIntegral_congr_fun hs_meas fun y _ ↦ by ring
    have hreal_c : calderonCommutatorL2 A hA (intervalIndicatorL2 a b) x =
        (((calderonCommutator1D A hA (indicatorTwoCubeLp Q (fun _ ↦ 1)) : RSpace 1 → ℝ)
            (e1D.symm x) : ℝ) : ℂ) := by
      rw [hxC]; exact Complex.ext rfl (by simp [hxim])
    rw [hsplit_1, htail_eta, hreal_c, ← htail_eq x hx_ball, localCZBounded_def, Complex.ofReal_add]
    ring
  have hmean_c : ∫ x : ℝ, (ψ x : ℂ) = 0 := by
    have h1 := Complex.ofRealCLM.integral_comp_comm (μ := volume)
      (ψ.continuous.integrable_of_hasCompactSupport (μ := volume) ψ.hasCompactSupport)
    simp only [Complex.ofRealCLM_apply] at h1
    rw [h1, hmean, Complex.ofReal_zero]
  have hint_hilb : Integrable (fun x : ℝ ↦ hilbertOfDeriv A hA x * (ψ x : ℂ)) volume :=
    (locallyIntegrable_hilbertOfDeriv A hA).integrable_smul_right_of_hasCompactSupport
      (Complex.continuous_ofReal.comp ψ.continuous)
      (ψ.hasCompactSupport.comp_left Complex.ofReal_zero)
  have hloc_int : IntegrableOn (fun x : ℝ ↦
      localCZBounded (calderonCommutator1D A hA) (calderonCommutatorKernel1D A) Q (fun _ ↦ 1)
        (e1D.symm x)) (Set.Icc (c - ℓ / 2) (c + ℓ / 2)) volume := by
    have h1 := integrableOn_localCZBounded_of_memLp_top
      (isVasinCZOperator_calderonCommutator1D A hA) Q (MeasureTheory.memLp_top_const (1 : ℝ))
    have hcov := (measurePreserving_e1D_symm.integrableOn_comp_preimage
      e1DMeas.symm.measurableEmbedding).2 h1
    refine hcov.mono_set fun x hx ↦ ?_
    rw [mem_preimage, cube1D_toSet_eq_preimage Q]; exact hx
  have hint_loc_real : Integrable (fun x : ℝ ↦
      localCZBounded (calderonCommutator1D A hA) (calderonCommutatorKernel1D A) Q (fun _ ↦ 1)
        (e1D.symm x) * ψ x) volume := by
    have hloc_ind : Integrable ((Set.Icc (c - ℓ / 2) (c + ℓ / 2)).indicator fun x : ℝ ↦
        localCZBounded (calderonCommutator1D A hA) (calderonCommutatorKernel1D A) Q (fun _ ↦ 1)
          (e1D.symm x)) volume := (integrable_indicator_iff measurableSet_Icc).2 hloc_int
    refine (hloc_ind.norm.const_mul (‖(ψ : BoundedContinuousFunction ℝ ℝ)‖ + 1)).mono'
      ((hloc_ind.aestronglyMeasurable.mul ψ.continuous.aestronglyMeasurable).congr
        (.of_forall fun x ↦ ?_)) (.of_forall fun x ↦ ?_)
    · by_cases hxψ : x ∈ tsupport (ψ : ℝ → ℝ)
      · have hx_icc : x ∈ Set.Icc (c - ℓ / 2) (c + ℓ / 2) := by
          have hb := hsupp hxψ; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
          constructor <;> linarith
        simp [hx_icc]
      · simp [image_eq_zero_of_notMem_tsupport hxψ]
    · by_cases hxψ : x ∈ tsupport (ψ : ℝ → ℝ)
      · have hx_icc : x ∈ Set.Icc (c - ℓ / 2) (c + ℓ / 2) := by
          have hb := hsupp hxψ; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
          constructor <;> linarith
        rw [Real.norm_eq_abs, abs_mul, indicator_of_mem hx_icc, Real.norm_eq_abs]
        calc |localCZBounded (calderonCommutator1D A hA) (calderonCommutatorKernel1D A) Q
                (fun _ ↦ 1) (e1D.symm x)| * |ψ x|
            ≤ |localCZBounded (calderonCommutator1D A hA) (calderonCommutatorKernel1D A) Q
                (fun _ ↦ 1) (e1D.symm x)| * (‖(ψ : BoundedContinuousFunction ℝ ℝ)‖ + 1) :=
              mul_le_mul_of_nonneg_left
                ((BoundedContinuousFunction.norm_coe_le_norm
                    (ψ : BoundedContinuousFunction ℝ ℝ) x).trans
                  (le_add_of_nonneg_right zero_le_one)) (abs_nonneg _)
          _ = (‖(ψ : BoundedContinuousFunction ℝ ℝ)‖ + 1) *
                |localCZBounded (calderonCommutator1D A hA) (calderonCommutatorKernel1D A) Q
                  (fun _ ↦ 1) (e1D.symm x)| := mul_comm _ _
      · simp only [image_eq_zero_of_notMem_tsupport hxψ, mul_zero, norm_zero]; positivity
  have hint_loc : Integrable (fun x : ℝ ↦
      ((localCZBounded (calderonCommutator1D A hA) (calderonCommutatorKernel1D A) Q (fun _ ↦ 1)
          (e1D.symm x) : ℝ) : ℂ) * (ψ x : ℂ)) volume :=
    (Complex.ofRealCLM.integrable_comp hint_loc_real).congr (.of_forall fun x ↦ by
      simp [Complex.ofRealCLM_apply])
  have hint_cann : Integrable (fun x : ℝ ↦ C_ann * (ψ x : ℂ)) volume :=
    ((Complex.continuous_ofReal.comp ψ.continuous).integrable_of_hasCompactSupport
      (ψ.hasCompactSupport.comp_left Complex.ofReal_zero)).const_mul C_ann
  have hint_t1_1 : Integrable (fun x : ℝ ↦
      calderonCommutatorL2 A hA (MeasureTheory.testFunctionToLpComplex η) x * (ψ x : ℂ)) volume :=
    ((Lp.memLp (calderonCommutatorL2 A hA (MeasureTheory.testFunctionToLpComplex η))).integrable_mul
      (Lp.memLp (MeasureTheory.testFunctionToLpComplex ψ))).congr
      (by
        filter_upwards [MeasureTheory.coeFn_testFunctionToLpComplex ψ] with x hx
        simp [hx])
  have hprod_ae : (fun x : ℝ ↦
      calderonCommutatorL2 A hA (MeasureTheory.testFunctionToLpComplex η) x * (ψ x : ℂ) +
      (∫ y : ℝ, (calderonCommutatorKernel A x y - calderonCommutatorKernel A c y) *
        (1 - (η y : ℂ))) * (ψ x : ℂ)) =ᵐ[volume] fun x : ℝ ↦
      ((localCZBounded (calderonCommutator1D A hA) (calderonCommutatorKernel1D A) Q (fun _ ↦ 1)
          (e1D.symm x) : ℝ) : ℂ) * (ψ x : ℂ) + C_ann * (ψ x : ℂ) := by
    filter_upwards [hdiff_c] with x hx
    by_cases hxψ : x ∈ tsupport (ψ : ℝ → ℝ)
    · have hxeq := hx (hsupp hxψ)
      calc _ = (calderonCommutatorL2 A hA (MeasureTheory.testFunctionToLpComplex η) x +
            ∫ y : ℝ, (calderonCommutatorKernel A x y - calderonCommutatorKernel A c y) *
              (1 - (η y : ℂ))) * (ψ x : ℂ) := by ring
        _ = _ := by rw [hxeq]; ring
    · simp [image_eq_zero_of_notMem_tsupport hxψ]
  have hint_t1_2 : Integrable (fun x : ℝ ↦ (∫ y : ℝ,
      (calderonCommutatorKernel A x y - calderonCommutatorKernel A c y) * (1 - (η y : ℂ))) *
      (ψ x : ℂ)) volume := by
    have hsum := ((hint_loc.add hint_cann).congr hprod_ae.symm).sub hint_t1_1
    exact hsum.congr (.of_forall fun x ↦ by dsimp only [Pi.sub_apply, Pi.add_apply]; ring)
  have heq_t1_rhs :
      calderonCommutatorDistOp A hA η ψ +
        (∫ x : ℝ, ∫ y : ℝ, (calderonCommutatorKernel A x y - calderonCommutatorKernel A c y) *
          (1 - (η y : ℂ)) * (ψ x : ℂ)) =
      (∫ x : ℝ, ((localCZBounded (calderonCommutator1D A hA) (calderonCommutatorKernel1D A) Q
          (fun _ ↦ 1) (e1D.symm x) : ℝ) : ℂ) * (ψ x : ℂ)) + 0 := by
    rw [← calderonCommutatorL2_pairing A hA η ψ]
    have hpull : ∫ x : ℝ, ∫ y : ℝ,
        (calderonCommutatorKernel A x y - calderonCommutatorKernel A c y) * (1 - (η y : ℂ)) *
          (ψ x : ℂ) =
        ∫ x : ℝ, (∫ y : ℝ, (calderonCommutatorKernel A x y - calderonCommutatorKernel A c y) *
          (1 - (η y : ℂ))) * (ψ x : ℂ) :=
      integral_congr_ae (.of_forall fun x ↦ integral_mul_const _ _)
    rw [hpull, ← integral_add hint_t1_1 hint_t1_2, integral_congr_ae hprod_ae,
      integral_add hint_loc hint_cann, integral_const_mul, hmean_c, mul_zero]
  rw [heq_t1_rhs, add_zero] at ht1
  have hre_lhs := congrArg Complex.reCLM ht1
  rw [← Complex.reCLM.integral_comp_comm hint_hilb,
    ← Complex.reCLM.integral_comp_comm hint_loc] at hre_lhs
  have hint_hilb_r : Integrable (fun x : ℝ ↦ (hilbertOfDeriv A hA x).re * ψ x) volume :=
    (Complex.reCLM.integrable_comp hint_hilb).congr (.of_forall fun x ↦ by
      simp [Complex.reCLM_apply])
  simp_rw [sub_mul]
  rw [integral_sub hint_loc_real hint_hilb_r]
  have hl : ∫ x : ℝ, Complex.reCLM (hilbertOfDeriv A hA x * (ψ x : ℂ)) =
      ∫ x : ℝ, (hilbertOfDeriv A hA x).re * ψ x :=
    integral_congr_ae (.of_forall fun x ↦ by simp [Complex.reCLM_apply])
  have hr : ∫ x : ℝ, Complex.reCLM
      (((localCZBounded (calderonCommutator1D A hA) (calderonCommutatorKernel1D A) Q (fun _ ↦ 1)
          (e1D.symm x) : ℝ) : ℂ) * (ψ x : ℂ)) =
      ∫ x : ℝ, localCZBounded (calderonCommutator1D A hA) (calderonCommutatorKernel1D A) Q
        (fun _ ↦ 1) (e1D.symm x) * ψ x :=
    integral_congr_ae (.of_forall fun x ↦ by simp [Complex.reCLM_apply])
  rw [hl, hr] at hre_lhs; linarith

private lemma ae_localCZBounded_calderonCommutator1D_sub_hilbertOfDeriv_eq_const
    (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A) (Q : Cube 1) :
    ∃ C₁ : ℝ, ∀ᵐ x ∂volume.restrict Q.toSet,
      localCZBounded (calderonCommutator1D A hA) (calderonCommutatorKernel1D A) Q (fun _ ↦ 1) x =
        (hilbertOfDeriv A hA (x 0)).re + C₁ := by
  set c := Q.c 0; set ℓ := Q.ℓ; have hℓ : 0 < ℓ := Q.ℓ_pos
  let β₀ : ContDiffBump c := ⟨ℓ / 8, ℓ / 4, by positivity, by linarith⟩
  let I₀ : ℝ := ∫ x : ℝ, (β₀ x : ℝ)
  have hI₀_pos : 0 < I₀ := by
    have hpos_ball : 0 < volume (Metric.ball c (ℓ / 8)) :=
      isOpen_ball.measure_pos volume ⟨c, by simp [hℓ]⟩
    have hsupp : 0 < volume (Function.support (β₀ : ℝ → ℝ)) :=
      lt_of_lt_of_le hpos_ball (measure_mono fun x hx ↦ by
        have hx1 := β₀.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
        simp [Function.mem_support, hx1])
    exact (integral_pos_iff_support_of_nonneg_ae (.of_forall β₀.nonneg')
      (β₀.continuous.integrable_of_hasCompactSupport β₀.hasCompactSupport)).2 hsupp
  let ψ₀ : 𝓓((⊤ : Opens ℝ), ℝ) :=
    I₀⁻¹ • ⟨β₀, β₀.contDiff, β₀.hasCompactSupport, subset_univ _⟩
  have hψ₀_mean : ∫ x : ℝ, ψ₀ x = 1 := by
    have hcoe : (ψ₀ : ℝ → ℝ) = fun x ↦ I₀⁻¹ * β₀ x := funext fun _ ↦ rfl
    simp only [hcoe, integral_const_mul, I₀]
    exact inv_mul_cancel₀ hI₀_pos.ne'
  have hψ₀_supp : tsupport (ψ₀ : ℝ → ℝ) ⊆ Metric.ball c (ℓ / 2) := by
    intro x hx
    have hx' : x ∈ tsupport (β₀ : ℝ → ℝ) :=
      tsupport_smul_subset_right (fun _ : ℝ ↦ I₀⁻¹) (β₀ : ℝ → ℝ) hx
    rw [β₀.tsupport_eq, Metric.mem_closedBall] at hx'
    rw [Metric.mem_ball]; dsimp [β₀] at hx'; linarith
  let fdiff : ℝ → ℝ := fun x ↦
    localCZBounded (calderonCommutator1D A hA) (calderonCommutatorKernel1D A) Q (fun _ ↦ 1)
      (e1D.symm x) - (hilbertOfDeriv A hA x).re
  let C₁ : ℝ := ∫ x : ℝ, fdiff x * ψ₀ x
  let δn : ℕ → ℝ := fun n ↦ ℓ / (8 * ((n : ℝ) + 1))
  have hδn_pos : ∀ n : ℕ, 0 < δn n := fun n ↦ by dsimp [δn]; positivity
  have h2δn : ∀ n : ℕ, 2 * δn n < ℓ / 2 := fun n ↦ by
    dsimp [δn]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [mul_div_assoc', div_lt_div_iff₀ (by linarith) two_pos]; nlinarith
  let βn : ℕ → ContDiffBump c := fun n ↦
    ⟨ℓ / 2 - 2 * δn n, ℓ / 2 - δn n, by have := h2δn n; linarith, by have := hδn_pos n; linarith⟩
  have hβn_supp : ∀ n : ℕ, tsupport ((βn n : ℝ → ℝ)) ⊆ Metric.ball c (ℓ / 2) := fun n x hx ↦ by
    rw [(βn n).tsupport_eq, Metric.mem_closedBall] at hx
    rw [Metric.mem_ball]; dsimp [βn] at hx; linarith [hδn_pos n]
  have hloc_int : IntegrableOn fdiff (Set.Icc (c - ℓ / 2) (c + ℓ / 2)) volume := by
    have h1 := integrableOn_localCZBounded_of_memLp_top
      (isVasinCZOperator_calderonCommutator1D A hA) Q (MeasureTheory.memLp_top_const (1 : ℝ))
    have hcov := (measurePreserving_e1D_symm.integrableOn_comp_preimage
      e1DMeas.symm.measurableEmbedding).2 h1
    have h2 : IntegrableOn (fun x : ℝ ↦ (hilbertOfDeriv A hA x).re)
        (Set.Icc (c - ℓ / 2) (c + ℓ / 2)) volume :=
      Complex.reCLM.integrable_comp ((locallyIntegrable_hilbertOfDeriv A hA).integrableOn_isCompact
        isCompact_Icc)
    refine (hcov.mono_set fun x hx ↦ ?_).sub h2
    rw [mem_preimage, cube1D_toSet_eq_preimage Q]; exact hx
  have hae_n : ∀ n : ℕ, ∀ᵐ x : ℝ, (βn n x : ℝ) * (fdiff x - C₁) = 0 := fun n ↦ by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ fun g hg hgc ↦ ?_
    · have hcont : Continuous (βn n : ℝ → ℝ) := (βn n).continuous
      have h1 : Integrable ((βn n : ℝ → ℝ) * fdiff) volume := by
        rw [← integrable_indicator_iff measurableSet_Icc (s := Set.Icc (c - ℓ / 2) (c + ℓ / 2))]
          at hloc_int
        refine ((hloc_int.norm.const_mul 1).congr (.of_forall fun _ ↦ by ring)).mono' ?_
          (.of_forall fun x ↦ ?_)
        · have hm : AEStronglyMeasurable
              (fun x ↦ βn n x * (Set.Icc (c - ℓ / 2) (c + ℓ / 2)).indicator fdiff x) volume :=
            hcont.aestronglyMeasurable.mul hloc_int.aestronglyMeasurable
          refine hm.congr (.of_forall fun x ↦ ?_)
          by_cases hx : x ∈ Set.Icc (c - ℓ / 2) (c + ℓ / 2)
          · simp [hx]
          · have hnot : x ∉ tsupport ((βn n : ℝ → ℝ)) := fun hm' ↦ by
              have hb := hβn_supp n hm'; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
              exact hx ⟨by linarith [hb.1], by linarith [hb.2]⟩
            simp [image_eq_zero_of_notMem_tsupport hnot]
        · rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
          by_cases hx : x ∈ Set.Icc (c - ℓ / 2) (c + ℓ / 2)
          · have hle1 : |βn n x| ≤ 1 := by
              rw [abs_of_nonneg ((βn n).nonneg' x)]; exact (βn n).le_one
            rw [indicator_of_mem hx, Real.norm_eq_abs]
            exact mul_le_of_le_one_left (abs_nonneg _) hle1
          · have hnot : x ∉ tsupport ((βn n : ℝ → ℝ)) := fun hm' ↦ by
              have hb := hβn_supp n hm'; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
              exact hx ⟨by linarith [hb.1], by linarith [hb.2]⟩
            simp [image_eq_zero_of_notMem_tsupport hnot]
      have h2 : Integrable (fun x : ℝ ↦ βn n x * C₁) volume :=
        (hcont.mul_const C₁).integrable_of_hasCompactSupport (βn n).hasCompactSupport.mul_right
      exact (h1.sub h2).locallyIntegrable.congr (.of_forall fun x ↦ by
        dsimp only [Pi.mul_apply, Pi.sub_apply]; ring)
    · let φFun : ℝ → ℝ := fun x ↦ g x * βn n x
      let φ : 𝓓((⊤ : Opens ℝ), ℝ) :=
        ⟨φFun, (hg.of_le (by exact_mod_cast le_top)).mul (βn n).contDiff,
          (βn n).hasCompactSupport.mul_left, subset_univ _⟩
      have hφ_supp : tsupport (φ : ℝ → ℝ) ⊆ Metric.ball c (ℓ / 2) :=
        (tsupport_mul_subset_right (f := g) (g := (βn n : ℝ → ℝ))).trans (hβn_supp n)
      let k : ℝ := ∫ x : ℝ, φ x
      let ψ : 𝓓((⊤ : Opens ℝ), ℝ) := φ - k • ψ₀
      have hψ_mean : ∫ x : ℝ, ψ x = 0 := by
        have hiφ := φ.continuous.integrable_of_hasCompactSupport (μ := volume) φ.hasCompactSupport
        have hiψ₀ :=
          ψ₀.continuous.integrable_of_hasCompactSupport (μ := volume) ψ₀.hasCompactSupport
        have heq : (ψ : ℝ → ℝ) = fun x ↦ φ x - k * ψ₀ x := funext fun _ ↦ rfl
        rw [heq, integral_sub hiφ (hiψ₀.const_mul k), integral_const_mul, hψ₀_mean, mul_one,
          sub_self]
      have hψ_supp : tsupport (ψ : ℝ → ℝ) ⊆ Metric.ball c (ℓ / 2) :=
        (tsupport_sub (φ : ℝ → ℝ) (k • ψ₀ : ℝ → ℝ)).trans (Set.union_subset hφ_supp
          ((tsupport_smul_subset_right (fun _ : ℝ ↦ k) (ψ₀ : ℝ → ℝ)).trans hψ₀_supp))
      have hpair := integral_localCZBounded_calderonCommutator1D_sub_hilbertOfDeriv_mul_eq_zero
        A hA Q ψ hψ_mean hψ_supp
      have hi_fφ : Integrable (fun x : ℝ ↦ fdiff x * φ x) volume := by
        have hloc_ind : Integrable ((Set.Icc (c - ℓ / 2) (c + ℓ / 2)).indicator fdiff) volume :=
          (integrable_indicator_iff measurableSet_Icc).2 hloc_int
        refine (hloc_ind.norm.mul_const ‖(φ : BoundedContinuousFunction ℝ ℝ)‖).mono' ?_
          (.of_forall fun x ↦ ?_)
        · exact (hloc_ind.aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable).congr
            (.of_forall fun x ↦ by
              by_cases hx : x ∈ Set.Icc (c - ℓ / 2) (c + ℓ / 2)
              · simp [hx]
              · have hnot : x ∉ tsupport (φ : ℝ → ℝ) := fun hm ↦ by
                  have hb := hφ_supp hm; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
                  exact hx ⟨by linarith [hb.1], by linarith [hb.2]⟩
                simp [image_eq_zero_of_notMem_tsupport hnot])
        · by_cases hx : x ∈ Set.Icc (c - ℓ / 2) (c + ℓ / 2)
          · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left
              (BoundedContinuousFunction.norm_coe_le_norm (φ : BoundedContinuousFunction ℝ ℝ) x)
              (abs_nonneg _)
          · have hnot : x ∉ tsupport (φ : ℝ → ℝ) := fun hm ↦ by
              have hb := hφ_supp hm; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
              exact hx ⟨by linarith [hb.1], by linarith [hb.2]⟩
            simp only [image_eq_zero_of_notMem_tsupport hnot, mul_zero, norm_zero]; positivity
      have hi_fψ₀ : Integrable (fun x : ℝ ↦ fdiff x * ψ₀ x) volume := by
        have hloc_ind : Integrable ((Set.Icc (c - ℓ / 2) (c + ℓ / 2)).indicator fdiff) volume :=
          (integrable_indicator_iff measurableSet_Icc).2 hloc_int
        refine (hloc_ind.norm.mul_const ‖(ψ₀ : BoundedContinuousFunction ℝ ℝ)‖).mono' ?_
          (.of_forall fun x ↦ ?_)
        · exact (hloc_ind.aestronglyMeasurable.mul ψ₀.continuous.aestronglyMeasurable).congr
            (.of_forall fun x ↦ by
              by_cases hx : x ∈ Set.Icc (c - ℓ / 2) (c + ℓ / 2)
              · simp [hx]
              · have hnot : x ∉ tsupport (ψ₀ : ℝ → ℝ) := fun hm ↦ by
                  have hb := hψ₀_supp hm; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
                  exact hx ⟨by linarith [hb.1], by linarith [hb.2]⟩
                simp [image_eq_zero_of_notMem_tsupport hnot])
        · by_cases hx : x ∈ Set.Icc (c - ℓ / 2) (c + ℓ / 2)
          · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left
              (BoundedContinuousFunction.norm_coe_le_norm (ψ₀ : BoundedContinuousFunction ℝ ℝ) x)
              (abs_nonneg _)
          · have hnot : x ∉ tsupport (ψ₀ : ℝ → ℝ) := fun hm ↦ by
              have hb := hψ₀_supp hm; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
              exact hx ⟨by linarith [hb.1], by linarith [hb.2]⟩
            simp only [image_eq_zero_of_notMem_tsupport hnot, mul_zero, norm_zero]; positivity
      have hsplit_p : ∫ x : ℝ, fdiff x * ψ x =
          (∫ x : ℝ, fdiff x * φ x) - k * C₁ := by
        have heq : (fun x : ℝ ↦ fdiff x * ψ x) = fun x ↦ fdiff x * φ x - k * (fdiff x * ψ₀ x) :=
          funext fun x ↦ by simp [ψ]; ring
        rw [heq, integral_sub hi_fφ (hi_fψ₀.const_mul k), integral_const_mul]
      have hpair' : ∫ x : ℝ, fdiff x * ψ x = 0 := hpair
      rw [hsplit_p, sub_eq_zero] at hpair'
      have hC₁_int : k * C₁ = ∫ x : ℝ, φ x * C₁ := by
        rw [← integral_mul_const]
      have hgoal : ∫ x : ℝ, g x • (βn n x * (fdiff x - C₁)) =
          (∫ x : ℝ, fdiff x * φ x) - ∫ x : ℝ, φ x * C₁ := by
        rw [← integral_sub hi_fφ
          ((φ.continuous.mul_const C₁).integrable_of_hasCompactSupport (μ := volume)
            φ.hasCompactSupport.mul_right)]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        have hφx : φ x = g x * βn n x := rfl
        dsimp only; rw [smul_eq_mul, hφx]; ring
      rw [hgoal, ← hC₁_int, hpair', sub_self]
  refine ⟨C₁, ?_⟩
  have hball_ae : ∀ᵐ x : ℝ, x ∈ Metric.ball c (ℓ / 2) → fdiff x = C₁ := by
    filter_upwards [ae_all_iff.2 hae_n] with x hx hx_ball
    have hdist : dist x c < ℓ / 2 := by simpa [Metric.mem_ball] using hx_ball
    obtain ⟨n, hn⟩ := exists_nat_gt (ℓ / (4 * (ℓ / 2 - dist x c)))
    have hrem : 0 < ℓ / 2 - dist x c := sub_pos.2 hdist
    have hn_pos : 0 < (n : ℝ) + 1 := by positivity
    have h2δ_lt : 2 * δn n < ℓ / 2 - dist x c := by
      dsimp [δn]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      have h1 : ℓ < (n : ℝ) * (4 * (ℓ / 2 - dist x c)) := (div_lt_iff₀ (by positivity)).1 hn
      nlinarith
    have hmem_in : x ∈ Metric.closedBall c (βn n).rIn := by
      rw [Metric.mem_closedBall]; dsimp [βn]; linarith
    have h1 := (βn n).one_of_mem_closedBall hmem_in
    have hx0 := hx n
    rw [h1, one_mul, sub_eq_zero] at hx0
    exact hx0
  rw [ae_restrict_iff' Q.measurableSet_toSet]
  filter_upwards [ae_cube1D_mem_Ioo Q,
    measurePreserving_e1D.quasiMeasurePreserving.ae hball_ae] with x hx_Ioo hfeq hxQ
  simp only [e1D_apply] at hfeq
  have hx_ball : x 0 ∈ Metric.ball c (ℓ / 2) := by
    have hx' := hx_Ioo hxQ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  have he := hfeq hx_ball
  dsimp only [fdiff] at he
  have hx0 : e1D.symm (x 0) = x := by ext i; fin_cases i; rfl
  rw [hx0] at he; linarith

/-- **Lemma 4.1 (`main.tex` §4.1, lines 582–611)**: for any $L$-Lipschitz $A : \mathbb{R} \to
\mathbb{R}$ and any interval cube $Q \subset \mathbb{R}$, there exists a constant $C(Q)$ such that
$\mathcal{C}_{A, Q} 1(x) = \mathcal{H}_Q A'(x) + C(Q)$ almost everywhere on $Q$. -/
theorem ae_localCZBounded_calderonCommutator1D_const_one_eq_hilbert1D_add_const
    (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A) (Q : Cube 1) :
    ∃ C : ℝ, ∀ᵐ x ∂volume.restrict Q.toSet,
      localCZBounded (calderonCommutator1D A hA) (calderonCommutatorKernel1D A) Q (fun _ ↦ 1) x =
        localCZBounded hilbert1D hilbertKernel1D Q (fun y ↦ deriv A (y 0)) x + C := by
  obtain ⟨C₁, hC₁⟩ := ae_localCZBounded_calderonCommutator1D_sub_hilbertOfDeriv_eq_const A hA Q
  obtain ⟨C₂, hC₂⟩ := ae_localCZBounded_hilbert1D_deriv_sub_hilbertOfDeriv_eq_const A hA Q
  refine ⟨C₁ - C₂, ?_⟩
  filter_upwards [hC₁, hC₂] with x hx1 hx2
  linarith

/-- Raw-kernel counterpart of Lemma 4.1 (`main.tex` lines 582–611):
`localCZBounded (calderonCommutatorRaw1D A hA) (calderonCommutatorRawKernel1D A) Q 1 =
localCZBounded hilbertRaw1D hilbertRawKernel1D Q A' + C(Q)` almost everywhere on `Q`. -/
theorem ae_localCZBounded_calderonCommutatorRaw1D_const_one_eq_hilbertRaw1D_add_const
    (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A) (Q : Cube 1) :
    ∃ C : ℝ, ∀ᵐ x ∂volume.restrict Q.toSet,
      localCZBounded (calderonCommutatorRaw1D A hA) (calderonCommutatorRawKernel1D A) Q
          (fun _ ↦ 1) x =
        localCZBounded hilbertRaw1D hilbertRawKernel1D Q (fun y ↦ deriv A (y 0)) x + C := by
  obtain ⟨C, hC⟩ := ae_localCZBounded_calderonCommutator1D_const_one_eq_hilbert1D_add_const A hA Q
  have h1 := ae_restrict_of_ae (s := Q.toSet) (ae_localCZBounded_smul_op (calderonCommutator1D A hA)
    (calderonCommutatorKernel1D A) Real.pi Q (fun _ ↦ 1))
  have h2 := ae_restrict_of_ae (s := Q.toSet) (ae_localCZBounded_smul_op hilbert1D
    hilbertKernel1D Real.pi Q (fun y ↦ deriv A (y 0)))
  have hk1 : calderonCommutatorRawKernel1D A =
      fun x y ↦ Real.pi * calderonCommutatorKernel1D A x y := by
    ext x y; exact calderonCommutatorRawKernel1D_eq_pi_mul A x y
  have hk2 : hilbertRawKernel1D = fun x y ↦ Real.pi * hilbertKernel1D x y := by
    ext x y; exact hilbertRawKernel1D_eq_pi_mul x y
  refine ⟨Real.pi * C, ?_⟩
  filter_upwards [h1, h2, hC] with x hx1 hx2 hxC
  rw [calderonCommutatorRaw1D_eq_pi_smul A hA, hk1, hilbertRaw1D_eq_pi_smul, hk2, hx1, hx2, hxC]
  ring

/-- Oscillation identity (`main.tex` lines 625–629):
$\|\mathcal{C}_{A, Q} 1\|_Q = \|\mathcal{H}_Q(A' - A'_{2Q})\|_Q$. -/
theorem cubeOsc_localCZBounded_calderonCommutator1D_const_one_eq
    (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A) (Q : Cube 1) :
    cubeOsc (localCZBounded (calderonCommutator1D A hA) (calderonCommutatorKernel1D A) Q
        (fun _ ↦ 1)) Q =
      cubeOsc (localCZBoundedSubAvg hilbert1D hilbertKernel1D Q (fun y ↦ deriv A (y 0))) Q := by
  obtain ⟨C, hC⟩ := ae_localCZBounded_calderonCommutator1D_const_one_eq_hilbert1D_add_const A hA Q
  have hdA_memLp : MemLp (fun y : RSpace 1 ↦ deriv A (y 0)) ∞ volume :=
    MeasureTheory.memLp_top_of_bound
      ((measurable_deriv A).comp (e1D.continuous.measurable)).aestronglyMeasurable (L : ℝ)
      (.of_forall fun y ↦ by simpa using norm_deriv_le_of_lipschitz hA (x₀ := y 0))
  have hsub := ae_localCZBounded_hilbert1D_eq_subAvg Q (memCubeBMO_of_memLp_top hdA_memLp)
  rw [cubeOsc_congr_add_const_ae (c := C) hC]
  exact cubeOsc_congr_ae_restrict hsub

end Papers.arxiv_2308_10887

end
