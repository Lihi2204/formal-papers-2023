module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James W. Webber, "Generalized Abel
   equations and applications to translation invariant Radon transforms", arXiv:2306.08180 (v1),
   https://arxiv.org/abs/2306.08180v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08180.GeneralizedRadonKernel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Fourier-Slice Reduction for Generalized Translation-Invariant Radon Transforms

This module establishes the Fubini and Tonelli integrability machinery bridging `generalizedRadon`
to `generalizedAbelOperator` (`partialFourier_generalizedRadon_eq`) from
Section 4.2 of `arXiv:2306.08180v1`.

## Main declarations

* `Papers.arxiv_2306_08180.partialFourierSlice_sub_radon`.
* `Papers.arxiv_2306_08180.partialFourier_generalizedRadon_eq`.

## Source correspondence

* `paper_5.tex` (`arXiv:2306.08180v1`, Section 4.2):
  `\label{gen_anti}`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_08180

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. Measurable slab representatives, Tonelli bounds, and Fourier reduction -/

private lemma exists_measurable_slab_rep_radon {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsL2CompactSupportOn (slabSet hn a b) f) :
    ∃ (f₀ : EuclideanSpace ℝ (Fin n) → ℝ) (N : Set (EuclideanSpace ℝ (Fin n))),
      Measurable f₀ ∧ Function.support f₀ ⊆ slabSet hn a b ∧ f₀ =ᵐ[volume] f ∧
        Integrable f₀ volume ∧ MeasurableSet N ∧ volume N = 0 ∧
        N ⊆ slabSet hn a b ∧ (∀ x ∉ N, f x = f₀ x) := by
  obtain ⟨R, _, hR_sub⟩ := hf.exists_closedBall_support
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R ∩ slabSet hn a b
  have hK_meas : MeasurableSet K :=
    Metric.isClosed_closedBall.measurableSet.inter (measurableSet_slabSet hn a b)
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := K.indicator (hf.memLp.aestronglyMeasurable.mk f)
  have hf₀_supp : Function.support f₀ ⊆ slabSet hn a b := fun x hx ↦
    by_contra fun hs ↦ by simp [f₀, show x ∉ K from fun h ↦ hs h.2] at hx
  have hf_ae : f₀ =ᵐ[volume] f := by
    have hK_f : K.indicator f = f := by
      ext x; by_cases hxK : x ∈ K
      · simp [hxK]
      · simp [hxK, by_contra fun hne ↦ hxK ⟨hR_sub (Function.mem_support.mpr hne),
          hf.support_subset (Function.mem_support.mpr hne)⟩]
    rw [← hK_f]
    exact hf.memLp.aestronglyMeasurable.ae_eq_mk.symm.mono fun x hx ↦ by
      by_cases hxK : x ∈ K
      · simp only [f₀, indicator_of_mem hxK, hx]
      · simp only [f₀, indicator_of_notMem hxK]
  obtain ⟨N₀, hN₀_sub, hN₀_meas, hN₀_vol⟩ :=
    MeasureTheory.exists_measurable_superset_of_null (ae_iff.mp hf_ae.symm)
  refine ⟨f₀, N₀ ∩ slabSet hn a b,
    hf.memLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator hK_meas,
    hf₀_supp, hf_ae, hf.integrable.congr hf_ae.symm, hN₀_meas.inter (measurableSet_slabSet hn a b),
    le_antisymm ((measure_mono inter_subset_left).trans_eq hN₀_vol) bot_le,
    inter_subset_right, fun x hx ↦ ?_⟩
  by_cases hslab : x ∈ slabSet hn a b
  · exact by_contra fun hne ↦ hx ⟨hN₀_sub hne, hslab⟩
  · rw [by_contra fun hne ↦ hslab (hf.support_subset (Function.mem_support.mpr hne)),
      by_contra fun hne ↦ hslab (hf₀_supp (Function.mem_support.mpr hne))]

private lemma lintegral_snocVec_eq_radon {n : ℕ} (hn : 1 ≤ n)
    {G : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω : ℝ, ∫⁻ y : EuclideanSpace ℝ (Fin (n - 1)), G (snocVec hn y ω) =
      ∫⁻ x : EuclideanSpace ℝ (Fin n), G x := by
  have hcomp_meas : Measurable (fun q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
      G (snocVec hn q.1 q.2)) := hG.comp (continuous_snocVec hn).measurable
  rw [← MeasureTheory.lintegral_prod_symm _ hcomp_meas.aemeasurable, ← Measure.volume_eq_prod]
  simpa only [splitLastCLE_symm_apply] using
    (measurePreserving_splitLastCLE_symm hn).lintegral_comp hG

private lemma enorm_cexp_neg_inner_radon {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (y ξ : E) :
    ‖Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I))‖ₑ = 1 := by
  have h1 : ‖Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I))‖ = 1 := by
    rw [← neg_mul, show -(⟪y, ξ⟫_ℝ : ℂ) = ((-⟪y, ξ⟫_ℝ : ℝ) : ℂ) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-⟪y, ξ⟫_ℝ)
  rw [← ofReal_norm, h1, ENNReal.ofReal_one]

private lemma ae_mem_Ioo_of_Icc_radon (a b : ℝ) :
    ∀ᵐ p ∂(volume.restrict (Icc a b)), p ∈ Ioo a b := by
  have hne : ∀ c : ℝ, ∀ᵐ p ∂(volume.restrict (Icc a b)), p ≠ c := fun c ↦
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  filter_upwards [ae_restrict_mem measurableSet_Icc, hne a, hne b] with p hp hpa hpb
  exact ⟨lt_of_le_of_ne hp.1 hpa.symm, lt_of_le_of_ne hp.2 hpb⟩

private lemma lintegral_Ioc_rpow_sub_le {a b ω α : ℝ} (hα : -1 < α) (hω : ω ∈ Icc a b) :
    (∫⁻ p in Ioc ω b, ENNReal.ofReal ((p - ω) ^ α)) ≤
      ENNReal.ofReal ((b - a) ^ (α + 1) / (α + 1)) := by
  have hα1 : 0 < α + 1 := by linarith
  have hint : IntervalIntegrable (fun p : ℝ ↦ (p - ω) ^ α) volume ω b := by
    simpa only [zero_add, sub_add_cancel] using
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - ω) hα).comp_sub_right ω
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc ω b)] (fun p : ℝ ↦ (p - ω) ^ α) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun p hp ↦ Real.rpow_nonneg (sub_nonneg.mpr hp.1.le) _
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hω.2).mp hint) hnn,
    ← intervalIntegral.integral_of_le hω.2]
  have hc := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ α) ω (a := ω) (b := b)
  simp only [sub_self] at hc
  rw [hc, integral_rpow (Or.inl hα), Real.zero_rpow hα1.ne', sub_zero]
  exact ENNReal.ofReal_le_ofReal <| div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (sub_nonneg.mpr hω.2) (by linarith [hω.1]) hα1.le) hα1.le

private lemma lintegral_volterra_rpow_tonelli (a b : ℝ) {α : ℝ} (hα : -1 < α)
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ p in Icc a b, ∫⁻ ω in Ioo a p, ENNReal.ofReal ((p - ω) ^ α) * G ω) ≤
      ENNReal.ofReal ((b - a) ^ (α + 1) / (α + 1)) * ∫⁻ ω in Icc a b, G ω := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | a ≤ q.2 ∧ q.2 < q.1 ∧ q.1 ≤ b}
  have hS_meas : MeasurableSet S :=
    (isClosed_le continuous_const continuous_snd).measurableSet.inter
      ((isOpen_lt continuous_snd continuous_fst).measurableSet.inter
        (isClosed_le continuous_fst continuous_const).measurableSet)
  let F : ℝ × ℝ → ENNReal := S.indicator fun q ↦ ENNReal.ofReal ((q.1 - q.2) ^ α) * G q.2
  have hF_meas : Measurable F := ((ENNReal.continuous_ofReal.measurable.comp
    ((measurable_fst.sub measurable_snd).pow_const α)).mul (hG.comp measurable_snd)).indicator
    hS_meas
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have hlhs : (∫⁻ p in Icc a b, ∫⁻ ω in Ioo a p, ENNReal.ofReal ((p - ω) ^ α) * G ω) =
      ∫⁻ q : ℝ × ℝ, F q ∂(μ.prod μ) := by
    rw [MeasureTheory.lintegral_prod _ hF_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Icc fun p hp ↦ ?_
    have hslice_ae : (fun ω ↦ F (p, ω)) =ᵐ[μ]
        (Ioo a p).indicator (fun ω ↦ ENNReal.ofReal ((p - ω) ^ α) * G ω) := by
      filter_upwards [ae_restrict_of_ae (ae_iff.mpr (by simp) : ∀ᵐ ω, ω ≠ a)] with ω hω_ne
      by_cases hω : ω ∈ Ioo a p
      · have hpωS : (p, ω) ∈ S := ⟨hω.1.le, hω.2, hp.2⟩
        simp only [F, indicator_of_mem hpωS, indicator_of_mem hω]
      · have hnotS : (p, ω) ∉ S := fun h ↦ hω ⟨lt_of_le_of_ne h.1 (Ne.symm hω_ne), h.2.1⟩
        simp only [F, indicator_of_notMem hnotS, indicator_of_notMem hω]
    rw [MeasureTheory.lintegral_congr_ae hslice_ae, lintegral_indicator measurableSet_Ioo]
    dsimp only [μ]
    have hsub : Ioo a p ⊆ Icc a b := fun ω hω ↦ ⟨hω.1.le, hω.2.le.trans hp.2⟩
    rw [Measure.restrict_restrict_of_subset hsub]
  have hrhs_swap : ∫⁻ q : ℝ × ℝ, F q ∂(μ.prod μ) =
      ∫⁻ ω in Icc a b, G ω * ∫⁻ p in Ioc ω b, ENNReal.ofReal ((p - ω) ^ α) := by
    rw [MeasureTheory.lintegral_prod_symm _ hF_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Icc fun ω hω ↦ ?_
    have hslice : (fun p ↦ F (p, ω)) =
        (Ioc ω b).indicator (fun p ↦ G ω * ENNReal.ofReal ((p - ω) ^ α)) := by
      ext p; by_cases hp : p ∈ Ioc ω b
      · have hpωS : (p, ω) ∈ S := ⟨hω.1, hp.1, hp.2⟩
        simp only [F, indicator_of_mem hpωS, indicator_of_mem hp, mul_comm]
      · have hnotS : (p, ω) ∉ S := fun h ↦ hp ⟨h.2.1, h.2.2⟩
        simp only [F, indicator_of_notMem hnotS, indicator_of_notMem hp]
    rw [hslice, lintegral_indicator measurableSet_Ioc]
    dsimp only [μ]
    have hsub : Ioc ω b ⊆ Icc a b := fun p hp ↦ ⟨hω.1.trans hp.1.le, hp.2⟩
    rw [Measure.restrict_restrict_of_subset hsub]
    exact MeasureTheory.lintegral_const_mul _ (ENNReal.continuous_ofReal.measurable.comp
      ((measurable_id.sub measurable_const).pow_const α))
  calc (∫⁻ p in Icc a b, ∫⁻ ω in Ioo a p, ENNReal.ofReal ((p - ω) ^ α) * G ω)
      = ∫⁻ ω in Icc a b, G ω * ∫⁻ p in Ioc ω b, ENNReal.ofReal ((p - ω) ^ α) := hlhs.trans hrhs_swap
    _ ≤ ∫⁻ ω in Icc a b, G ω * ENNReal.ofReal ((b - a) ^ (α + 1) / (α + 1)) :=
        setLIntegral_mono' measurableSet_Icc fun ω hω ↦
          mul_le_mul_of_nonneg_left (lintegral_Ioc_rpow_sub_le hα hω) bot_le
    _ = ENNReal.ofReal ((b - a) ^ (α + 1) / (α + 1)) * ∫⁻ ω in Icc a b, G ω := by
        simp_rw [mul_comm (G _) _]; exact lintegral_const_mul _ hG

private lemma measurable_r_piece {a b : ℝ} (q : ℕ) {ν : ℝ × ℝ → ℝ} (hν : HasSmoothOnVolterra a b ν)
    [DecidablePred (· ∈ volterraTriangle 0 a b)] :
    Measurable (fun x : ℝ × ℝ ↦
      if x ∈ volterraTriangle 0 a b then (x.1 - x.2) ^ ((q : ℝ) / 2) * ν x else 0) :=
  (((continuous_fst.sub continuous_snd).continuousOn.rpow_const
      fun _ _ ↦ Or.inr (div_nonneg (Nat.cast_nonneg q) zero_le_two)).mul
    hν.continuousOn).measurable_piecewise continuousOn_const (measurableSet_volterraTriangle 0 a b)

private lemma measurable_deriv_r_prod {U : Set (ℝ × ℝ)} (hU : IsOpen U) {ν : ℝ × ℝ → ℝ}
    (hC : ContDiffOn ℝ ⊤ ν U) (q : ℕ) (a b : ℝ) (hTU : volterraTriangle 0 a b ⊆ U)
    [DecidablePred (· ∈ volterraOffDiag 0 a b)] :
    Measurable (fun x : ℝ × ℝ ↦ if x ∈ volterraOffDiag 0 a b then
      deriv (fun u ↦ (x.1 - u) ^ ((q : ℝ) / 2) * ν (x.1, u)) x.2 else 0) := by
  let S := volterraOffDiag 0 a b
  have hS_meas : MeasurableSet S := by
    rw [show S = volterraTriangle 0 a b ∩ {x : ℝ × ℝ | x.1 ≠ x.2} from by
      ext x; simp [S, mem_volterraOffDiag]]
    exact (measurableSet_volterraTriangle 0 a b).inter
      (isClosed_eq continuous_fst continuous_snd).isOpen_compl.measurableSet
  have hsub : ContinuousOn (fun x : ℝ × ℝ ↦ x.1 - x.2) S :=
    (continuous_fst.sub continuous_snd).continuousOn
  have hνdC : ContinuousOn (volterraSndDeriv ν) S :=
    ((((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
      (hC.fderiv_of_isOpen (m := (⊤ : WithTop ℕ∞)) hU le_top)).continuousOn.mono hTU).mono
      (volterraOffDiag_subset 0 a b)).congr fun _ _ ↦ volterraSndDeriv_apply ν _
  have hcont : ContinuousOn (fun x : ℝ × ℝ ↦ (x.1 - x.2) ^ (((q : ℝ) / 2) - 1) *
      ((x.1 - x.2) * volterraSndDeriv ν x - ((q : ℝ) / 2) * ν x)) S :=
    (hsub.rpow_const fun _ hx ↦ Or.inl <| by
      simpa using (pos_signed_sub_of_mem_volterraOffDiag (Or.inl rfl) hx).ne').mul
      ((hsub.mul hνdC).sub
        (continuousOn_const.mul ((hC.continuousOn.mono hTU).mono (volterraOffDiag_subset 0 a b))))
  have heq : (fun x : ℝ × ℝ ↦ if x ∈ S then
        deriv (fun u ↦ (x.1 - u) ^ ((q : ℝ) / 2) * ν (x.1, u)) x.2 else 0) =
      S.piecewise (fun x : ℝ × ℝ ↦ (x.1 - x.2) ^ (((q : ℝ) / 2) - 1) *
        ((x.1 - x.2) * volterraSndDeriv ν x - ((q : ℝ) / 2) * ν x)) 0 := by
    ext x; by_cases hx : x ∈ S
    · have hpos := pos_signed_sub_of_mem_volterraOffDiag (Or.inl rfl) hx
      simp only [pow_zero, one_mul, sub_pos] at hpos
      simp only [Set.piecewise, hx, ↓reduceIte]
      exact (deriv_r_of_lt hU hC q (hTU (volterraOffDiag_subset 0 a b hx)) hpos).deriv
    · simp [Set.piecewise, hx]
  rw [heq]; exact hcont.measurable_piecewise continuousOn_const hS_meas

private lemma partialFourierSlice_f0_eq_ae_radon {n : ℕ} (hn : 1 ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin n))} {f f₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsL2CompactSupportOn S f) (hf₀ : Integrable f₀ volume) (hae : f₀ =ᵐ[volume] f)
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) :
    ∀ᵐ ω ∂volume, partialFourierSlice hn f₀ ξ ω = partialFourierSlice hn f ξ ω := by
  have hdiff_int : Integrable (fun q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
      ‖f₀ (snocVec hn q.1 q.2) - f (snocVec hn q.1 q.2)‖) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    simpa [Function.comp_def, splitLastCLE_symm_apply] using
      (measurePreserving_splitLastCLE_symm hn).integrable_comp_of_integrable
        (hf₀.sub hf.integrable).norm
  have hdiff_ae : (fun q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
      ‖f₀ (snocVec hn q.1 q.2) - f (snocVec hn q.1 q.2)‖) =ᵐ[volume.prod volume] 0 := by
    rw [← Measure.volume_eq_prod]
    exact ((measurePreserving_splitLastCLE_symm hn).quasiMeasurePreserving.ae_eq_comp hae).mono
      fun q hq ↦ by simp [splitLastCLE_symm_apply] at hq; simp [hq]
  have hint_zero : (∫ ω : ℝ, ∫ y : EuclideanSpace ℝ (Fin (n - 1)),
      ‖f₀ (snocVec hn y ω) - f (snocVec hn y ω)‖) = 0 := by
    rw [← integral_prod_symm _ hdiff_int]; exact integral_eq_zero_of_ae hdiff_ae
  have hω_int_zero : (fun ω : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin (n - 1)),
      ‖f₀ (snocVec hn y ω) - f (snocVec hn y ω)‖) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hdiff_int.integral_prod_right).mp hint_zero
  filter_upwards [hω_int_zero, hdiff_int.prod_left_ae] with ω hω0 hω_int
  have hslice_ae : (fun y ↦ f₀ (snocVec hn y ω)) =ᵐ[volume] (fun y ↦ f (snocVec hn y ω)) :=
    ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _) hω_int).mp hω0).mono
      fun _ hy ↦ sub_eq_zero.mp (norm_eq_zero.mp hy)
  rw [partialFourierSlice_def, partialFourierSlice_def]
  exact integral_congr_ae (hslice_ae.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])

private lemma lintegral_Ioo_volterra_fin_zero {a b α : ℝ} (hα : -1 < α)
    {g₁ g₀ : ℝ → ℝ≥0∞} (hg₁m : Measurable g₁) (hg₀m : Measurable g₀)
    (hg₁_int : ∫⁻ ω in Icc a b, g₁ ω < ⊤) (hg₀_zero : ∫⁻ ω in Icc a b, g₀ ω = 0) :
    (∀ᵐ p ∂(volume.restrict (Icc a b)),
      (∫⁻ ω in Ioo a p, ENNReal.ofReal ((p - ω) ^ α) * g₁ ω) < ⊤) ∧
    ((fun p ↦ ∫⁻ ω in Ioo a p, ENNReal.ofReal ((p - ω) ^ α) * g₀ ω)
      =ᵐ[volume.restrict (Icc a b)] 0) := by
  have hm_eq : ∀ {g : ℝ → ℝ≥0∞}, Measurable g →
      Measurable (fun p ↦ ∫⁻ ω in Ioo a p, ENNReal.ofReal ((p - ω) ^ α) * g ω) := by
    intro g hg
    have hBm : Measurable (fun x : ℝ × ℝ ↦
        if x.2 ∈ Ioo a x.1 then ENNReal.ofReal ((x.1 - x.2) ^ α) * g x.2 else 0) :=
      Measurable.ite ((isOpen_lt continuous_const continuous_snd).measurableSet.inter
        (isOpen_lt continuous_snd continuous_fst).measurableSet)
        ((ENNReal.continuous_ofReal.measurable.comp
          ((measurable_fst.sub measurable_snd).pow_const α)).mul (hg.comp measurable_snd))
        measurable_const
    have heq : (fun p ↦ ∫⁻ ω in Ioo a p, ENNReal.ofReal ((p - ω) ^ α) * g ω) =
        fun p ↦ ∫⁻ ω, if ω ∈ Ioo a p then ENNReal.ofReal ((p - ω) ^ α) * g ω else 0 := by
      ext p; rw [← lintegral_indicator measurableSet_Ioo]
      exact lintegral_congr fun ω ↦ by by_cases h : ω ∈ Ioo a p <;> simp [h]
    exact heq ▸ hBm.lintegral_prod_right'
  have hton₀ := lintegral_volterra_rpow_tonelli a b hα hg₀m
  rw [hg₀_zero, mul_zero] at hton₀
  exact ⟨ae_lt_top (hm_eq hg₁m) (lt_of_le_of_lt (lintegral_volterra_rpow_tonelli a b hα hg₁m)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg₁_int)).ne,
    (lintegral_eq_zero_iff (hm_eq hg₀m)).mp (le_antisymm hton₀ bot_le)⟩

private lemma coe_integral_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) (g : α → ℝ) :
    ((∫ x, g x ∂μ : ℝ) : ℂ) = ∫ x, (g x : ℂ) ∂μ := by
  simpa using (integral_ofReal (𝕜 := ℂ) (μ := μ) (f := g)).symm

private lemma radon_fiber_lintegral_le_and_null {n : ℕ} (hn : 1 ≤ n) {a p α C : ℝ}
    (hC0 : 0 ≤ C) {W : ℝ → ℝ} (hW_bd : ∀ ω ∈ Ioo a p, |W ω| ≤ C * (p - ω) ^ α)
    (v : ℝ → EuclideanSpace ℝ (Fin (n - 1)))
    {f₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hf₀_meas : Measurable f₀)
    {N : Set (EuclideanSpace ℝ (Fin n))} (hN_meas : MeasurableSet N)
    (hzero_p : (∫⁻ ω in Ioo a p, ENNReal.ofReal ((p - ω) ^ α) *
      ∫⁻ y : EuclideanSpace ℝ (Fin (n - 1)), N.indicator 1 (snocVec hn y ω)) = 0)
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) :
    (∫⁻ ω in Icc a p, ∫⁻ y : EuclideanSpace ℝ (Fin (n - 1)),
      ‖Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
        ((if ω ∈ Ioo a p then W ω * f₀ (snocVec hn (y + v ω) ω) else 0 : ℝ) : ℂ)‖ₑ) ≤
      ENNReal.ofReal C * (∫⁻ ω in Ioo a p, ENNReal.ofReal ((p - ω) ^ α) *
        ∫⁻ y : EuclideanSpace ℝ (Fin (n - 1)), ‖f₀ (snocVec hn y ω)‖ₑ) ∧
    (∫⁻ ω in Icc a p, ∫⁻ y : EuclideanSpace ℝ (Fin (n - 1)),
      if ω ∈ Ioo a p then ENNReal.ofReal ((p - ω) ^ α) *
        N.indicator 1 (snocVec hn (y + v ω) ω) else 0) = 0 := by
  have hshift : ∀ {G : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}, Measurable G → ∀ ω : ℝ,
      (∫⁻ y : EuclideanSpace ℝ (Fin (n - 1)), G (snocVec hn (y + v ω) ω)) =
        ∫⁻ y : EuclideanSpace ℝ (Fin (n - 1)), G (snocVec hn y ω) := fun hGm ω ↦
    (MeasureTheory.measurePreserving_add_right
      (volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))) (v ω)).lintegral_comp
      (hGm.comp ((continuous_snocVec hn).measurable.comp (measurable_id.prodMk measurable_const)))
  refine ⟨?_, ?_⟩
  · rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
      ← MeasureTheory.lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun ω hω ↦ ?_
    have hbd_y : (∫⁻ y : EuclideanSpace ℝ (Fin (n - 1)),
        ‖Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
          ((if ω ∈ Ioo a p then W ω * f₀ (snocVec hn (y + v ω) ω) else 0 : ℝ) : ℂ)‖ₑ) ≤
        ENNReal.ofReal C * (ENNReal.ofReal ((p - ω) ^ α) *
          ∫⁻ y : EuclideanSpace ℝ (Fin (n - 1)), ‖f₀ (snocVec hn (y + v ω) ω)‖ₑ) := by
      rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← MeasureTheory.lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y ↦ ?_
      simp only [hω, ↓reduceIte]
      rw [eNorm_mul, enorm_cexp_neg_inner_radon, one_mul, ← ofReal_norm, Complex.norm_real,
        ofReal_norm, eNorm_mul, Real.eNorm_eq_ofReal_abs]
      exact (mul_le_mul_of_nonneg_right (by
        rw [← ENNReal.ofReal_mul hC0]; exact ENNReal.ofReal_le_ofReal (hW_bd ω hω)) bot_le).trans_eq
        (mul_assoc _ _ _)
    exact hbd_y.trans_eq (by rw [hshift hf₀_meas.eNorm ω])
  · rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun ω hω ↦ ?_).trans hzero_p
    simp only [hω, ↓reduceIte]
    have hGω : Measurable (fun y : EuclideanSpace ℝ (Fin (n - 1)) ↦
        N.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (snocVec hn (y + v ω) ω)) :=
      (measurable_const.indicator hN_meas).comp
        (((continuous_snocVec hn).comp
          ((continuous_id.add continuous_const).prodMk continuous_const)).measurable)
    rw [MeasureTheory.lintegral_const_mul _ hGω,
      hshift (G := N.indicator 1) (measurable_const.indicator hN_meas) ω]

private lemma radon_volterra_bridge_setup {n q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q) {a b : ℝ}
    (_hab : a < b) {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hTU : volterraTriangle 0 a b ⊆ U)
    {ν : ℝ × ℝ → ℝ} (hC : ContDiffOn ℝ ⊤ ν U)
    {f₀ : EuclideanSpace ℝ (Fin n) → ℝ} {N : Set (EuclideanSpace ℝ (Fin n))}
    (hf₀_meas : Measurable f₀) (hf₀_int : Integrable f₀ volume)
    (hN_meas : MeasurableSet N) (hN_vol : volume N = 0)
    [DecidablePred (· ∈ volterraTriangle 0 a b)]
    [DecidablePred (· ∈ volterraOffDiag 0 a b)] :
    let α : ℝ := generalizedRadonAlpha n q
    let r : ℝ × ℝ → ℝ := fun x ↦ (x.1 - x.2) ^ ((q : ℝ) / 2) * ν x
    let r_piece : ℝ × ℝ → ℝ := fun x ↦ if x ∈ volterraTriangle 0 a b then r x else 0
    let d_piece : ℝ × ℝ → ℝ := fun x ↦ if x ∈ volterraOffDiag 0 a b then
      deriv (fun u ↦ (x.1 - u) ^ ((q : ℝ) / 2) * ν (x.1, u)) x.2 else 0
    Measurable r_piece ∧ Measurable d_piece ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ p ω, (p, ω) ∈ volterraTriangle 0 a b →
      |generalizedRadonK3 q ν (p, ω)| ≤ M) ∧
    ∀ᵐ p ∂(volume.restrict (Icc a b)),
      (p ∈ Ioo a b) ∧ (p ∈ Icc a b) ∧
      ((∫⁻ ω in Ioo a p, ENNReal.ofReal ((p - ω) ^ α) *
          ∫⁻ y : EuclideanSpace ℝ (Fin (n - 1)), ‖f₀ (snocVec (by omega) y ω)‖ₑ) < ⊤) ∧
      ((∫⁻ ω in Ioo a p, ENNReal.ofReal ((p - ω) ^ α) *
          ∫⁻ y : EuclideanSpace ℝ (Fin (n - 1)), N.indicator 1 (snocVec (by omega) y ω)) = 0) := by
  have hν' : HasSmoothOnVolterra a b ν := (HasSmoothOnVolterra_iff a b ν).mpr ⟨U, hU_open, hTU, hC⟩
  have hrm := measurable_r_piece q hν'
  have hdm := measurable_deriv_r_prod hU_open hC q a b hTU
  obtain ⟨M₀, hM₀⟩ := (isCompact_volterraTriangle 0 a b).exists_bound_of_continuousOn
    (generalizedRadonK3_continuousOn q hν')
  let G₁ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦ ‖f₀ x‖ₑ
  let g₁ : ℝ → ℝ≥0∞ := fun ω ↦ ∫⁻ y : EuclideanSpace ℝ (Fin (n - 1)), G₁ (snocVec (by omega) y ω)
  let G₀ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := N.indicator 1
  let g₀ : ℝ → ℝ≥0∞ := fun ω ↦ ∫⁻ y : EuclideanSpace ℝ (Fin (n - 1)), G₀ (snocVec (by omega) y ω)
  have hG₁m : Measurable G₁ := hf₀_meas.eNorm
  have hG₀m : Measurable G₀ := measurable_const.indicator hN_meas
  have hg₁m : Measurable g₁ :=
    (hG₁m.comp (continuous_snocVec (by omega)).measurable).lintegral_prod_left'
  have hg₀m : Measurable g₀ :=
    (hG₀m.comp (continuous_snocVec (by omega)).measurable).lintegral_prod_left'
  have hg₁_int : ∫⁻ ω in Icc a b, g₁ ω < ⊤ :=
    (setLIntegral_le_lintegral (Icc a b) g₁).trans_lt <| by
      rw [lintegral_snocVec_eq_radon (by omega) hG₁m]; exact hf₀_int.hasFiniteIntegral
  have hg₀_zero : ∫⁻ ω in Icc a b, g₀ ω = 0 := le_antisymm
    ((setLIntegral_le_lintegral _ _).trans_eq
      ((lintegral_snocVec_eq_radon (by omega) hG₀m).trans
        (by rw [lintegral_indicator_one hN_meas, hN_vol]))) bot_le
  obtain ⟨hfin_raw, hzero_raw⟩ := lintegral_Ioo_volterra_fin_zero
    (generalizedRadonAlpha_gt_neg_one hn hq) hg₁m hg₀m hg₁_int hg₀_zero
  refine ⟨hrm, hdm, ⟨max M₀ 0, le_max_right M₀ 0, fun p ω hpω ↦
    (Real.norm_eq_abs _ ▸ hM₀ (p, ω) hpω).trans (le_max_left M₀ 0)⟩, ?_⟩
  filter_upwards [ae_mem_Ioo_of_Icc_radon a b, ae_restrict_mem measurableSet_Icc,
    hfin_raw, hzero_raw] with p hp hp_Icc hfin_p hzero_p
  exact ⟨hp, hp_Icc, hfin_p, hzero_p⟩

private lemma integral_cexp_mul_snocVec_shift {n : ℕ} (hn : 1 ≤ n)
    (v ξ : EuclideanSpace ℝ (Fin (n - 1))) (w ω : ℝ) (f₀ : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∫ y : EuclideanSpace ℝ (Fin (n - 1)),
        Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
          ((w : ℂ) * (f₀ (snocVec hn (y + v) ω) : ℂ))) =
      Complex.exp ((⟪v, ξ⟫_ℝ : ℂ) * Complex.I) * ((w : ℂ) * partialFourierSlice hn f₀ ξ ω) := by
  rw [← MeasureTheory.integral_sub_right_eq_self _ v]
  have hsub : (fun y : EuclideanSpace ℝ (Fin (n - 1)) ↦
      Complex.exp (-((⟪y - v, ξ⟫_ℝ : ℂ) * Complex.I)) *
        ((w : ℂ) * (f₀ (snocVec hn ((y - v) + v) ω) : ℂ))) =
      fun y ↦ (Complex.exp ((⟪v, ξ⟫_ℝ : ℂ) * Complex.I) * (w : ℂ)) *
        (Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) * (f₀ (snocVec hn y ω) : ℂ)) := by
    ext y
    rw [sub_add_cancel, inner_sub_left,
      show Complex.exp (-(((⟪y, ξ⟫_ℝ - ⟪v, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)) =
        Complex.exp ((⟪v, ξ⟫_ℝ : ℂ) * Complex.I) *
        Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring]
    ring
  rw [hsub, integral_const_mul, partialFourierSlice_def]; ring

private lemma radon_fourier_bridge_measure {n q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q) {a b : ℝ}
    (hab : a < b) {ν : ℝ × ℝ → ℝ} (hν : HasSmoothOnVolterra a b ν)
    {f f₀ : EuclideanSpace ℝ (Fin n) → ℝ} {N : Set (EuclideanSpace ℝ (Fin n))}
    (hf₀_meas : Measurable f₀) (hf₀_int : Integrable f₀ volume) (hN_meas : MeasurableSet N)
    (hN_vol : volume N = 0) (hf_eq : ∀ x ∉ N, f x = f₀ x)
    (ξ : EuclideanSpace ℝ (Fin (n - 1)))
    {Ω : Type} [MeasurableSpace Ω] (μΩ : Measure Ω) [IsFiniteMeasure μΩ]
    (dir : Ω → EuclideanSpace ℝ (Fin (n - 1))) (hdir : Measurable dir)
    (hk1 : ∀ p ω, ω ≤ p →
      (∫ Θ : Ω, Complex.exp (((((p - ω) ^ ((q : ℝ) / 2) * ν (p, ω)) *
        ⟪dir Θ, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂μΩ) =
        (generalizedRadonK1 n q ν ξ (p, ω) : ℂ))
    (hradon_unfold : ∀ (g : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ)
        (y : EuclideanSpace ℝ (Fin (n - 1))),
      generalizedRadon hn a (fun x ↦ (x.1 - x.2) ^ ((q : ℝ) / 2) * ν x) g p y =
        ∫ Θ : Ω, (∫ ω in Icc a p,
          Real.sqrt (1 + (deriv (fun u ↦ (p - u) ^ ((q : ℝ) / 2) * ν (p, u)) ω) ^ 2) *
            ((p - ω) ^ ((q : ℝ) / 2) * ν (p, ω)) ^ (n - 2) *
            g (snocVec (by omega)
              (((p - ω) ^ ((q : ℝ) / 2) * ν (p, ω)) • dir Θ + y) ω)) ∂μΩ) :
    ∀ᵐ p ∂(volume.restrict (Icc a b)),
      (p ∈ Ioo a b) ∧
      ((∫ y : EuclideanSpace ℝ (Fin (n - 1)), Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
          (generalizedRadon hn a
            (fun x ↦ (x.1 - x.2) ^ ((q : ℝ) / 2) * ν x) f p y : ℂ)) =
        ∫ ω in Icc a p,
          ((p - ω) ^ generalizedRadonAlpha n q *
            generalizedRadonKernel n q ν ξ (p, ω) : ℝ) *
            partialFourierSlice (by omega : 1 ≤ n) f₀ ξ ω) := by
  classical
  let r : ℝ × ℝ → ℝ := fun x ↦ (x.1 - x.2) ^ ((q : ℝ) / 2) * ν x
  let α : ℝ := generalizedRadonAlpha n q
  obtain ⟨U, hU_open, hTU, hC⟩ := (HasSmoothOnVolterra_iff a b ν).mp hν
  let r_piece : ℝ × ℝ → ℝ := fun x ↦ if x ∈ volterraTriangle 0 a b then r x else 0
  let d_piece : ℝ × ℝ → ℝ := fun x ↦ if x ∈ volterraOffDiag 0 a b then
    deriv (fun u ↦ (x.1 - u) ^ ((q : ℝ) / 2) * ν (x.1, u)) x.2 else 0
  obtain ⟨hrm, hdm, ⟨M, hM0, hM_bd⟩, hp_all⟩ :=
    radon_volterra_bridge_setup hn hq hab hU_open hTU hC hf₀_meas hf₀_int hN_meas hN_vol
  let G₀ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := N.indicator 1
  obtain ⟨Mν₀, hMν₀⟩ := (isCompact_volterraTriangle 0 a b).exists_bound_of_continuousOn
    (hC.continuousOn.mono hTU)
  let Mν : ℝ := max Mν₀ 0
  have hMν0 : 0 ≤ Mν := le_max_right Mν₀ 0
  let C : ℝ := Mν ^ (n - 2) * M
  have hC0 : 0 ≤ C := mul_nonneg (pow_nonneg hMν0 _) hM0
  filter_upwards [hp_all] with p ⟨hp, hp_Icc, hfin_p, hzero_p⟩
  refine ⟨hp, ?_⟩
  let μp : Measure (Ω × ℝ) := μΩ.prod (volume.restrict (Icc a p))
  let W : ℝ → ℝ := fun ω ↦ Real.sqrt (1 + (d_piece (p, ω)) ^ 2) * (r_piece (p, ω)) ^ (n - 2)
  have hWm : Measurable W := ((measurable_const.add
    ((hdm.comp (measurable_const.prodMk measurable_id)).pow_const 2)).sqrt).mul
    ((hrm.comp (measurable_const.prodMk measurable_id)).pow_const (n - 2))
  have hW_bd : ∀ ω ∈ Ioo a p, |W ω| ≤ C * (p - ω) ^ α := fun ω hω ↦ by
    have htri : (p, ω) ∈ volterraTriangle 0 a b :=
      mem_volterraTriangle_zero.mpr ⟨hp_Icc.1, hp_Icc.2, hω.1.le, hω.2.le⟩
    have hoff : (p, ω) ∈ volterraOffDiag 0 a b := mem_volterraOffDiag.mpr ⟨htri, hω.2.ne'⟩
    have hwt := weight_mul_rpow_eq_k3 hU_open hC hn hq (hTU htri) hω.2
    dsimp only [W, d_piece, r_piece]; simp only [hoff, htri, ↓reduceIte]
    rw [show r (p, ω) = (p - ω) ^ ((q : ℝ) / 2) * ν (p, ω) from rfl, hwt,
      abs_mul, abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hω.2.le) _),
      abs_mul, abs_pow, mul_comm ((p - ω) ^ α)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
      ((Real.norm_eq_abs _ ▸ hMν₀ (p, ω) htri).trans (le_max_left Mν₀ 0)) _)
      (hM_bd p ω htri) (abs_nonneg _) (pow_nonneg hMν0 _))
      (Real.rpow_nonneg (sub_nonneg.mpr hω.2.le) _)
  let v : Ω → ℝ → EuclideanSpace ℝ (Fin (n - 1)) := fun Θ ω ↦ r_piece (p, ω) • dir Θ
  have hm_v : Measurable (fun q : Ω × ℝ ↦ v q.1 q.2) :=
    (hrm.comp (measurable_const.prodMk measurable_snd)).smul (hdir.comp measurable_fst)
  let F : EuclideanSpace ℝ (Fin (n - 1)) × (Ω × ℝ) → ℂ := fun q ↦
    Complex.exp (-((⟪q.1, ξ⟫_ℝ : ℂ) * Complex.I)) * ((if q.2.2 ∈ Ioo a p then
      W q.2.2 * f₀ (snocVec (by omega) (v q.2.1 q.2.2 + q.1) q.2.2) else 0 : ℝ) : ℂ)
  have hm_snoc : Measurable (fun z : EuclideanSpace ℝ (Fin (n - 1)) × (Ω × ℝ) ↦
      snocVec (by omega : 1 ≤ n) (z.1 + v z.2.1 z.2.2) z.2.2) :=
    (continuous_snocVec (by omega)).measurable.comp
      ((measurable_fst.add (hm_v.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
  have hm_exp : Measurable (fun y : EuclideanSpace ℝ (Fin (n - 1)) ↦
      Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I))) := Continuous.measurable (by fun_prop)
  have hm_F : Measurable F := (hm_exp.comp measurable_fst).mul <|
    Complex.continuous_ofReal.measurable.comp <|
      Measurable.ite (measurableSet_Ioo.preimage (measurable_snd.comp measurable_snd))
        ((hWm.comp (measurable_snd.comp measurable_snd)).mul (hf₀_meas.comp <| by
          simpa only [add_comm (v _ _)] using hm_snoc))
        measurable_const
  have hm_G : Measurable (fun z : EuclideanSpace ℝ (Fin (n - 1)) × (Ω × ℝ) ↦
      if z.2.2 ∈ Ioo a p then ENNReal.ofReal ((p - z.2.2) ^ α) *
        G₀ (snocVec (by omega) (z.1 + v z.2.1 z.2.2) z.2.2) else 0) :=
    Measurable.ite (measurableSet_Ioo.preimage (measurable_snd.comp measurable_snd))
      ((ENNReal.continuous_ofReal.measurable.comp
        ((measurable_const.sub (measurable_snd.comp measurable_snd)).pow_const α)).mul
        ((measurable_const.indicator hN_meas).comp hm_snoc))
      measurable_const
  have hpair : ∀ Θ : Ω,
      (∫⁻ ω in Icc a p, ∫⁻ y : EuclideanSpace ℝ (Fin (n - 1)), ‖F (y, (Θ, ω))‖ₑ) ≤
        ENNReal.ofReal C * (∫⁻ ω in Ioo a p, ENNReal.ofReal ((p - ω) ^ α) *
          ∫⁻ y : EuclideanSpace ℝ (Fin (n - 1)), ‖f₀ (snocVec (by omega) y ω)‖ₑ) ∧
      (∫⁻ ω in Icc a p, ∫⁻ y : EuclideanSpace ℝ (Fin (n - 1)),
        if ω ∈ Ioo a p then ENNReal.ofReal ((p - ω) ^ α) *
          G₀ (snocVec (by omega) (y + v Θ ω) ω) else 0) = 0 := fun Θ ↦ by
    simpa only [F, v, add_comm (v Θ _)] using
      radon_fiber_lintegral_le_and_null (by omega : 1 ≤ n) hC0 hW_bd (v Θ) hf₀_meas
        hN_meas hzero_p ξ
  have hint_F : Integrable F (volume.prod μp) := ⟨hm_F.aestronglyMeasurable, by
    rw [HasFiniteIntegral, MeasureTheory.lintegral_prod_symm _ hm_F.eNorm.aemeasurable]
    dsimp only [μp]
    rw [MeasureTheory.lintegral_prod _ hm_F.eNorm.lintegral_prod_left'.aemeasurable]
    exact lt_of_le_of_lt ((lintegral_mono fun Θ ↦ (hpair Θ).1).trans_eq (lintegral_const _))
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_p) (measure_lt_top _ _))⟩
  have hF_bd : ∀ᵐ y : EuclideanSpace ℝ (Fin (n - 1)), ∀ᵐ q : Ω × ℝ ∂μp,
      q.2 ∈ Ioo a p → snocVec (by omega : 1 ≤ n) (y + v q.1 q.2) q.2 ∉ N := by
    have h0_tot : (∫⁻ y : EuclideanSpace ℝ (Fin (n - 1)), ∫⁻ q : Ω × ℝ,
        (if q.2 ∈ Ioo a p then ENNReal.ofReal ((p - q.2) ^ α) *
          G₀ (snocVec (by omega) (y + v q.1 q.2) q.2) else 0) ∂μp) = 0 := by
      rw [MeasureTheory.lintegral_lintegral_swap hm_G.aemeasurable]
      dsimp only [μp]; rw [MeasureTheory.lintegral_prod _ hm_G.lintegral_prod_left'.aemeasurable]
      exact lintegral_eq_zero_of_ae_eq_zero (.of_forall fun Θ ↦ (hpair Θ).2)
    refine (lintegral_eq_zero_iff hm_G.lintegral_prod_right').mp h0_tot |>.mono fun y hy ↦
      (lintegral_eq_zero_iff (hm_G.comp (measurable_const.prodMk measurable_id))).mp hy |>.mono
        fun q hq0 hq_mem ↦ ?_
    simp only [Function.comp_apply, id_eq, Pi.zero_apply, hq_mem, ↓reduceIte] at hq0
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((p - q.2) ^ α) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr hq_mem.2) α)
    exact (mul_eq_zero.mp hq0).elim (fun h1 ↦ absurd h1 hpos.ne')
      fun h2 hxN ↦ by simp [G₀, hxN] at h2
  have hradon_eq : (fun y : EuclideanSpace ℝ (Fin (n - 1)) ↦
        Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) * (generalizedRadon hn a r f p y : ℂ)) =ᵐ[
        volume] fun y ↦ ∫ q : Ω × ℝ, F (y, q) ∂μp := by
    filter_upwards [hF_bd, hint_F.prod_right_ae] with y hy_N hy_int
    have hcast : ((∫ Θ : Ω, (∫ ω in Icc a p, Real.sqrt (1 + (deriv (fun u ↦ r (p, u)) ω) ^ 2) *
          (r (p, ω)) ^ (n - 2) * f (snocVec (by omega) (r (p, ω) • dir Θ + y) ω)) ∂μΩ : ℝ) : ℂ) =
        ∫ Θ : Ω, (∫ ω in Icc a p, ((Real.sqrt (1 + (deriv (fun u ↦ r (p, u)) ω) ^ 2) *
          (r (p, ω)) ^ (n - 2) * f (snocVec (by omega) (r (p, ω) • dir Θ + y) ω) : ℝ) : ℂ))
          ∂μΩ := by
      rw [coe_integral_eq]; exact integral_congr_ae (.of_forall fun Θ ↦ coe_integral_eq _ _)
    rw [hradon_unfold f p y, hcast, ← integral_const_mul]
    have hmul_in : (∫ Θ : Ω, Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) * (∫ ω in Icc a p,
          ((Real.sqrt (1 + (deriv (fun u ↦ r (p, u)) ω) ^ 2) * (r (p, ω)) ^ (n - 2) *
            f (snocVec (by omega) (r (p, ω) • dir Θ + y) ω) : ℝ) : ℂ)) ∂μΩ) =
        ∫ Θ : Ω, (∫ ω in Icc a p, F (y, (Θ, ω))) ∂μΩ := by
      refine integral_congr_ae ((MeasureTheory.Measure.ae_ae_of_ae_prod hy_N).mono fun Θ hΘ ↦ ?_)
      dsimp only; rw [← integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Icc.symm]
      conv_rhs => rw [setIntegral_congr_set Ioo_ae_eq_Icc.symm]
      refine setIntegral_congr_ae measurableSet_Ioo
        ((ae_imp_of_ae_restrict hΘ).mono fun ω hωN hω ↦ ?_)
      have htri : (p, ω) ∈ volterraTriangle 0 a b :=
        mem_volterraTriangle_zero.mpr ⟨hp_Icc.1, hp_Icc.2, hω.1.le, hω.2.le⟩
      have hoff : (p, ω) ∈ volterraOffDiag 0 a b := mem_volterraOffDiag.mpr ⟨htri, hω.2.ne'⟩
      have hnotN : snocVec (by omega : 1 ≤ n) (r (p, ω) • dir Θ + y) ω ∉ N := by
        have hmem := hωN ⟨hω.1.le, hω.2.le⟩ hω
        dsimp only [v] at hmem; simp only [r_piece, htri, ↓reduceIte] at hmem
        rwa [add_comm] at hmem
      dsimp only [F, W, v]
      simp only [hω, ↓reduceIte, r_piece, d_piece, hoff, htri, hf_eq _ hnotN]; push_cast; rfl
    rw [hmul_in, ← MeasureTheory.integral_prod (fun q ↦ F (y, q)) hy_int]
  rw [integral_congr_ae hradon_eq, MeasureTheory.integral_integral_swap hint_F,
    MeasureTheory.integral_prod_symm _ hint_F.integral_prod_right,
    setIntegral_congr_set Ioo_ae_eq_Icc.symm]
  conv_rhs => rw [setIntegral_congr_set Ioo_ae_eq_Icc.symm]
  refine setIntegral_congr_ae measurableSet_Ioo (.of_forall fun ω hω ↦ ?_)
  have htri : (p, ω) ∈ volterraTriangle 0 a b :=
    mem_volterraTriangle_zero.mpr ⟨hp_Icc.1, hp_Icc.2, hω.1.le, hω.2.le⟩
  have hoff : (p, ω) ∈ volterraOffDiag 0 a b := mem_volterraOffDiag.mpr ⟨htri, hω.2.ne'⟩
  have hswap : ∀ Θ : Ω, (∫ y : EuclideanSpace ℝ (Fin (n - 1)), F (y, (Θ, ω))) =
      Complex.exp (((r (p, ω) * ⟪dir Θ, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        ((Real.sqrt (1 + (deriv (fun u ↦ r (p, u)) ω) ^ 2) * (r (p, ω)) ^ (n - 2) : ℝ) : ℂ) *
        partialFourierSlice (by omega : 1 ≤ n) f₀ ξ ω := fun Θ ↦ by
    let u := r (p, ω) • dir Θ
    rw [show (fun y : EuclideanSpace ℝ (Fin (n - 1)) ↦ F (y, (Θ, ω))) = fun y ↦
        Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
          ((Real.sqrt (1 + (deriv (fun u ↦ r (p, u)) ω) ^ 2) * (r (p, ω)) ^ (n - 2) : ℝ) : ℂ) *
          (f₀ (snocVec (by omega) (y + u) ω) : ℂ) by
        ext y; dsimp only [F, W, v, u]
        simp only [hω, ↓reduceIte, r_piece, d_piece, htri, hoff, add_comm (r (p, ω) • _)]
        dsimp only [r]; push_cast; ring]
    simp_rw [mul_assoc]
    rw [integral_cexp_mul_snocVec_shift (by omega) u ξ _ ω f₀,
      show ⟪u, ξ⟫_ℝ = r (p, ω) * ⟪dir Θ, ξ⟫_ℝ by simp [u, real_inner_smul_left]]
  simp_rw [hswap, integral_mul_const]
  rw [hk1 p ω hω.2.le, generalizedRadonKernel_apply]
  have hwt := weight_mul_rpow_eq_k3 hU_open hC hn hq (hTU htri) hω.2
  dsimp only [r]; rw [← Complex.ofReal_mul, hwt]; push_cast; ring

private lemma integrable_radon_fourier_all {n q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q) {a b : ℝ}
    (hab : a < b) {ν : ℝ × ℝ → ℝ} (hν : HasSmoothOnVolterra a b ν)
    {f f₀ : EuclideanSpace ℝ (Fin n) → ℝ} {N : Set (EuclideanSpace ℝ (Fin n))}
    (hf₀_meas : Measurable f₀) (hf₀_int : Integrable f₀ volume) (hN_meas : MeasurableSet N)
    (hN_vol : volume N = 0) (hf_eq : ∀ x ∉ N, f x = f₀ x)
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) :
    ∀ᵐ p ∂(volume.restrict (Icc a b)),
      (p ∈ Ioo a b) ∧
      ((∫ y : EuclideanSpace ℝ (Fin (n - 1)), Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
          (generalizedRadon hn a
            (fun x ↦ (x.1 - x.2) ^ ((q : ℝ) / 2) * ν x) f p y : ℂ)) =
        ∫ ω in Icc a p,
          ((p - ω) ^ generalizedRadonAlpha n q *
            generalizedRadonKernel n q ν ξ (p, ω) : ℝ) *
            partialFourierSlice (by omega : 1 ≤ n) f₀ ξ ω) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have : IsFiniteMeasure (Measure.count : Measure Bool) := ⟨by simp⟩
    refine radon_fourier_bridge_measure (le_refl 2) hq hab hν hf₀_meas hf₀_int hN_meas hN_vol hf_eq
      ξ (Measure.count : Measure Bool) (fun b : Bool ↦ finOneEquivReal.symm (if b then -1 else 1))
      (measurable_of_finite _) (fun p ω hωp ↦ ?_) fun g p y ↦ ?_
    · rw [MeasureTheory.integral_fintype Integrable.of_finite, Fintype.sum_bool]
      have hk := two_exp_integral_eq_k1 hq ν ξ hωp
      rw [Finset.sum_insert (by norm_num), Finset.sum_singleton] at hk
      simpa [Measure.real_def, Measure.count_singleton] using hk
    · rw [generalizedRadon_two, MeasureTheory.integral_fintype Integrable.of_finite,
        Fintype.sum_bool, Finset.sum_insert (by norm_num), Finset.sum_singleton]
      have hvec : ∀ (c ω : ℝ),
          ((p - ω) ^ ((q : ℝ) / 2) * ν (p, ω)) • finOneEquivReal.symm c + y =
          y + finOneEquivReal.symm (c * ((p - ω) ^ ((q : ℝ) / 2) * ν (p, ω))) := fun c ω ↦ by
        rw [add_comm]; congr 1; ext i; simp [finOneEquivReal_symm_apply, mul_comm]
      simp_rw [hvec]
      simp [Measure.real_def]
  · have : IsFiniteMeasure (volume.toSphere :
        Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)) :=
      ⟨by rw [TauCeti.toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top⟩
    exact radon_fourier_bridge_measure hn hq hab hν hf₀_meas hf₀_int hN_meas hN_vol hf_eq ξ
      volume.toSphere Subtype.val continuous_subtype_val.measurable
      (fun p ω hωp ↦ sphere_exp_integral_eq_k1 hn3 hq ν ξ hωp)
      fun g p y ↦ generalizedRadon_of_three_le hn3 a _ g p y

private lemma complex_mul_partialFourierSlice_re_im_radon {n : ℕ} (hn : 1 ≤ n)
    {a b : ℝ} {f f₀ : EuclideanSpace ℝ (Fin n) → ℝ} {W : ℝ × ℝ → ℝ}
    {lhs : ℝ → ℂ} {ξ : EuclideanSpace ℝ (Fin (n - 1))}
    (hslice_eq : partialFourierSlice hn f₀ ξ =ᵐ[volume.restrict (Icc a b)]
      partialFourierSlice hn f ξ)
    (hmain : ∀ᵐ p ∂(volume.restrict (Icc a b)), lhs p = ∫ ω in Icc a p,
      (W (p, ω) : ℂ) * partialFourierSlice hn f₀ ξ ω)
    (hint_re : ∀ᵐ p ∂(volume.restrict (Icc a b)), IntegrableOn
      (fun ω ↦ W (p, ω) * (partialFourierSlice hn f₀ ξ ω).re) (Icc a p) volume)
    (hint_im : ∀ᵐ p ∂(volume.restrict (Icc a b)), IntegrableOn
      (fun ω ↦ W (p, ω) * (partialFourierSlice hn f₀ ξ ω).im) (Icc a p) volume) :
    (fun p ↦ (lhs p).re) =ᵐ[volume.restrict (Icc a b)] (fun p ↦ ∫ ω in Icc a p,
      W (p, ω) * (partialFourierSlice hn f ξ ω).re) ∧
    (fun p ↦ (lhs p).im) =ᵐ[volume.restrict (Icc a b)] (fun p ↦ ∫ ω in Icc a p,
      W (p, ω) * (partialFourierSlice hn f ξ ω).im) := by
  have hint_c : ∀ᵐ p ∂(volume.restrict (Icc a b)), IntegrableOn
      (fun ω ↦ (W (p, ω) : ℂ) * partialFourierSlice hn f₀ ξ ω) (Icc a p) volume := by
    filter_upwards [hint_re, hint_im] with p hre him
    rw [show (fun ω ↦ (W (p, ω) : ℂ) * partialFourierSlice hn f₀ ξ ω) = fun ω ↦
        ((W (p, ω) * (partialFourierSlice hn f₀ ξ ω).re : ℝ) : ℂ) +
          ((W (p, ω) * (partialFourierSlice hn f₀ ξ ω).im : ℝ) : ℂ) * Complex.I by
      ext ω; apply Complex.ext <;> simp]
    exact hre.ofReal.add (him.ofReal.mul_const Complex.I)
  refine ⟨?_, ?_⟩ <;> filter_upwards [ae_restrict_mem measurableSet_Icc, hmain, hint_c] with
      p hp hp_eq hp_int
  · rw [hp_eq, ← RCLike.re_eq_complex_re, ← integral_re hp_int]
    exact setIntegral_congr_ae measurableSet_Icc ((ae_imp_of_ae_restrict hslice_eq).mono
      fun _ hω hωs ↦ by simp [hω ⟨hωs.1, hωs.2.trans hp.2⟩])
  · rw [hp_eq, ← RCLike.im_eq_complex_im, ← integral_im hp_int]
    exact setIntegral_congr_ae measurableSet_Icc ((ae_imp_of_ae_restrict hslice_eq).mono
      fun _ hω hωs ↦ by simp [hω ⟨hωs.1, hωs.2.trans hp.2⟩])

/-- A.e. linearity of `partialFourierSlice` under subtraction of `IsL2CompactSupportOn`
functions. -/
theorem partialFourierSlice_sub_radon {n : ℕ} (hn : 1 ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin n))} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : IsL2CompactSupportOn S f₁) (hf₂ : IsL2CompactSupportOn S f₂)
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) :
    ∀ᵐ ω ∂volume, partialFourierSlice hn (f₁ - f₂) ξ ω =
      partialFourierSlice hn f₁ ξ ω - partialFourierSlice hn f₂ ξ ω := by
  filter_upwards [integrable_slice_ae hn hf₁, integrable_slice_ae hn hf₂] with ω h1 h2
  have hint : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, Integrable (fun y ↦ g (snocVec hn y ω)) volume →
      Integrable (fun y ↦ Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) * (g (snocVec hn y ω) : ℂ))
        volume := fun g hg ↦ hg.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable))
    (.of_forall fun y ↦ by
      rw [norm_mul, show ‖Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I))‖ = 1 by
        simpa [← neg_mul] using Complex.norm_exp_ofReal_mul_I (-⟪y, ξ⟫_ℝ),
        one_mul, Complex.norm_real])
  simp only [partialFourierSlice_def, Pi.sub_apply, Complex.ofReal_sub, mul_sub]
  exact integral_sub (hint f₁ h1.1) (hint f₂ h2.1)

/-- **Fourier-slice reduction**: for `2 ≤ n`, `0 ≤ a < b`, `1 ≤ q`,
`HasSmoothOnVolterra a b ν`, `f ∈ L^2_c({a ≤ x_n ≤ b})`, and `ξ ∈ ℝ^{n-1}`, the real and
imaginary parts of `p ↦ ∫ y, exp (-i ⟪y, ξ⟫) * \mathcal{R} f (p, y)` match
`generalizedAbelOperator 0 a b (generalizedRadonAlpha n q) (generalizedRadonKernel n q ν ξ)`
on `(partialFourierSlice f ξ ·).re` and `.im` almost everywhere on `[a, b]`. -/
theorem partialFourier_generalizedRadon_eq {n q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q) {a b : ℝ}
    (hab : a < b) {ν : ℝ × ℝ → ℝ} (hν : HasSmoothOnVolterra a b ν)
    (hdiag : ∀ p ∈ Icc a b, ν (p, p) ≠ 0) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsL2CompactSupportOn (slabSet (by omega) a b) f)
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) :
    (fun p ↦ (∫ y : EuclideanSpace ℝ (Fin (n - 1)), Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
        (generalizedRadon hn a (fun x ↦ (x.1 - x.2) ^ ((q : ℝ) / 2) * ν x) f p y : ℂ)).re) =ᵐ[
        volume.restrict (Icc a b)]
      generalizedAbelOperator 0 a b (generalizedRadonAlpha n q) (generalizedRadonKernel n q ν ξ)
        (fun ω ↦ (partialFourierSlice (by omega) f ξ ω).re) ∧
    (fun p ↦ (∫ y : EuclideanSpace ℝ (Fin (n - 1)), Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
        (generalizedRadon hn a (fun x ↦ (x.1 - x.2) ^ ((q : ℝ) / 2) * ν x) f p y : ℂ)).im) =ᵐ[
        volume.restrict (Icc a b)]
      generalizedAbelOperator 0 a b (generalizedRadonAlpha n q) (generalizedRadonKernel n q ν ξ)
        (fun ω ↦ (partialFourierSlice (by omega) f ξ ω).im) := by
  obtain ⟨f₀, N, hf₀_meas, _, hf₀_ae, hf₀_int, hN_meas, hN_vol, _, hf_eq⟩ :=
    exists_measurable_slab_rep_radon (by omega : 1 ≤ n) hf
  have hslice_eq : partialFourierSlice (by omega : 1 ≤ n) f₀ ξ =ᵐ[volume.restrict (Icc a b)]
      partialFourierSlice (by omega : 1 ≤ n) f ξ :=
    ae_restrict_of_ae (partialFourierSlice_f0_eq_ae_radon (by omega) hf hf₀_int hf₀_ae ξ)
  have hmain : ∀ᵐ p ∂(volume.restrict (Icc a b)),
      (∫ y : EuclideanSpace ℝ (Fin (n - 1)), Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
          (generalizedRadon hn a (fun x ↦ (x.1 - x.2) ^ ((q : ℝ) / 2) * ν x) f p y : ℂ)) =
        ∫ ω in Icc a p,
          ((fun x : ℝ × ℝ ↦ (x.1 - x.2) ^ generalizedRadonAlpha n q *
            generalizedRadonKernel n q ν ξ x) (p, ω) : ℂ) *
            partialFourierSlice (by omega : 1 ≤ n) f₀ ξ ω :=
    (integrable_radon_fourier_all hn hq hab hν hf₀_meas hf₀_int hN_meas hN_vol hf_eq ξ).mono
      fun _ h ↦ h.2
  have hKc : ContinuousOn (generalizedRadonKernel n q ν ξ) (volterraTriangle 0 a b) :=
    (hasSmoothVolterraDerivs_generalizedRadonKernel n q hν hdiag 0 ξ).continuousOn
  have hα : -1 < generalizedRadonAlpha n q := generalizedRadonAlpha_gt_neg_one hn hq
  have hr2 := (memLp_generalizedAbelOperator (Or.inl rfl) hab.le hα hKc
    ((memLp_partialFourierSlice_re (by omega : 1 ≤ n) a b hf ξ).ae_eq
      (hslice_eq.symm.mono fun _ h ↦ congrArg Complex.re h))).1
  have hi2 := (memLp_generalizedAbelOperator (Or.inl rfl) hab.le hα hKc
    ((memLp_partialFourierSlice_im (by omega : 1 ≤ n) a b hf ξ).ae_eq
      (hslice_eq.symm.mono fun _ h ↦ congrArg Complex.im h))).1
  have h1 := complex_mul_partialFourierSlice_re_im_radon (by omega : 1 ≤ n)
    (W := fun x : ℝ × ℝ ↦
      (x.1 - x.2) ^ generalizedRadonAlpha n q * generalizedRadonKernel n q ν ξ x)
    hslice_eq hmain
    (hr2.mono fun p h ↦ by simpa only [volterraSlice_zero, one_mul, pow_zero] using h)
    (hi2.mono fun p h ↦ by simpa only [volterraSlice_zero, one_mul, pow_zero] using h)
  refine ⟨h1.1.mono fun p hp ↦ ?_, h1.2.mono fun p hp ↦ ?_⟩ <;>
    simpa [generalizedAbelOperator_apply, volterraSlice_zero] using hp

end Papers.arxiv_2306_08180

end
end
