module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruofan Wu, Jiawei Qiao, Mingzhe Wu, Wen Yu,
   Ming Zheng, Tengfei Liu, Tianyi Zhang, Weiqiang Wang, "Neural Frailty Machine: Beyond
   proportional hazard assumption in neural survival regressions", arXiv:2303.10358 (v1),
   https://arxiv.org/abs/2303.10358. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10358.Defs
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.Topology.Order.ProjIcc

/-!
# Likelihood Bounds, Joint Observation Measures, and KL–Hellinger Separation

Formalizes the canonical joint covariate–censored probability measures (`fnObsMeasure`,
`pfObsMeasure`), continuity and measurability of observed log-likelihoods on `obsSupport`,
Appendix B.2 Technical Lemmas B.1–B.4 (`abs_pfLogLik_le`, `abs_fnLogLik_le`, `abs_pfLogLik_sub_le`,
`abs_fnLogLik_sub_le`) plus exponential half-likelihood bounds, and Steps 1, 2, and 4 of Theorems
4.6–4.7 (KL–Hellinger separation with sharp constant `1`, second-moment Hellinger upper bound,
and Cauchy–Schwarz bias bound).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_10358

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Support Domains, Continuity, Measurability, and Joint Observation Measures -/

section DomainsAndMeasures

/-- The support `(Icc 0 τ × univ) × [-1, 1]^d` of observed survival triples `(T, δ, Z)`. -/
def obsSupport (d : ℕ) (τ : ℝ) : Set ((ℝ × Bool) × EuclideanSpace ℝ (Fin d)) :=
  (Set.Icc 0 τ ×ˢ Set.univ) ×ˢ unitCovariateBox d
theorem obsSupport_def (d : ℕ) (τ : ℝ) :
    obsSupport d τ = (Set.Icc 0 τ ×ˢ Set.univ) ×ˢ unitCovariateBox d := by rfl
@[simp] theorem mem_obsSupport_iff {d : ℕ} {τ : ℝ}
    {obs : (ℝ × Bool) × EuclideanSpace ℝ (Fin d)} :
    obs ∈ obsSupport d τ ↔ obs.1.1 ∈ Set.Icc 0 τ ∧ obs.2 ∈ unitCovariateBox d := by
  rw [obsSupport_def]; simp [and_comm]
theorem jointBox_eq_prod (d : ℕ) (τ : ℝ) :
    jointBox d τ = Set.Icc 0 τ ×ˢ unitCovariateBox d := by ext p; rw [mem_jointBox_iff]; rfl
theorem isCompact_jointBox (d : ℕ) (τ : ℝ) : IsCompact (jointBox d τ) :=
  (jointBox_eq_prod d τ).symm ▸ isCompact_Icc.prod (isCompact_unitCovariateBox d)
theorem measurableSet_jointBox (d : ℕ) (τ : ℝ) : MeasurableSet (jointBox d τ) :=
  (jointBox_eq_prod d τ).symm ▸ measurableSet_Icc.prod (measurableSet_unitCovariateBox d)
theorem measurableSet_obsSupport (d : ℕ) (τ : ℝ) : MeasurableSet (obsSupport d τ) :=
  (obsSupport_def d τ).symm ▸
    (measurableSet_Icc.prod MeasurableSet.univ).prod (measurableSet_unitCovariateBox d)

scoped instance compactSpace_unitCovariateBox (d : ℕ) : CompactSpace (unitCovariateBox d) :=
  isCompact_iff_compactSpace.mp (isCompact_unitCovariateBox d)
scoped instance compactSpace_jointBox (d : ℕ) (τ : ℝ) : CompactSpace (jointBox d τ) :=
  isCompact_iff_compactSpace.mp (isCompact_jointBox d τ)

theorem pfCumBaseHazard_le_mul_exp {h : ℝ → ℝ} {t τ M_h : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ)
    (hM : ∀ s ∈ Set.Icc 0 τ, h s ≤ M_h) : pfCumBaseHazard h t ≤ τ * Real.exp M_h := by
  rw [pfCumBaseHazard_def]
  by_cases hint : IntervalIntegrable (fun s ↦ Real.exp (h s)) volume 0 t
  · calc ∫ s in (0 : ℝ)..t, Real.exp (h s) ≤ ∫ _ in (0 : ℝ)..t, Real.exp M_h :=
          intervalIntegral.integral_mono_on ht0 hint intervalIntegrable_const
            fun s hs ↦ Real.exp_le_exp.mpr (hM s ⟨hs.1, hs.2.trans htτ⟩)
      _ ≤ τ * Real.exp M_h := by simp [mul_le_mul_of_nonneg_right htτ (Real.exp_pos _).le]
  · rw [intervalIntegral.integral_undef hint]; exact mul_nonneg (ht0.trans htτ) (Real.exp_pos _).le

theorem fnCumHazard_le_mul_exp {d : ℕ} {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {t τ M_ν : ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (ht0 : 0 ≤ t) (htτ : t ≤ τ)
    (hM : ∀ s ∈ Set.Icc 0 τ, ν (s, z) ≤ M_ν) : fnCumHazard ν t z ≤ τ * Real.exp M_ν := by
  rw [fnCumHazard_def, ← pfCumBaseHazard_def (fun s ↦ ν (s, z)) t]
  exact pfCumBaseHazard_le_mul_exp ht0 htτ hM

theorem continuousOn_pfCumBaseHazard {h : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hc : ContinuousOn h (Set.Icc 0 τ)) : ContinuousOn (pfCumBaseHazard h) (Set.Icc 0 τ) :=
  fun _ ht ↦ (hasDerivWithinAt_pfCumBaseHazard hτ hc ht).continuousWithinAt

private lemma continuousOn_slice {d : ℕ} {τ : ℝ} {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hν : ContinuousOn ν (jointBox d τ)) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ unitCovariateBox d) : ContinuousOn (fun s ↦ ν (s, z)) (Set.Icc 0 τ) :=
  hν.comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hs ↦ mem_jointBox_iff.mpr ⟨hs, hz⟩

private lemma continuousOn_pfSum {d : ℕ} {τ : ℝ} {h : ℝ → ℝ} {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : ContinuousOn h (Set.Icc 0 τ)) (hm : ContinuousOn m (unitCovariateBox d)) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ h p.1 + m p.2) (jointBox d τ) :=
  (hc.comp continuousOn_fst fun _ hq ↦ (mem_jointBox_iff.mp hq).1).add
    (hm.comp continuousOn_snd fun _ hq ↦ (mem_jointBox_iff.mp hq).2)

theorem continuousOn_fnCumHazard {d : ℕ} {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hν : ContinuousOn ν (jointBox d τ)) :
    ContinuousOn (fun p ↦ fnCumHazard ν p.1 p.2) (jointBox d τ) := by
  let g : jointBox d τ → ℝ → ℝ := fun p s ↦ Real.exp (ν ((Set.projIcc 0 τ hτ s : ℝ), p.1.2))
  have hg_c : Continuous g.uncurry := Real.continuous_exp.comp
    ((continuousOn_iff_continuous_domRestrict.mp hν).comp (Continuous.subtype_mk
      ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
      fun ⟨p, s⟩ ↦ mem_jointBox_iff.mpr ⟨(Set.projIcc 0 τ hτ s).2, (mem_jointBox_iff.mp p.2).2⟩))
  have hcont : Continuous fun p : jointBox d τ ↦ ∫ s in (0 : ℝ)..p.1.1, g p s :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hg_c
      (continuous_fst.comp continuous_subtype_val)
  refine continuousOn_iff_continuous_domRestrict.mpr (hcont.congr fun p ↦ ?_)
  change (∫ s in (0 : ℝ)..p.1.1, g p s) = fnCumHazard ν p.1.1 p.1.2
  rw [fnCumHazard_def]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  dsimp only [g]; rw [Set.projIcc_of_mem hτ
    (Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hτ) (mem_jointBox_iff.mp p.2).1 hs)]

private lemma continuousOn_fnLogLik_bool {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ} (hθ : θ ∈ Θ) (hτ : 0 ≤ τ)
    (hν : ContinuousOn ν (jointBox d τ))
    (hg : ∀ z ∈ unitCovariateBox d, ContinuousOn (F.g θ) (Set.Icc 0 (fnCumHazard ν τ z)))
    (b : Bool) : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fnLogLik F ν θ ((p.1, b), p.2)) (jointBox d τ) := by
  have hne : (unitCovariateBox d).Nonempty :=
    ⟨0, mem_unitCovariateBox_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hΛ_c := continuousOn_fnCumHazard hτ hν
  obtain ⟨z_m, hz_m, hmax⟩ := (isCompact_unitCovariateBox d).exists_isMaxOn hne
    (hΛ_c.comp (continuous_const.prodMk continuous_id).continuousOn
      fun z hz ↦ mem_jointBox_iff.mpr ⟨Set.right_mem_Icc.mpr hτ, hz⟩)
  have hmaps : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fnCumHazard ν p.1 p.2)
      (jointBox d τ) (Set.Icc 0 (fnCumHazard ν τ z_m)) := fun p hp ↦
    ⟨fnCumHazard_nonneg ν (mem_jointBox_iff.mp hp).1.1 p.2, (fnCumHazard_mono ν
      (mem_jointBox_iff.mp hp).1.1 (mem_jointBox_iff.mp hp).1.2 p.2
      (continuousOn_slice hν (mem_jointBox_iff.mp hp).2)).trans (hmax (mem_jointBox_iff.mp hp).2)⟩
  have hG_c : ContinuousOn (fun p ↦ F.G θ (fnCumHazard ν p.1 p.2)) (jointBox d τ) :=
    (show ContinuousOn (F.G θ) (Set.Icc 0 (fnCumHazard ν τ z_m)) from fun x hx ↦
      (F.hasDerivWithinAt_G θ hθ x hx.1).continuousWithinAt.mono Set.Icc_subset_Ici_self).comp
      hΛ_c hmaps
  cases b
  · simpa [fnLogLik_false] using hG_c.neg
  · have hlog := ContinuousOn.log ((hg z_m hz_m).comp hΛ_c hmaps) fun p hp ↦
      (F.g_pos θ hθ _ (fnCumHazard_nonneg ν (mem_jointBox_iff.mp hp).1.1 p.2)).ne'
    exact ((hlog.add hν).sub hG_c).congr fun p _ ↦ by simp [fnLogLik_true]

theorem measurable_fnCumHazard {d : ℕ} {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hν : Measurable ν) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fnCumHazard ν p.1 p.2) := by
  have hm (S : Set ((ℝ × EuclideanSpace ℝ (Fin d)) × ℝ)) (hS : MeasurableSet S) :
      Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ∫ s, S.indicator (fun q ↦ Real.exp (ν (q.2, q.1.2))) (p, s) ∂volume := by
    let G : (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ → ℝ :=
      fun p s ↦ S.indicator (fun q ↦ Real.exp (ν (q.2, q.1.2))) (p, s)
    have hG : Measurable (Function.uncurry G) := (Real.continuous_exp.measurable.comp
      (hν.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).indicator hS
    exact hG.stronglyMeasurable.integral_prod_right.measurable
  have hpos := hm {q | 0 < q.2 ∧ q.2 ≤ q.1.1} ((measurableSet_lt measurable_const
    measurable_snd).inter (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst)))
  have hneg := hm {q | q.1.1 < q.2 ∧ q.2 ≤ 0} ((measurableSet_lt
    (measurable_fst.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const))
  convert hpos.sub hneg using 1; ext ⟨t, z⟩
  simp only [Pi.sub_apply, fnCumHazard_def, intervalIntegral]
  congr 1 <;> rw [← integral_indicator measurableSet_Ioc] <;>
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  · by_cases h : 0 < s ∧ s ≤ t <;> simp [Set.indicator, Set.mem_Ioc, h]
  · by_cases h : t < s ∧ s ≤ 0 <;> simp [Set.indicator, Set.mem_Ioc, h]

theorem measurable_pfCumBaseHazard {h : ℝ → ℝ} (hh : Measurable h) :
    Measurable (pfCumBaseHazard h) := by
  rw [show pfCumBaseHazard h =
      fun t ↦ fnCumHazard (fun p : ℝ × EuclideanSpace ℝ (Fin 0) ↦ h p.1) t 0 by
    ext t; simp [pfCumBaseHazard_def, fnCumHazard_def]]
  exact (measurable_fnCumHazard (hh.comp measurable_fst)).comp
    (measurable_id.prodMk measurable_const)

theorem measurable_fnLogLik {d : ℕ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ}
    (hG : Measurable (F.G θ)) (hg : Measurable (F.g θ)) (hν : Measurable ν) :
    Measurable (fnLogLik F ν θ) := by
  rw [show fnLogLik F ν θ = fun obs ↦
      (if obs.1.2 then Real.log (F.g θ (fnCumHazard ν obs.1.1 obs.2)) + ν (obs.1.1, obs.2)
        else 0) - F.G θ (fnCumHazard ν obs.1.1 obs.2) from funext (fnLogLik_def F ν θ)]
  have hproj : Measurable fun obs : (ℝ × Bool) × EuclideanSpace ℝ (Fin d) ↦ (obs.1.1, obs.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hΛ : Measurable fun obs : (ℝ × Bool) × EuclideanSpace ℝ (Fin d) ↦
      fnCumHazard ν obs.1.1 obs.2 := (measurable_fnCumHazard hν).comp hproj
  have hbt : MeasurableSet {obs : (ℝ × Bool) × EuclideanSpace ℝ (Fin d) | obs.1.2 = true} :=
    (measurableSet_singleton true).preimage (measurable_snd.comp measurable_fst)
  exact (Measurable.ite hbt ((Real.measurable_log.comp (hg.comp hΛ)).add (hν.comp hproj))
    measurable_const).sub (hG.comp hΛ)

theorem measurable_pfLogLik {d : ℕ} {Θ : Set ℝ} (F : FrailtyFamily Θ) {h : ℝ → ℝ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ} (hG : Measurable (F.G θ))
    (hg : Measurable (F.g θ)) (hh : Measurable h) (hm : Measurable m) :
    Measurable (pfLogLik F h m θ) := by
  rw [show pfLogLik F h m θ = fnLogLik F (fun p ↦ h p.1 + m p.2) θ from
    funext (pfLogLik_eq_fnLogLik F h m θ)]
  exact measurable_fnLogLik F hG hg ((hh.comp measurable_fst).add (hm.comp measurable_snd))

theorem measurable_indicator_obsSupport_fnLogLik {d : ℕ} {τ : ℝ} {Θ : Set ℝ}
    (F : FrailtyFamily Θ) {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ}
    (hθ : θ ∈ Θ) (hτ : 0 ≤ τ) (hν : ContinuousOn ν (jointBox d τ))
    (hg : ∀ z ∈ unitCovariateBox d, ContinuousOn (F.g θ) (Set.Icc 0 (fnCumHazard ν τ z))) :
    Measurable ((obsSupport d τ).indicator (fnLogLik F ν θ)) := by
  classical
  have hm_b (b : Bool) : Measurable ((jointBox d τ).indicator
      fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fnLogLik F ν θ ((p.1, b), p.2)) := by
    rw [show (jointBox d τ).indicator (fun p ↦ fnLogLik F ν θ ((p.1, b), p.2)) =
        (jointBox d τ).piecewise (fun p ↦ fnLogLik F ν θ ((p.1, b), p.2)) (fun _ ↦ 0) by
      ext p; by_cases hp : p ∈ jointBox d τ <;> simp [Set.indicator, Set.piecewise, hp]]
    exact (continuousOn_fnLogLik_bool F hθ hτ hν hg b).measurable_piecewise
      continuousOn_const (measurableSet_jointBox d τ)
  rw [show (obsSupport d τ).indicator (fnLogLik F ν θ) = fun obs ↦ if obs.1.2 then
      (jointBox d τ).indicator (fun p ↦ fnLogLik F ν θ ((p.1, true), p.2)) (obs.1.1, obs.2) else
      (jointBox d τ).indicator (fun p ↦ fnLogLik F ν θ ((p.1, false), p.2)) (obs.1.1, obs.2) by
    ext ⟨⟨t, b⟩, z⟩
    have hmem : ((t, b), z) ∈ obsSupport d τ ↔ (t, z) ∈ jointBox d τ := by
      simp [mem_obsSupport_iff, mem_jointBox_iff]
    cases b <;> by_cases hz : (t, z) ∈ jointBox d τ <;> simp [Set.indicator, hmem.mpr, hz, hmem]]
  have hbt : MeasurableSet {obs : (ℝ × Bool) × EuclideanSpace ℝ (Fin d) | obs.1.2 = true} :=
    (measurableSet_singleton true).preimage (measurable_snd.comp measurable_fst)
  have hproj : Measurable fun obs : (ℝ × Bool) × EuclideanSpace ℝ (Fin d) ↦ (obs.1.1, obs.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  exact Measurable.ite hbt ((hm_b true).comp hproj) ((hm_b false).comp hproj)

theorem measurable_indicator_obsSupport_pfLogLik {d : ℕ} {τ : ℝ} {Θ : Set ℝ}
    (F : FrailtyFamily Θ) {h : ℝ → ℝ} {m : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ}
    (hθ : θ ∈ Θ) (hτ : 0 ≤ τ) (hc : ContinuousOn h (Set.Icc 0 τ))
    (hm : ContinuousOn m (unitCovariateBox d)) (hg : ∀ z ∈ unitCovariateBox d,
      ContinuousOn (F.g θ) (Set.Icc 0 (Real.exp (m z) * pfCumBaseHazard h τ))) :
    Measurable ((obsSupport d τ).indicator (pfLogLik F h m θ)) := by
  rw [show (obsSupport d τ).indicator (pfLogLik F h m θ) =
      (obsSupport d τ).indicator (fnLogLik F (fun p ↦ h p.1 + m p.2) θ) from by
    ext obs; simp [Set.indicator, pfLogLik_eq_fnLogLik]]
  exact measurable_indicator_obsSupport_fnLogLik F hθ hτ (continuousOn_pfSum hc hm)
    fun z hz ↦ by rw [← pfCumBaseHazard_mul_eq_fnCumHazard]; exact hg z hz

section ObsMeasures

variable {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ) (C : CensoringKernel d τ)

private lemma ae_mem_Icc_censoredRef (τ : ℝ) :
    ∀ᵐ r ∂(censoredRefMeasure τ), r.1 ∈ Set.Icc 0 τ :=
  censoredRefMeasure_def τ ▸
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)

private lemma measurable_indicator_fnCondDensity {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ}
    (hθ : θ ∈ Θ) (hτ : 0 ≤ τ) (hν : ContinuousOn ν (jointBox d τ))
    (hg : ∀ z ∈ unitCovariateBox d, ContinuousOn (F.g θ) (Set.Icc 0 (fnCumHazard ν τ z))) :
    Measurable ((obsSupport d τ).indicator
      fun obs : (ℝ × Bool) × EuclideanSpace ℝ (Fin d) ↦ fnCondDensity F C ν θ obs.2 obs.1) := by
  classical
  rw [show ((obsSupport d τ).indicator
      fun obs : (ℝ × Bool) × EuclideanSpace ℝ (Fin d) ↦ fnCondDensity F C ν θ obs.2 obs.1) =
      fun obs ↦ if obs ∈ obsSupport d τ then
        Real.exp ((obsSupport d τ).indicator (fnLogLik F ν θ) obs) *
          (if obs.1.2 then C.S_C obs.2 obs.1.1 else C.f_C obs.2 obs.1.1) else 0 by
    ext obs; by_cases hobs : obs ∈ obsSupport d τ <;>
      simp [Set.indicator, hobs, fnCondDensity_def, Prod.mk.eta]]
  have hbt : MeasurableSet {obs : (ℝ × Bool) × EuclideanSpace ℝ (Fin d) | obs.1.2 = true} :=
    (measurableSet_singleton true).preimage (measurable_snd.comp measurable_fst)
  have hproj : Measurable fun obs : (ℝ × Bool) × EuclideanSpace ℝ (Fin d) ↦ (obs.2, obs.1.1) :=
    measurable_snd.prodMk (measurable_fst.comp measurable_fst)
  have hw : Measurable fun obs : (ℝ × Bool) × EuclideanSpace ℝ (Fin d) ↦
      if obs.1.2 then C.S_C obs.2 obs.1.1 else C.f_C obs.2 obs.1.1 :=
    Measurable.ite hbt (C.measurable_S_C.comp hproj) (C.measurable_f_C.comp hproj)
  exact Measurable.ite (measurableSet_obsSupport d τ) ((Real.continuous_exp.measurable.comp
    (measurable_indicator_obsSupport_fnLogLik F hθ hτ hν hg)).mul hw) measurable_const

variable (P_Z : Measure (EuclideanSpace ℝ (Fin d)))

/-- Joint distribution of `(T, δ, Z)` in the FN scheme w.r.t. `(censoredRefMeasure τ).prod P_Z`. -/
def fnObsMeasure (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ) :
    Measure ((ℝ × Bool) × EuclideanSpace ℝ (Fin d)) :=
  ((censoredRefMeasure τ).prod P_Z).withDensity
    fun obs ↦ ENNReal.ofReal (fnCondDensity F C ν θ obs.2 obs.1)
/-- Joint distribution of `(T, δ, Z)` in the PF scheme w.r.t. `(censoredRefMeasure τ).prod P_Z`. -/
def pfObsMeasure (h : ℝ → ℝ) (m : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ) :
    Measure ((ℝ × Bool) × EuclideanSpace ℝ (Fin d)) :=
  ((censoredRefMeasure τ).prod P_Z).withDensity
    fun obs ↦ ENNReal.ofReal (pfCondDensity F C h m θ obs.2 obs.1)
theorem fnObsMeasure_def (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ) :
    fnObsMeasure F C P_Z ν θ = ((censoredRefMeasure τ).prod P_Z).withDensity
      fun obs ↦ ENNReal.ofReal (fnCondDensity F C ν θ obs.2 obs.1) := by rfl
theorem pfObsMeasure_def (h : ℝ → ℝ) (m : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ) :
    pfObsMeasure F C P_Z h m θ = ((censoredRefMeasure τ).prod P_Z).withDensity
      fun obs ↦ ENNReal.ofReal (pfCondDensity F C h m θ obs.2 obs.1) := by rfl
theorem pfObsMeasure_eq_fnObsMeasure (h : ℝ → ℝ) (m : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ) :
    pfObsMeasure F C P_Z h m θ = fnObsMeasure F C P_Z (fun p ↦ h p.1 + m p.2) θ := by
  simp only [pfObsMeasure_def, fnObsMeasure_def, pfCondDensity_eq_fnCondDensity]

private lemma ae_mem_obsSupport_prod
    (hz : ∀ᵐ z ∂P_Z, z ∈ unitCovariateBox d) :
    ∀ᵐ obs ∂((censoredRefMeasure τ).prod P_Z), obs ∈ obsSupport d τ := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_Icc_censoredRef τ),
    Measure.quasiMeasurePreserving_snd.ae hz] with obs h1 h2
  exact mem_obsSupport_iff.mpr ⟨h1, h2⟩

theorem fnObsMeasure_compl_obsSupport_eq_zero
    (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ) (hz : ∀ᵐ z ∂P_Z, z ∈ unitCovariateBox d) :
    fnObsMeasure F C P_Z ν θ (obsSupport d τ)ᶜ = 0 :=
  fnObsMeasure_def F C P_Z ν θ ▸
    withDensity_absolutelyContinuous _ _ (ae_iff.mp (ae_mem_obsSupport_prod P_Z hz))

theorem pfObsMeasure_compl_obsSupport_eq_zero
    (h : ℝ → ℝ) (m : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ)
    (hz : ∀ᵐ z ∂P_Z, z ∈ unitCovariateBox d) :
    pfObsMeasure F C P_Z h m θ (obsSupport d τ)ᶜ = 0 := by
  rw [pfObsMeasure_eq_fnObsMeasure]; exact fnObsMeasure_compl_obsSupport_eq_zero F C P_Z _ θ hz

private lemma aemeasurable_fnCondDensity_prod
    {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ} (hz : ∀ᵐ z ∂P_Z, z ∈ unitCovariateBox d)
    (hθ : θ ∈ Θ) (hτ : 0 ≤ τ) (hν : ContinuousOn ν (jointBox d τ))
    (hg : ∀ z ∈ unitCovariateBox d, ContinuousOn (F.g θ) (Set.Icc 0 (fnCumHazard ν τ z))) :
    AEMeasurable (fun obs ↦ fnCondDensity F C ν θ obs.2 obs.1)
      ((censoredRefMeasure τ).prod P_Z) :=
  ⟨_, measurable_indicator_fnCondDensity F C hθ hτ hν hg, by
    filter_upwards [ae_mem_obsSupport_prod P_Z hz] with obs hobs
    simp [Set.indicator_of_mem hobs]⟩

theorem isProbabilityMeasure_fnObsMeasure [IsProbabilityMeasure P_Z]
    {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ} (hz : ∀ᵐ z ∂P_Z, z ∈ unitCovariateBox d)
    (hθ : θ ∈ Θ) (hτ : 0 ≤ τ) (hν : ContinuousOn ν (jointBox d τ))
    (hg : ∀ z ∈ unitCovariateBox d, ContinuousOn (F.g θ) (Set.Icc 0 (fnCumHazard ν τ z))) :
    IsProbabilityMeasure (fnObsMeasure F C P_Z ν θ) := by
  refine ⟨?_⟩; rw [fnObsMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hae : (fun obs ↦ ENNReal.ofReal (fnCondDensity F C ν θ obs.2 obs.1)) =ᵐ[
      (censoredRefMeasure τ).prod P_Z] fun obs ↦ ENNReal.ofReal ((obsSupport d τ).indicator
        (fun p ↦ fnCondDensity F C ν θ p.2 p.1) obs) := by
    filter_upwards [ae_mem_obsSupport_prod P_Z hz] with obs hobs
    simp [Set.indicator_of_mem hobs]
  rw [lintegral_congr_ae hae, MeasureTheory.lintegral_prod_symm _
    (measurable_indicator_fnCondDensity F C hθ hτ hν hg).ennreal_ofReal.aemeasurable]
  have hz_eq : (fun z ↦ ∫⁻ r, ENNReal.ofReal ((obsSupport d τ).indicator
      (fun p ↦ fnCondDensity F C ν θ p.2 p.1) (r, z)) ∂(censoredRefMeasure τ)) =ᵐ[P_Z]
      fun _ ↦ (1 : ℝ≥0∞) := by
    filter_upwards [hz] with z hzm
    have hr_ae : (fun r ↦ ENNReal.ofReal ((obsSupport d τ).indicator
        (fun p ↦ fnCondDensity F C ν θ p.2 p.1) (r, z))) =ᵐ[censoredRefMeasure τ]
        fun r ↦ ENNReal.ofReal (fnCondDensity F C ν θ z r) := by
      filter_upwards [ae_mem_Icc_censoredRef τ] with r hr1
      rw [Set.indicator_of_mem (mem_obsSupport_iff.mpr ⟨hr1, hzm⟩)]
    obtain ⟨hint, heq⟩ :=
      integral_fnCondDensity_eq_one F C hθ hτ z (continuousOn_slice hν hzm) (hg z hzm)
    rw [lintegral_congr_ae hr_ae, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun r ↦ fnCondDensity_nonneg F C ν θ z r), heq, ENNReal.ofReal_one]
  rw [lintegral_congr_ae hz_eq, lintegral_const, measure_univ, one_mul]

theorem isProbabilityMeasure_pfObsMeasure [IsProbabilityMeasure P_Z]
    {h : ℝ → ℝ} {m : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ}
    (hz : ∀ᵐ z ∂P_Z, z ∈ unitCovariateBox d) (hθ : θ ∈ Θ) (hτ : 0 ≤ τ)
    (hc : ContinuousOn h (Set.Icc 0 τ)) (hm : ContinuousOn m (unitCovariateBox d))
    (hg : ∀ z ∈ unitCovariateBox d,
      ContinuousOn (F.g θ) (Set.Icc 0 (Real.exp (m z) * pfCumBaseHazard h τ))) :
    IsProbabilityMeasure (pfObsMeasure F C P_Z h m θ) := by
  rw [pfObsMeasure_eq_fnObsMeasure]
  exact isProbabilityMeasure_fnObsMeasure F C P_Z hz hθ hτ (continuousOn_pfSum hc hm)
    fun z hz' ↦ by rw [← pfCumBaseHazard_mul_eq_fnCumHazard]; exact hg z hz'

private lemma integrable_mul_fnCondDensity_prod
    {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ} (hz : ∀ᵐ z ∂P_Z, z ∈ unitCovariateBox d)
    (hθ : θ ∈ Θ) (hτ : 0 ≤ τ) (hν : ContinuousOn ν (jointBox d τ))
    (hg : ∀ z ∈ unitCovariateBox d, ContinuousOn (F.g θ) (Set.Icc 0 (fnCumHazard ν τ z)))
    {φ : (ℝ × Bool) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Integrable φ (fnObsMeasure F C P_Z ν θ)) :
    Integrable (fun obs ↦ φ obs * fnCondDensity F C ν θ obs.2 obs.1)
      ((censoredRefMeasure τ).prod P_Z) := by
  have hd_ae := aemeasurable_fnCondDensity_prod F C P_Z hz hθ hτ hν hg
  have hφ' : Integrable φ (((censoredRefMeasure τ).prod P_Z).withDensity
      fun obs ↦ ENNReal.ofReal (fnCondDensity F C ν θ obs.2 obs.1)) := by
    simpa [fnObsMeasure_def] using hφ
  refine ((integrable_withDensity_iff_integrable_smul₀' hd_ae.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hφ').congr (ae_of_all _ fun obs ↦ ?_)
  simp [ENNReal.toReal_ofReal (fnCondDensity_nonneg F C ν θ obs.2 obs.1), mul_comm]

theorem integral_fnObsMeasure [SigmaFinite P_Z]
    {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ} (hz : ∀ᵐ z ∂P_Z, z ∈ unitCovariateBox d)
    (hθ : θ ∈ Θ) (hτ : 0 ≤ τ) (hν : ContinuousOn ν (jointBox d τ))
    (hg : ∀ z ∈ unitCovariateBox d, ContinuousOn (F.g θ) (Set.Icc 0 (fnCumHazard ν τ z)))
    {φ : (ℝ × Bool) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Integrable φ (fnObsMeasure F C P_Z ν θ)) :
    ∫ obs, φ obs ∂(fnObsMeasure F C P_Z ν θ) =
      ∫ z, ∫ r, φ (r, z) * fnCondDensity F C ν θ z r ∂(censoredRefMeasure τ) ∂P_Z := by
  have hd_ae := aemeasurable_fnCondDensity_prod F C P_Z hz hθ hτ hν hg
  have hint_p := integrable_mul_fnCondDensity_prod F C P_Z hz hθ hτ hν hg hφ
  have hcongr : ∫ obs, (ENNReal.ofReal (fnCondDensity F C ν θ obs.2 obs.1)).toReal • φ obs
      ∂((censoredRefMeasure τ).prod P_Z) =
      ∫ obs, φ obs * fnCondDensity F C ν θ obs.2 obs.1 ∂((censoredRefMeasure τ).prod P_Z) :=
    integral_congr_ae (ae_of_all _ fun obs ↦ by
      simp [ENNReal.toReal_ofReal (fnCondDensity_nonneg F C ν θ obs.2 obs.1), mul_comm])
  rw [fnObsMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ hd_ae.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), hcongr, MeasureTheory.integral_prod_symm _ hint_p]

theorem integral_pfObsMeasure [SigmaFinite P_Z]
    {h : ℝ → ℝ} {m : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ}
    (hz : ∀ᵐ z ∂P_Z, z ∈ unitCovariateBox d) (hθ : θ ∈ Θ) (hτ : 0 ≤ τ)
    (hc : ContinuousOn h (Set.Icc 0 τ)) (hm : ContinuousOn m (unitCovariateBox d))
    (hg : ∀ z ∈ unitCovariateBox d,
      ContinuousOn (F.g θ) (Set.Icc 0 (Real.exp (m z) * pfCumBaseHazard h τ)))
    {φ : (ℝ × Bool) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Integrable φ (pfObsMeasure F C P_Z h m θ)) :
    ∫ obs, φ obs ∂(pfObsMeasure F C P_Z h m θ) =
      ∫ z, ∫ r, φ (r, z) * pfCondDensity F C h m θ z r ∂(censoredRefMeasure τ) ∂P_Z := by
  rw [pfObsMeasure_eq_fnObsMeasure] at hφ ⊢
  simpa only [pfCondDensity_eq_fnCondDensity] using
    integral_fnObsMeasure F C P_Z hz hθ hτ (continuousOn_pfSum hc hm)
      (fun z hz' ↦ by rw [← pfCumBaseHazard_mul_eq_fnCumHazard]; exact hg z hz') hφ

theorem integrable_fnObsMeasure_of_bdd [IsProbabilityMeasure P_Z]
    {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ} (hz : ∀ᵐ z ∂P_Z, z ∈ unitCovariateBox d)
    (hθ : θ ∈ Θ) (hτ : 0 ≤ τ) (hν : ContinuousOn ν (jointBox d τ))
    (hg : ∀ z ∈ unitCovariateBox d, ContinuousOn (F.g θ) (Set.Icc 0 (fnCumHazard ν τ z)))
    {φ : (ℝ × Bool) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_meas : AEStronglyMeasurable φ (fnObsMeasure F C P_Z ν θ))
    {M : ℝ} (hM : ∀ obs ∈ obsSupport d τ, |φ obs| ≤ M) :
    Integrable φ (fnObsMeasure F C P_Z ν θ) := by
  have := isProbabilityMeasure_fnObsMeasure F C P_Z hz hθ hτ hν hg
  refine (integrable_const M).mono' hφ_meas ?_
  filter_upwards [ae_iff.mpr (fnObsMeasure_compl_obsSupport_eq_zero F C P_Z ν θ hz)] with obs h
  rw [Real.norm_eq_abs]; exact hM obs h

end ObsMeasures

theorem continuousOn_g_fnCumHazard_of_condG {d : ℕ} {τ B : ℝ} {Θ : Set ℝ}
    {F : FrailtyFamily Θ} (hG : CondG F B) {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ}
    (hθ : θ ∈ Θ) (hτ : 0 ≤ τ) {M_ν : ℝ} (hM : ∀ p ∈ jointBox d τ, ν p ≤ M_ν)
    (hB : τ * Real.exp M_ν ≤ B) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ unitCovariateBox d) :
    ContinuousOn (F.g θ) (Set.Icc 0 (fnCumHazard ν τ z)) :=
  (hG.continuousOn_g hθ).mono (Set.Icc_subset_Icc_right ((fnCumHazard_le_mul_exp hτ le_rfl
    fun s hs ↦ hM (s, z) (mem_jointBox_iff.mpr ⟨hs, hz⟩)).trans hB))

theorem continuousOn_g_pfCumBaseHazard_of_condG {d : ℕ} {τ B : ℝ} {Θ : Set ℝ}
    {F : FrailtyFamily Θ} (hG : CondG F B) {h : ℝ → ℝ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ} (hθ : θ ∈ Θ) (hτ : 0 ≤ τ) {M_h M_m : ℝ}
    (hMh : ∀ t ∈ Set.Icc 0 τ, h t ≤ M_h) (hMm : ∀ z ∈ unitCovariateBox d, m z ≤ M_m)
    (hB : τ * Real.exp (M_h + M_m) ≤ B) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ unitCovariateBox d) :
    ContinuousOn (F.g θ) (Set.Icc 0 (Real.exp (m z) * pfCumBaseHazard h τ)) :=
  (hG.continuousOn_g hθ).mono (Set.Icc_subset_Icc_right (by
    calc Real.exp (m z) * pfCumBaseHazard h τ
        ≤ Real.exp M_m * (τ * Real.exp M_h) := mul_le_mul (Real.exp_le_exp.mpr (hMm z hz))
          (pfCumBaseHazard_le_mul_exp hτ le_rfl hMh)
          (pfCumBaseHazard_nonneg h hτ) (Real.exp_pos _).le
      _ = τ * Real.exp (M_h + M_m) := by rw [Real.exp_add]; ring
      _ ≤ B := hB))

end DomainsAndMeasures

/-! ### 2. Appendix B.2 Technical Lemmas B.1–B.4 and Exponential Half-Likelihood Bounds -/

section LikelihoodBounds

/-- Uniform bound constant extracted from `CondG F B`. -/
def condGBound {Θ : Set ℝ} {F : FrailtyFamily Θ} {B : ℝ} (hG : CondG F B) : ℝ :=
  Classical.choose hG.exists_bound
theorem condGBound_def {Θ : Set ℝ} {F : FrailtyFamily Θ} {B : ℝ} (hG : CondG F B) :
    condGBound hG = Classical.choose hG.exists_bound := by rfl
theorem condGBound_nonneg {Θ : Set ℝ} {F : FrailtyFamily Θ} {B : ℝ} (hG : CondG F B) :
    0 ≤ condGBound hG := (Classical.choose_spec hG.exists_bound).1
theorem condGBound_abs_G_le {Θ : Set ℝ} {F : FrailtyFamily Θ} {B : ℝ} (hG : CondG F B)
    {θ x : ℝ} (hθ : θ ∈ Θ) (hx : x ∈ Set.Icc 0 B) : |F.G θ x| ≤ condGBound hG :=
  ((Classical.choose_spec hG.exists_bound).2.1 θ hθ x hx).1
theorem condGBound_abs_log_g_le {Θ : Set ℝ} {F : FrailtyFamily Θ} {B : ℝ} (hG : CondG F B)
    {θ x : ℝ} (hθ : θ ∈ Θ) (hx : x ∈ Set.Icc 0 B) : |Real.log (F.g θ x)| ≤ condGBound hG :=
  ((Classical.choose_spec hG.exists_bound).2.1 θ hθ x hx).2.2

private lemma lipschitz_two_of_bound {Θ : Set ℝ} (hcv : Convex ℝ Θ) {B C : ℝ}
    {φ φ_dθ φ_dx : ℝ → ℝ → ℝ}
    (hdθ : ∀ θ ∈ Θ, ∀ x ∈ Set.Icc 0 B,
      HasDerivWithinAt (fun t ↦ φ t x) (φ_dθ θ x) Θ θ ∧ |φ_dθ θ x| ≤ C)
    (hdx : ∀ θ ∈ Θ, ∀ x ∈ Set.Icc 0 B,
      HasDerivWithinAt (fun u ↦ φ θ u) (φ_dx θ x) (Set.Icc 0 B) x ∧ |φ_dx θ x| ≤ C)
    {θ₁ θ₂ x₁ x₂ : ℝ} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ)
    (hx₁ : x₁ ∈ Set.Icc 0 B) (hx₂ : x₂ ∈ Set.Icc 0 B) :
    |φ θ₁ x₁ - φ θ₂ x₂| ≤ C * (|θ₁ - θ₂| + |x₁ - x₂|) := by
  have h1 : |φ θ₁ x₁ - φ θ₂ x₁| ≤ C * |θ₁ - θ₂| := by
    simpa [Real.norm_eq_abs, abs_sub_comm] using hcv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hdθ t ht x₁ hx₁).1) (fun t ht ↦ (hdθ t ht x₁ hx₁).2) hθ₂ hθ₁
  have h2 : |φ θ₂ x₁ - φ θ₂ x₂| ≤ C * |x₁ - x₂| := by
    simpa [Real.norm_eq_abs, abs_sub_comm] using
      (convex_Icc 0 B).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu ↦ (hdx θ₂ hθ₂ u hu).1) (fun u hu ↦ (hdx θ₂ hθ₂ u hu).2) hx₂ hx₁
  linarith [abs_sub_le (φ θ₁ x₁) (φ θ₂ x₁) (φ θ₂ x₂)]

theorem condGBound_lipschitz_G {Θ : Set ℝ} {F : FrailtyFamily Θ} {B : ℝ} (hG : CondG F B)
    {θ₁ θ₂ x₁ x₂ : ℝ} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ)
    (hx₁ : x₁ ∈ Set.Icc 0 B) (hx₂ : x₂ ∈ Set.Icc 0 B) :
    |F.G θ₁ x₁ - F.G θ₂ x₂| ≤ condGBound hG * (|θ₁ - θ₂| + |x₁ - x₂|) :=
  let hs := Classical.choose_spec hG.exists_bound
  lipschitz_two_of_bound hG.convex_theta hs.2.2.1.choose_spec
    (fun θ hθ u hu ↦ ⟨(F.hasDerivWithinAt_G θ hθ u hu.1).mono Set.Icc_subset_Ici_self,
      (hs.2.1 θ hθ u hu).2.1⟩) hθ₁ hθ₂ hx₁ hx₂

theorem condGBound_lipschitz_log_g {Θ : Set ℝ} {F : FrailtyFamily Θ} {B : ℝ} (hG : CondG F B)
    {θ₁ θ₂ x₁ x₂ : ℝ} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ)
    (hx₁ : x₁ ∈ Set.Icc 0 B) (hx₂ : x₂ ∈ Set.Icc 0 B) :
    |Real.log (F.g θ₁ x₁) - Real.log (F.g θ₂ x₂)| ≤
      condGBound hG * (|θ₁ - θ₂| + |x₁ - x₂|) :=
  let hs := Classical.choose_spec hG.exists_bound
  lipschitz_two_of_bound hG.convex_theta hs.2.2.2.1.choose_spec hs.2.2.2.2.choose_spec
    hθ₁ hθ₂ hx₁ hx₂

/-- Uniform log-likelihood envelope constant for the PF scheme (`lem: pf_l_bound`). -/
def pfLogLikBound (C_G M_h M_m : ℝ) : ℝ := 2 * C_G + M_h + M_m
theorem pfLogLikBound_def (C_G M_h M_m : ℝ) :
    pfLogLikBound C_G M_h M_m = 2 * C_G + M_h + M_m := by rfl
/-- Uniform log-likelihood envelope constant for the FN scheme (`lem: fn_l_bound`). -/
def fnLogLikBound (C_G M_ν : ℝ) : ℝ := 2 * C_G + M_ν
theorem fnLogLikBound_def (C_G M_ν : ℝ) : fnLogLikBound C_G M_ν = 2 * C_G + M_ν := by rfl
/-- Uniform Lipschitz constant for the PF log-likelihood (`lem: pf_norm_decomp`). -/
def pfLipConst (τ M_h M_m C_G : ℝ) : ℝ := (2 * C_G + 1) * (1 + τ * Real.exp (M_h + M_m))
theorem pfLipConst_def (τ M_h M_m C_G : ℝ) :
    pfLipConst τ M_h M_m C_G = (2 * C_G + 1) * (1 + τ * Real.exp (M_h + M_m)) := by rfl
theorem pfLipConst_pos {τ M_h M_m C_G : ℝ} (hτ : 0 ≤ τ) (hC : 0 ≤ C_G) :
    0 < pfLipConst τ M_h M_m C_G := by rw [pfLipConst_def]; positivity
/-- Uniform Lipschitz constant for the FN log-likelihood (`lem: fn_norm_decomp`). -/
def fnLipConst (τ M_ν C_G : ℝ) : ℝ := (2 * C_G + 1) * (1 + τ * Real.exp M_ν)
theorem fnLipConst_def (τ M_ν C_G : ℝ) :
    fnLipConst τ M_ν C_G = (2 * C_G + 1) * (1 + τ * Real.exp M_ν) := by rfl
theorem fnLipConst_pos {τ M_ν C_G : ℝ} (hτ : 0 ≤ τ) (hC : 0 ≤ C_G) :
    0 < fnLipConst τ M_ν C_G := by rw [fnLipConst_def]; positivity

/-- **Appendix B.2 Lemma B.2 (`lem: fn_l_bound`)**: uniform bound on `fnLogLik` over
`obsSupport`. -/
theorem abs_fnLogLik_le {d : ℕ} {τ B M_ν : ℝ} {Θ : Set ℝ} {F : FrailtyFamily Θ}
    (hG : CondG F B) {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ} (hθ : θ ∈ Θ)
    (hMν : ∀ p ∈ jointBox d τ, |ν p| ≤ M_ν) (hB : τ * Real.exp M_ν ≤ B)
    {obs : (ℝ × Bool) × EuclideanSpace ℝ (Fin d)} (hobs : obs ∈ obsSupport d τ) :
    |fnLogLik F ν θ obs| ≤ fnLogLikBound (condGBound hG) M_ν := by
  obtain ⟨ht, hz⟩ := mem_obsSupport_iff.mp hobs
  have hp_mem : (obs.1.1, obs.2) ∈ jointBox d τ := mem_jointBox_iff.mpr ⟨ht, hz⟩
  have hM0 : 0 ≤ M_ν := (abs_nonneg _).trans (hMν _ hp_mem)
  have hx_mem : fnCumHazard ν obs.1.1 obs.2 ∈ Set.Icc 0 B :=
    ⟨fnCumHazard_nonneg ν ht.1 obs.2, (fnCumHazard_le_mul_exp ht.1 ht.2 fun s hs ↦
      (le_abs_self _).trans (hMν (s, obs.2) (mem_jointBox_iff.mpr ⟨hs, hz⟩))).trans hB⟩
  have hG_le := condGBound_abs_G_le hG hθ hx_mem
  have hg_le := condGBound_abs_log_g_le hG hθ hx_mem
  rw [fnLogLik_def, fnLogLikBound_def]; cases obs.1.2
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg]
    linarith [condGBound_nonneg hG]
  · simp only [↓reduceIte]
    linarith [abs_sub (Real.log (F.g θ (fnCumHazard ν obs.1.1 obs.2)) + ν (obs.1.1, obs.2))
      (F.G θ (fnCumHazard ν obs.1.1 obs.2)),
      abs_add_le (Real.log (F.g θ (fnCumHazard ν obs.1.1 obs.2))) (ν (obs.1.1, obs.2)),
      hMν _ hp_mem]

/-- Specialization of `lem: fn_l_bound` to true parameters under Condition 4.2 (`CondParamFN`). -/
theorem abs_fnLogLik_le_of_condParamFN {d β : ℕ} {τ M B : ℝ} {Θ : Set ℝ} {F : FrailtyFamily Θ}
    {ν₀ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ₀ : ℝ}
    (hp : CondParamFN d τ Θ β M ν₀ θ₀) (hG : CondG F B) (hB : τ * Real.exp M ≤ B)
    {obs : (ℝ × Bool) × EuclideanSpace ℝ (Fin d)} (hobs : obs ∈ obsSupport d τ) :
    |fnLogLik F ν₀ θ₀ obs| ≤ fnLogLikBound (condGBound hG) M :=
  abs_fnLogLik_le hG hp.theta_mem (fun _ hp_mem ↦ hp.abs_nu_le hp_mem) hB hobs

/-- **Appendix B.2 Lemma B.1 (`lem: pf_l_bound`)**: uniform bound on `pfLogLik` over
`obsSupport`. -/
theorem abs_pfLogLik_le {d : ℕ} {τ B M_h M_m : ℝ} {Θ : Set ℝ} {F : FrailtyFamily Θ}
    (hG : CondG F B) {h : ℝ → ℝ} {m : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ} (hθ : θ ∈ Θ)
    (hMh : ∀ t ∈ Set.Icc 0 τ, |h t| ≤ M_h) (hMm : ∀ z ∈ unitCovariateBox d, |m z| ≤ M_m)
    (hB : τ * Real.exp (M_h + M_m) ≤ B)
    {obs : (ℝ × Bool) × EuclideanSpace ℝ (Fin d)} (hobs : obs ∈ obsSupport d τ) :
    |pfLogLik F h m θ obs| ≤ pfLogLikBound (condGBound hG) M_h M_m := by
  rw [pfLogLik_eq_fnLogLik, pfLogLikBound_def, show 2 * condGBound hG + M_h + M_m =
    fnLogLikBound (condGBound hG) (M_h + M_m) by rw [fnLogLikBound_def]; ring]
  exact abs_fnLogLik_le hG hθ (fun p hp ↦ (abs_add_le _ _).trans
    (add_le_add (hMh p.1 (mem_jointBox_iff.mp hp).1) (hMm p.2 (mem_jointBox_iff.mp hp).2)))
    hB hobs

/-- Specialization of `lem: pf_l_bound` to true parameters under Condition 4.1 (`CondParamPF`). -/
theorem abs_pfLogLik_le_of_condParamPF {d β : ℕ} {τ M B : ℝ} {Θ : Set ℝ} {F : FrailtyFamily Θ}
    {h₀ : ℝ → ℝ} {m₀ : EuclideanSpace ℝ (Fin d) → ℝ} {θ₀ : ℝ}
    (hp : CondParamPF d τ Θ β M h₀ m₀ θ₀) (hG : CondG F B) (hB : τ * Real.exp (2 * M) ≤ B)
    {obs : (ℝ × Bool) × EuclideanSpace ℝ (Fin d)} (hobs : obs ∈ obsSupport d τ) :
    |pfLogLik F h₀ m₀ θ₀ obs| ≤ pfLogLikBound (condGBound hG) M M :=
  abs_pfLogLik_le hG hp.theta_mem (fun _ ht ↦ hp.abs_h_le ht)
    (fun _ hz ↦ hp.abs_m_le hz) (by simpa [two_mul] using hB) hobs

private lemma abs_exp_sub_exp_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  simpa [Real.norm_eq_abs] using (convex_Iic M).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.exp) (f' := Real.exp) (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (fun x hx ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr hx)
    hb ha

/-- **Appendix B.2 Lemma B.4 (`lem: fn_norm_decomp`)**: pointwise Lipschitz decomposition of
`fnLogLik` on `obsSupport` in `(θ, ν)`. -/
theorem abs_fnLogLik_sub_le {d : ℕ} {τ B M_ν δ_ν : ℝ} {Θ : Set ℝ}
    {F : FrailtyFamily Θ} (hG : CondG F B)
    {ν₁ ν₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) (hτ : 0 ≤ τ)
    (hc₁ : ∀ z ∈ unitCovariateBox d, ContinuousOn (fun s ↦ ν₁ (s, z)) (Set.Icc 0 τ))
    (hc₂ : ∀ z ∈ unitCovariateBox d, ContinuousOn (fun s ↦ ν₂ (s, z)) (Set.Icc 0 τ))
    (hMν₁ : ∀ p ∈ jointBox d τ, |ν₁ p| ≤ M_ν) (hMν₂ : ∀ p ∈ jointBox d τ, |ν₂ p| ≤ M_ν)
    (hB : τ * Real.exp M_ν ≤ B) (hδν : ∀ p ∈ jointBox d τ, |ν₁ p - ν₂ p| ≤ δ_ν)
    {obs : (ℝ × Bool) × EuclideanSpace ℝ (Fin d)} (hobs : obs ∈ obsSupport d τ) :
    |fnLogLik F ν₁ θ₁ obs - fnLogLik F ν₂ θ₂ obs| ≤
      fnLipConst τ M_ν (condGBound hG) * (|θ₁ - θ₂| + δ_ν) := by
  obtain ⟨ht, hz⟩ := mem_obsSupport_iff.mp hobs
  have hp_mem : (obs.1.1, obs.2) ∈ jointBox d τ := mem_jointBox_iff.mpr ⟨ht, hz⟩
  have hC0 := condGBound_nonneg hG
  have hδ0 : 0 ≤ δ_ν := (abs_nonneg _).trans (hδν _ hp_mem)
  have he_nn : 0 ≤ τ * Real.exp M_ν := mul_nonneg hτ (Real.exp_pos _).le
  have hd : 0 ≤ |θ₁ - θ₂| := abs_nonneg _
  have hint (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (hc : ContinuousOn (fun s ↦ ν (s, obs.2)) (Set.Icc 0 τ)) :
      IntervalIntegrable (fun s ↦ Real.exp (ν (s, obs.2))) volume 0 obs.1.1 :=
    ((Real.continuous_exp.continuousOn.comp hc (Set.mapsTo_univ _ _)).mono
      (Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hτ) ht)).intervalIntegrable
  set x₁ := fnCumHazard ν₁ obs.1.1 obs.2; set x₂ := fnCumHazard ν₂ obs.1.1 obs.2
  have hx_mem (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (hM : ∀ p ∈ jointBox d τ, |ν p| ≤ M_ν) :
      fnCumHazard ν obs.1.1 obs.2 ∈ Set.Icc 0 B :=
    ⟨fnCumHazard_nonneg ν ht.1 obs.2, (fnCumHazard_le_mul_exp ht.1 ht.2 fun s hs ↦
      (le_abs_self _).trans (hM (s, obs.2) (mem_jointBox_iff.mpr ⟨hs, hz⟩))).trans hB⟩
  have hx_diff : |x₁ - x₂| ≤ τ * Real.exp M_ν * δ_ν := by
    rw [show x₁ - x₂ = ∫ s in (0 : ℝ)..obs.1.1,
        (Real.exp (ν₁ (s, obs.2)) - Real.exp (ν₂ (s, obs.2))) from by
      simp only [x₁, x₂, fnCumHazard_def]
      exact (intervalIntegral.integral_sub (hint ν₁ (hc₁ _ hz)) (hint ν₂ (hc₂ _ hz))).symm,
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp M_ν * δ_ν)
      fun s hs ↦ ?_).trans ?_
    · have hsp : (s, obs.2) ∈ jointBox d τ := mem_jointBox_iff.mpr ⟨Set.Ioc_subset_Icc_self.trans
        (Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hτ) ht) hs, hz⟩
      rw [Real.norm_eq_abs]
      exact (abs_exp_sub_exp_le ((le_abs_self _).trans (hMν₁ _ hsp))
        ((le_abs_self _).trans (hMν₂ _ hsp))).trans
        (mul_le_mul_of_nonneg_left (hδν _ hsp) (Real.exp_pos _).le)
    · rw [sub_zero, abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans_eq (by ring)
  have hG_d := condGBound_lipschitz_G hG hθ₁ hθ₂ (hx_mem ν₁ hMν₁) (hx_mem ν₂ hMν₂)
  have hg_d := condGBound_lipschitz_log_g hG hθ₁ hθ₂ (hx_mem ν₁ hMν₁) (hx_mem ν₂ hMν₂)
  have hbound : 2 * condGBound hG * (|θ₁ - θ₂| + τ * Real.exp M_ν * δ_ν) + δ_ν ≤
      (2 * condGBound hG + 1) * (1 + τ * Real.exp M_ν) * (|θ₁ - θ₂| + δ_ν) := by
    nlinarith [mul_nonneg hC0 he_nn, mul_nonneg hC0 hd, mul_nonneg he_nn hδ0, mul_nonneg he_nn hd]
  have hmul_x := mul_le_mul_of_nonneg_left hx_diff hC0
  have hpos_C : 0 ≤ condGBound hG * (|θ₁ - θ₂| + τ * Real.exp M_ν * δ_ν) := by positivity
  rw [fnLogLik_def, fnLogLik_def, fnLipConst_def]; cases obs.1.2
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, sub_neg_eq_add]
    rw [show -F.G θ₁ x₁ + F.G θ₂ x₂ = -(F.G θ₁ x₁ - F.G θ₂ x₂) by ring, abs_neg]
    rw [mul_add] at hG_d; linarith
  · simp only [↓reduceIte]
    rw [show (Real.log (F.g θ₁ x₁) + ν₁ (obs.1.1, obs.2) - F.G θ₁ x₁) -
        (Real.log (F.g θ₂ x₂) + ν₂ (obs.1.1, obs.2) - F.G θ₂ x₂) =
        (Real.log (F.g θ₁ x₁) - Real.log (F.g θ₂ x₂)) +
          ((ν₁ (obs.1.1, obs.2) - ν₂ (obs.1.1, obs.2)) - (F.G θ₁ x₁ - F.G θ₂ x₂)) by ring]
    have ht1 := abs_add_le (Real.log (F.g θ₁ x₁) - Real.log (F.g θ₂ x₂))
      ((ν₁ (obs.1.1, obs.2) - ν₂ (obs.1.1, obs.2)) - (F.G θ₁ x₁ - F.G θ₂ x₂))
    have ht2 := abs_sub (ν₁ (obs.1.1, obs.2) - ν₂ (obs.1.1, obs.2)) (F.G θ₁ x₁ - F.G θ₂ x₂)
    rw [mul_add] at hG_d hg_d; linarith [hδν _ hp_mem]

/-- **Appendix B.2 Lemma B.3 (`lem: pf_norm_decomp`)**: pointwise Lipschitz decomposition of
`pfLogLik` on `obsSupport` in `(θ, h, m)`. -/
theorem abs_pfLogLik_sub_le {d : ℕ} {τ B M_h M_m δ_h δ_m : ℝ} {Θ : Set ℝ}
    {F : FrailtyFamily Θ} (hG : CondG F B)
    {h₁ h₂ : ℝ → ℝ} {m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ} {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) (hτ : 0 ≤ τ)
    (hc₁ : ContinuousOn h₁ (Set.Icc 0 τ)) (hc₂ : ContinuousOn h₂ (Set.Icc 0 τ))
    (hMh₁ : ∀ t ∈ Set.Icc 0 τ, |h₁ t| ≤ M_h) (hMh₂ : ∀ t ∈ Set.Icc 0 τ, |h₂ t| ≤ M_h)
    (hMm₁ : ∀ z ∈ unitCovariateBox d, |m₁ z| ≤ M_m)
    (hMm₂ : ∀ z ∈ unitCovariateBox d, |m₂ z| ≤ M_m) (hB : τ * Real.exp (M_h + M_m) ≤ B)
    (hδh : ∀ t ∈ Set.Icc 0 τ, |h₁ t - h₂ t| ≤ δ_h)
    (hδm : ∀ z ∈ unitCovariateBox d, |m₁ z - m₂ z| ≤ δ_m)
    {obs : (ℝ × Bool) × EuclideanSpace ℝ (Fin d)} (hobs : obs ∈ obsSupport d τ) :
    |pfLogLik F h₁ m₁ θ₁ obs - pfLogLik F h₂ m₂ θ₂ obs| ≤
      pfLipConst τ M_h M_m (condGBound hG) * (|θ₁ - θ₂| + δ_h + δ_m) := by
  rw [pfLogLik_eq_fnLogLik, pfLogLik_eq_fnLogLik, pfLipConst_def, ← fnLipConst_def, add_assoc]
  exact abs_fnLogLik_sub_le hG hθ₁ hθ₂ hτ (fun z _ s hs ↦ (hc₁ s hs).add continuousWithinAt_const)
    (fun z _ s hs ↦ (hc₂ s hs).add continuousWithinAt_const)
    (fun p hp ↦ (abs_add_le _ _).trans
      (add_le_add (hMh₁ p.1 (mem_jointBox_iff.mp hp).1) (hMm₁ p.2 (mem_jointBox_iff.mp hp).2)))
    (fun p hp ↦ (abs_add_le _ _).trans
      (add_le_add (hMh₂ p.1 (mem_jointBox_iff.mp hp).1) (hMm₂ p.2 (mem_jointBox_iff.mp hp).2)))
    hB (fun p hp ↦ by
      rw [show (h₁ p.1 + m₁ p.2) - (h₂ p.1 + m₂ p.2) = (h₁ p.1 - h₂ p.1) + (m₁ p.2 - m₂ p.2)
        by ring]
      exact (abs_add_le _ _).trans
        (add_le_add (hδh p.1 (mem_jointBox_iff.mp hp).1) (hδm p.2 (mem_jointBox_iff.mp hp).2)))
    hobs

/-- Continuous-map `dist` corollary of `abs_pfLogLik_sub_le` for
`uniformBracketingNumber_image3_le_of_lipschitz`. -/
theorem abs_pfLogLik_sub_le_continuousMap {d : ℕ} {τ B M_h M_m : ℝ} {Θ : Set ℝ}
    {F : FrailtyFamily Θ} (hG : CondG F B)
    {f₁ f₂ : C(Set.Icc 0 τ, ℝ)} {g₁ g₂ : C(unitCovariateBox d, ℝ)}
    {h₁ h₂ : ℝ → ℝ} {m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ} {θ₁ θ₂ : ℝ}
    (hf₁ : ∀ t (ht : t ∈ Set.Icc 0 τ), h₁ t = f₁ ⟨t, ht⟩)
    (hf₂ : ∀ t (ht : t ∈ Set.Icc 0 τ), h₂ t = f₂ ⟨t, ht⟩)
    (hg₁ : ∀ z (hz : z ∈ unitCovariateBox d), m₁ z = g₁ ⟨z, hz⟩)
    (hg₂ : ∀ z (hz : z ∈ unitCovariateBox d), m₂ z = g₂ ⟨z, hz⟩)
    (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) (hτ : 0 ≤ τ)
    (hMh₁ : ∀ t ∈ Set.Icc 0 τ, |h₁ t| ≤ M_h) (hMh₂ : ∀ t ∈ Set.Icc 0 τ, |h₂ t| ≤ M_h)
    (hMm₁ : ∀ z ∈ unitCovariateBox d, |m₁ z| ≤ M_m)
    (hMm₂ : ∀ z ∈ unitCovariateBox d, |m₂ z| ≤ M_m) (hB : τ * Real.exp (M_h + M_m) ≤ B)
    {obs : (ℝ × Bool) × EuclideanSpace ℝ (Fin d)} (hobs : obs ∈ obsSupport d τ) :
    |pfLogLik F h₁ m₁ θ₁ obs - pfLogLik F h₂ m₂ θ₂ obs| ≤
      pfLipConst τ M_h M_m (condGBound hG) * dist θ₁ θ₂ +
        pfLipConst τ M_h M_m (condGBound hG) * dist f₁ f₂ +
        pfLipConst τ M_h M_m (condGBound hG) * dist g₁ g₂ := by
  have hc_of {h : ℝ → ℝ} {f : C(Set.Icc 0 τ, ℝ)}
      (hf : ∀ t (ht : t ∈ Set.Icc 0 τ), h t = f ⟨t, ht⟩) : ContinuousOn h (Set.Icc 0 τ) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((show (Set.Icc 0 τ).domRestrict h = f from funext fun x ↦ hf x.1 x.2) ▸ f.continuous)
  have hsub := abs_pfLogLik_sub_le hG hθ₁ hθ₂ hτ (hc_of hf₁) (hc_of hf₂) hMh₁ hMh₂ hMm₁ hMm₂ hB
    (fun t ht ↦ by rw [hf₁ t ht, hf₂ t ht, ← Real.dist_eq]; exact
      ContinuousMap.dist_apply_le_dist (⟨t, ht⟩ : Set.Icc 0 τ))
    (fun z hz ↦ by rw [hg₁ z hz, hg₂ z hz, ← Real.dist_eq]; exact
      ContinuousMap.dist_apply_le_dist (⟨z, hz⟩ : unitCovariateBox d)) hobs
  rw [← Real.dist_eq θ₁ θ₂] at hsub; linarith

/-- Continuous-map `dist` corollary of `abs_fnLogLik_sub_le` for
`uniformBracketingNumber_image2_le_of_lipschitz`. -/
theorem abs_fnLogLik_sub_le_continuousMap {d : ℕ} {τ B M_ν : ℝ} {Θ : Set ℝ}
    {F : FrailtyFamily Θ} (hG : CondG F B)
    {f₁ f₂ : C(jointBox d τ, ℝ)} {ν₁ ν₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ₁ θ₂ : ℝ}
    (hf₁ : ∀ p (hp : p ∈ jointBox d τ), ν₁ p = f₁ ⟨p, hp⟩)
    (hf₂ : ∀ p (hp : p ∈ jointBox d τ), ν₂ p = f₂ ⟨p, hp⟩)
    (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) (hτ : 0 ≤ τ)
    (hMν₁ : ∀ p ∈ jointBox d τ, |ν₁ p| ≤ M_ν) (hMν₂ : ∀ p ∈ jointBox d τ, |ν₂ p| ≤ M_ν)
    (hB : τ * Real.exp M_ν ≤ B)
    {obs : (ℝ × Bool) × EuclideanSpace ℝ (Fin d)} (hobs : obs ∈ obsSupport d τ) :
    |fnLogLik F ν₁ θ₁ obs - fnLogLik F ν₂ θ₂ obs| ≤
      fnLipConst τ M_ν (condGBound hG) * dist θ₁ θ₂ +
        fnLipConst τ M_ν (condGBound hG) * dist f₁ f₂ := by
  have hc_of {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {f : C(jointBox d τ, ℝ)}
      (hf : ∀ p (hp : p ∈ jointBox d τ), ν p = f ⟨p, hp⟩) :
      ∀ z ∈ unitCovariateBox d, ContinuousOn (fun s ↦ ν (s, z)) (Set.Icc 0 τ) :=
    fun z hz ↦ continuousOn_slice (continuousOn_iff_continuous_domRestrict.mpr
      ((show (jointBox d τ).domRestrict ν = f from funext fun x ↦ hf x.1 x.2) ▸ f.continuous)) hz
  have hsub := abs_fnLogLik_sub_le hG hθ₁ hθ₂ hτ (hc_of hf₁) (hc_of hf₂) hMν₁ hMν₂ hB
    (fun p hp ↦ by rw [hf₁ p hp, hf₂ p hp, ← Real.dist_eq]; exact
      ContinuousMap.dist_apply_le_dist (⟨p, hp⟩ : jointBox d τ)) hobs
  rw [← Real.dist_eq θ₁ θ₂] at hsub; linarith

private lemma abs_exp_half_sub_le {a b M L δ : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hsub : |a - b| ≤ L * δ) : |Real.exp ((1 / 2 : ℝ) * a) - Real.exp ((1 / 2 : ℝ) * b)| ≤
      (1 / 2 : ℝ) * Real.exp (M / 2) * L * δ := by
  have hexp := abs_exp_sub_exp_le (a := (1 / 2 : ℝ) * a) (b := (1 / 2 : ℝ) * b) (M := M / 2)
    (by linarith [(le_abs_self a).trans ha]) (by linarith [(le_abs_self b).trans hb])
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)] at hexp
  calc |Real.exp ((1 / 2 : ℝ) * a) - Real.exp ((1 / 2 : ℝ) * b)|
      ≤ Real.exp (M / 2) * ((1 / 2 : ℝ) * |a - b|) := hexp
    _ ≤ Real.exp (M / 2) * ((1 / 2 : ℝ) * (L * δ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub (by positivity))
          (Real.exp_pos _).le
    _ = (1 / 2 : ℝ) * Real.exp (M / 2) * L * δ := by ring

theorem abs_exp_half_pfLogLik_sub_le {d : ℕ} {τ B M_h M_m δ_h δ_m : ℝ} {Θ : Set ℝ}
    {F : FrailtyFamily Θ} (hG : CondG F B)
    {h₁ h₂ : ℝ → ℝ} {m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ} {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) (hτ : 0 ≤ τ)
    (hc₁ : ContinuousOn h₁ (Set.Icc 0 τ)) (hc₂ : ContinuousOn h₂ (Set.Icc 0 τ))
    (hMh₁ : ∀ t ∈ Set.Icc 0 τ, |h₁ t| ≤ M_h) (hMh₂ : ∀ t ∈ Set.Icc 0 τ, |h₂ t| ≤ M_h)
    (hMm₁ : ∀ z ∈ unitCovariateBox d, |m₁ z| ≤ M_m)
    (hMm₂ : ∀ z ∈ unitCovariateBox d, |m₂ z| ≤ M_m) (hB : τ * Real.exp (M_h + M_m) ≤ B)
    (hδh : ∀ t ∈ Set.Icc 0 τ, |h₁ t - h₂ t| ≤ δ_h)
    (hδm : ∀ z ∈ unitCovariateBox d, |m₁ z - m₂ z| ≤ δ_m)
    {obs : (ℝ × Bool) × EuclideanSpace ℝ (Fin d)} (hobs : obs ∈ obsSupport d τ) :
    |Real.exp ((1 / 2 : ℝ) * pfLogLik F h₁ m₁ θ₁ obs) -
        Real.exp ((1 / 2 : ℝ) * pfLogLik F h₂ m₂ θ₂ obs)| ≤
      (1 / 2 : ℝ) * Real.exp (pfLogLikBound (condGBound hG) M_h M_m / 2) *
        pfLipConst τ M_h M_m (condGBound hG) * (|θ₁ - θ₂| + δ_h + δ_m) :=
  abs_exp_half_sub_le (abs_pfLogLik_le hG hθ₁ hMh₁ hMm₁ hB hobs)
    (abs_pfLogLik_le hG hθ₂ hMh₂ hMm₂ hB hobs)
    (abs_pfLogLik_sub_le hG hθ₁ hθ₂ hτ hc₁ hc₂ hMh₁ hMh₂ hMm₁ hMm₂ hB hδh hδm hobs)

theorem abs_exp_half_fnLogLik_sub_le {d : ℕ} {τ B M_ν δ_ν : ℝ} {Θ : Set ℝ}
    {F : FrailtyFamily Θ} (hG : CondG F B)
    {ν₁ ν₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) (hτ : 0 ≤ τ)
    (hc₁ : ∀ z ∈ unitCovariateBox d, ContinuousOn (fun s ↦ ν₁ (s, z)) (Set.Icc 0 τ))
    (hc₂ : ∀ z ∈ unitCovariateBox d, ContinuousOn (fun s ↦ ν₂ (s, z)) (Set.Icc 0 τ))
    (hMν₁ : ∀ p ∈ jointBox d τ, |ν₁ p| ≤ M_ν) (hMν₂ : ∀ p ∈ jointBox d τ, |ν₂ p| ≤ M_ν)
    (hB : τ * Real.exp M_ν ≤ B) (hδν : ∀ p ∈ jointBox d τ, |ν₁ p - ν₂ p| ≤ δ_ν)
    {obs : (ℝ × Bool) × EuclideanSpace ℝ (Fin d)} (hobs : obs ∈ obsSupport d τ) :
    |Real.exp ((1 / 2 : ℝ) * fnLogLik F ν₁ θ₁ obs) -
        Real.exp ((1 / 2 : ℝ) * fnLogLik F ν₂ θ₂ obs)| ≤
      (1 / 2 : ℝ) * Real.exp (fnLogLikBound (condGBound hG) M_ν / 2) *
        fnLipConst τ M_ν (condGBound hG) * (|θ₁ - θ₂| + δ_ν) :=
  abs_exp_half_sub_le (abs_fnLogLik_le hG hθ₁ hMν₁ hB hobs)
    (abs_fnLogLik_le hG hθ₂ hMν₂ hB hobs)
    (abs_fnLogLik_sub_le hG hθ₁ hθ₂ hτ hc₁ hc₂ hMν₁ hMν₂ hB hδν hobs)

end LikelihoodBounds

/-! ### 3. Steps 1, 2, and 4: KL–Hellinger Separation, Second-Moment Bound, and Bias Bound -/

section SeparationAndVariance

/-- Pointwise scalar inequality for KL–Hellinger separation:
`(a - b) + (√a - √b) ^ 2 ≤ a * (log a - log b)` for `a, b > 0`. -/
theorem add_sq_sqrt_sub_le_mul_log_sub_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - b) + (√a - √b) ^ 2 ≤ a * (Real.log a - Real.log b) := by
  have hlog_ineq : 1 - √(b / a) ≤ -Real.log (√(b / a)) := by
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (div_pos hb ha))]
  have hlog_eq : -2 * Real.log (√(b / a)) = Real.log a - Real.log b := by
    rw [show -2 * Real.log (√(b / a)) = -Real.log (√(b / a) ^ 2) by
      rw [Real.log_pow, Nat.cast_ofNat]; ring, Real.sq_sqrt (div_pos hb ha).le,
      Real.log_div hb.ne' ha.ne']; ring
  have hsqrt : a * √(b / a) = √(a * b) := by
    rw [Real.sqrt_div hb.le, ← mul_div_assoc, show a * √b / √a = (a / √a) * √b by ring,
      Real.div_sqrt, Real.sqrt_mul ha.le]
  have hsq : (a - b) + (√a - √b) ^ 2 = a * (2 * (1 - √(b / a))) := by
    rw [sub_sq, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le,
      show 2 * √a * √b = 2 * √(a * b) by rw [mul_assoc, Real.sqrt_mul ha.le], ← hsqrt]; ring
  rw [hsq, ← hlog_eq,
    show a * (-2 * Real.log (√(b / a))) = a * (2 * (-Real.log (√(b / a)))) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith) ha.le

/-- Pointwise scalar inequality for the second-moment Hellinger bound:
`(l₀ - l) ^ 2 * (exp l₀ * w) ≤ 4 * exp B * (√(exp l₀ * w) - √(exp l * w)) ^ 2`
whenever `w ≥ 0` and `|l₀ - l| ≤ B`. -/
theorem sq_sub_mul_exp_le_four_mul_exp_mul_sq_sqrt_sub {w l₀ l B : ℝ}
    (hw : 0 ≤ w) (hB : |l₀ - l| ≤ B) : (l₀ - l) ^ 2 * (Real.exp l₀ * w) ≤
      4 * Real.exp B * (√(Real.exp l₀ * w) - √(Real.exp l * w)) ^ 2 := by
  let u := (l₀ - l) / 2
  have huB : |u| ≤ B / 2 := by
    dsimp [u]; rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith
  have hu_sq : u ^ 2 ≤ Real.exp B * (1 - Real.exp (-u)) ^ 2 := by
    rcases le_total 0 u with hu0 | hu0
    · have hexp_u : u ≤ Real.exp u * (1 - Real.exp (-u)) := by
        have := Real.add_one_le_exp u
        rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; linarith
      have hle := hexp_u.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr ((le_abs_self u).trans huB))
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0))))
      calc u ^ 2 ≤ (Real.exp (B / 2) * (1 - Real.exp (-u))) ^ 2 := sq_le_sq' (by linarith) hle
        _ = Real.exp B * (1 - Real.exp (-u)) ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (B / 2) = B by norm_num; ring]
    · have := Real.add_one_le_exp (-u)
      have hsq : u ^ 2 ≤ (1 - Real.exp (-u)) ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonpos hu0, abs_of_nonpos (by linarith)]; linarith)
      have h1 : 1 ≤ Real.exp B := Real.one_le_exp ((abs_nonneg _).trans hB)
      exact hsq.trans (le_mul_of_one_le_left (sq_nonneg _) h1)
  have hsqrt_id : (√(Real.exp l₀ * w) - √(Real.exp l * w)) ^ 2 =
      (Real.exp l₀ * w) * (1 - Real.exp (-u)) ^ 2 := by
    have hsq_half (x : ℝ) : √(Real.exp x) = Real.exp (x / 2) := by
      rw [show Real.exp x = Real.exp (x / 2) ^ 2 by
        rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (x / 2) = x by norm_num; ring],
        Real.sqrt_sq (Real.exp_pos _).le]
    rw [Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_mul (Real.exp_pos _).le, hsq_half, hsq_half,
      show Real.exp (l / 2) = Real.exp (l₀ / 2) * Real.exp (-u) by
        rw [← Real.exp_add]; congr 1; dsimp [u]; ring,
      show Real.exp (l₀ / 2) * √w - Real.exp (l₀ / 2) * Real.exp (-u) * √w =
        (Real.exp (l₀ / 2) * √w) * (1 - Real.exp (-u)) by ring,
      mul_pow, mul_pow, Real.sq_sqrt hw, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (l₀ / 2) = l₀ by norm_num; ring]
  rw [hsqrt_id, show (l₀ - l) ^ 2 = 4 * u ^ 2 by dsimp [u]; ring]
  calc 4 * u ^ 2 * (Real.exp l₀ * w)
      ≤ 4 * (Real.exp B * (1 - Real.exp (-u)) ^ 2) * (Real.exp l₀ * w) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_sq (by norm_num))
          (mul_nonneg (Real.exp_pos _).le hw)
    _ = 4 * Real.exp B * (Real.exp l₀ * w * (1 - Real.exp (-u)) ^ 2) := by ring

private lemma sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {f : α → ℝ}
    (hf : Integrable f P) (hf2 : Integrable (fun x ↦ f x ^ 2) P) :
    (∫ x, f x ∂P) ^ 2 ≤ ∫ x, f x ^ 2 ∂P := by
  let μ := ∫ x, f x ∂P
  have hsub : (fun x ↦ (f x - μ) ^ 2) = fun x ↦ (f x ^ 2 - 2 * μ * f x) + μ ^ 2 := by ext x; ring
  have hint_sub : Integrable (fun x ↦ f x ^ 2 - 2 * μ * f x) P := hf2.sub (hf.const_mul _)
  have hint_quad : 0 ≤ ∫ x, (f x - μ) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  rw [hsub, integral_add hint_sub (integrable_const _), integral_sub hf2 (hf.const_mul _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul] at hint_quad
  change 0 ≤ ∫ x, f x ^ 2 ∂P - 2 * μ * μ + 1 * μ ^ 2 at hint_quad; linarith

private lemma aemeasurable_fnLogLik_cond {d : ℕ} {τ : ℝ} {Θ : Set ℝ}
    (F : FrailtyFamily Θ) {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ}
    (hθ : θ ∈ Θ) (hτ : 0 ≤ τ) (z : EuclideanSpace ℝ (Fin d))
    (hν : ContinuousOn (fun s ↦ ν (s, z)) (Set.Icc 0 τ))
    (hg : ContinuousOn (F.g θ) (Set.Icc 0 (fnCumHazard ν τ z))) :
    AEMeasurable (fun r : ℝ × Bool ↦ fnLogLik F ν θ (r, z)) (censoredRefMeasure τ) ∧
      ∃ M : ℝ, ∀ t ∈ Set.Icc 0 τ, ∀ b : Bool, |fnLogLik F ν θ ((t, b), z)| ≤ M := by
  let ν_z : ℝ × EuclideanSpace ℝ (Fin 0) → ℝ := fun p ↦ ν (p.1, z)
  have hν_z : ContinuousOn ν_z (jointBox 0 τ) :=
    hν.comp continuousOn_fst fun _ hp ↦ (mem_jointBox_iff.mp hp).1
  have hΛ0 (t : ℝ) : fnCumHazard ν_z t 0 = fnCumHazard ν t z := by
    simp only [fnCumHazard_def]; rfl
  have hg_z : ∀ z' ∈ unitCovariateBox 0,
      ContinuousOn (F.g θ) (Set.Icc 0 (fnCumHazard ν_z τ z')) := fun z' _ ↦ by
    rw [Subsingleton.elim z' 0, hΛ0]; exact hg
  have hz0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ unitCovariateBox 0 :=
    mem_unitCovariateBox_iff.mpr fun i ↦ Fin.elim0 i
  have hL0 (r : ℝ × Bool) : fnLogLik F ν_z θ (r, 0) = fnLogLik F ν θ (r, z) := by
    simp [fnLogLik_def, hΛ0, ν_z]
  refine ⟨⟨fun r ↦ (obsSupport 0 τ).indicator (fnLogLik F ν_z θ) (r, 0),
    (measurable_indicator_obsSupport_fnLogLik F hθ hτ hν_z hg_z).comp
      (measurable_id.prodMk measurable_const), ?_⟩, ?_⟩
  · filter_upwards [ae_mem_Icc_censoredRef τ] with r hr
    rw [Set.indicator_of_mem (mem_obsSupport_iff.mpr ⟨hr, hz0⟩), hL0]
  · obtain ⟨Mt, hMt⟩ := (isCompact_jointBox 0 τ).bddAbove_image
      (continuous_abs.comp_continuousOn (continuousOn_fnLogLik_bool F hθ hτ hν_z hg_z true))
    obtain ⟨Mf, hMf⟩ := (isCompact_jointBox 0 τ).bddAbove_image
      (continuous_abs.comp_continuousOn (continuousOn_fnLogLik_bool F hθ hτ hν_z hg_z false))
    refine ⟨max Mt Mf, fun t ht b ↦ ?_⟩
    have hp : (t, (0 : EuclideanSpace ℝ (Fin 0))) ∈ jointBox 0 τ := mem_jointBox_iff.mpr ⟨ht, hz0⟩
    cases b <;> [exact (hMf ⟨_, hp, congrArg abs (hL0 (t, false))⟩).trans (le_max_right _ _);
      exact (hMt ⟨_, hp, congrArg abs (hL0 (t, true))⟩).trans (le_max_left _ _)]

section CondKL

variable {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ) (C : CensoringKernel d τ)
  {ν₀ ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ₀ θ : ℝ}
  (hθ₀ : θ₀ ∈ Θ) (hθ : θ ∈ Θ) (hτ : 0 ≤ τ) (z : EuclideanSpace ℝ (Fin d))
  (hν₀ : ContinuousOn (fun s ↦ ν₀ (s, z)) (Set.Icc 0 τ))
  (hν : ContinuousOn (fun s ↦ ν (s, z)) (Set.Icc 0 τ))
  (hg₀ : ContinuousOn (F.g θ₀) (Set.Icc 0 (fnCumHazard ν₀ τ z)))
  (hg : ContinuousOn (F.g θ) (Set.Icc 0 (fnCumHazard ν τ z)))
include hθ₀ hθ hτ hν₀ hν hg₀ hg

private lemma fnCondMeasure_eq_withDensity :
    fnCondMeasure F C ν₀ θ₀ z = (fnCondMeasure F C ν θ z).withDensity
      (fun r ↦ ENNReal.ofReal (Real.exp (fnLogLik F ν₀ θ₀ (r, z) - fnLogLik F ν θ (r, z)))) := by
  have hae_p := aemeasurable_fnCondDensity F C hθ hτ z hν hg
  obtain ⟨hae_l₀, _⟩ := aemeasurable_fnLogLik_cond F hθ₀ hτ z hν₀ hg₀
  obtain ⟨hae_l, _⟩ := aemeasurable_fnLogLik_cond F hθ hτ z hν hg
  have hae_q : AEMeasurable (fun r ↦ ENNReal.ofReal
      (Real.exp (fnLogLik F ν₀ θ₀ (r, z) - fnLogLik F ν θ (r, z)))) (censoredRefMeasure τ) :=
    (Real.continuous_exp.measurable.comp_aemeasurable (hae_l₀.sub hae_l)).ennreal_ofReal
  rw [fnCondMeasure_def, fnCondMeasure_def, ← withDensity_mul₀ hae_p.ennreal_ofReal hae_q]
  refine withDensity_congr_ae (ae_of_all _ fun r ↦ ?_)
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (fnCondDensity_nonneg F C ν θ z r), fnCondDensity_def, fnCondDensity_def,
    mul_right_comm, ← Real.exp_add]
  congr 3; ring

theorem fnCondMeasure_absolutelyContinuous :
    fnCondMeasure F C ν₀ θ₀ z ≪ fnCondMeasure F C ν θ z := by
  rw [fnCondMeasure_eq_withDensity F C hθ₀ hθ hτ z hν₀ hν hg₀ hg]
  exact withDensity_absolutelyContinuous _ _

private lemma hellingerSq_fnCondMeasure_eq :
    InformationTheory.hellingerSq (fnCondMeasure F C ν₀ θ₀ z) (fnCondMeasure F C ν θ z) =
      ∫ r, (√(fnCondDensity F C ν₀ θ₀ z r) - √(fnCondDensity F C ν θ z r)) ^ 2
        ∂(censoredRefMeasure τ) := by
  have := isProbabilityMeasure_fnCondMeasure F C hθ₀ hτ z hν₀ hg₀
  have := isProbabilityMeasure_fnCondMeasure F C hθ hτ z hν hg
  rw [InformationTheory.hellingerSq_eq_integral_of_ac (ξ := censoredRefMeasure τ)
    (fnCondMeasure_def F C ν₀ θ₀ z ▸ withDensity_absolutelyContinuous _ _)
    (fnCondMeasure_def F C ν θ z ▸ withDensity_absolutelyContinuous _ _)]
  refine integral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity₀ (censoredRefMeasure τ)
      (aemeasurable_fnCondDensity F C hθ₀ hτ z hν₀ hg₀).ennreal_ofReal,
    Measure.rnDeriv_withDensity₀ (censoredRefMeasure τ)
      (aemeasurable_fnCondDensity F C hθ hτ z hν hg).ennreal_ofReal] with r hr1 hr2
  rw [fnCondMeasure_def, fnCondMeasure_def, hr1, hr2,
    ENNReal.toReal_ofReal (fnCondDensity_nonneg F C ν₀ θ₀ z r),
    ENNReal.toReal_ofReal (fnCondDensity_nonneg F C ν θ z r)]

private lemma klDiv_fnCondMeasure_facts :
    InformationTheory.klDiv (fnCondMeasure F C ν₀ θ₀ z) (fnCondMeasure F C ν θ z) =
      ENNReal.ofReal (∫ r, (fnLogLik F ν₀ θ₀ (r, z) - fnLogLik F ν θ (r, z)) *
        fnCondDensity F C ν₀ θ₀ z r ∂(censoredRefMeasure τ)) ∧
    0 ≤ ∫ r, (fnLogLik F ν₀ θ₀ (r, z) - fnLogLik F ν θ (r, z)) *
        fnCondDensity F C ν₀ θ₀ z r ∂(censoredRefMeasure τ) := by
  have := isProbabilityMeasure_fnCondMeasure F C hθ₀ hτ z hν₀ hg₀
  have := isProbabilityMeasure_fnCondMeasure F C hθ hτ z hν hg
  obtain ⟨hae_l₀, M₀, hM₀⟩ := aemeasurable_fnLogLik_cond F hθ₀ hτ z hν₀ hg₀
  obtain ⟨hae_l, M, hM⟩ := aemeasurable_fnLogLik_cond F hθ hτ z hν hg
  let q : ℝ × Bool → ℝ≥0∞ :=
    fun r ↦ ENNReal.ofReal (Real.exp (fnLogLik F ν₀ θ₀ (r, z) - fnLogLik F ν θ (r, z)))
  have hac := fnCondMeasure_absolutelyContinuous F C hθ₀ hθ hτ z hν₀ hν hg₀ hg
  have hq_ae : AEMeasurable q (fnCondMeasure F C ν θ z) :=
    ((Real.continuous_exp.measurable.comp_aemeasurable (hae_l₀.sub hae_l)).ennreal_ofReal).mono_ac
      (fnCondMeasure_def F C ν θ z ▸ withDensity_absolutelyContinuous _ _)
  have hllr : llr (fnCondMeasure F C ν₀ θ₀ z) (fnCondMeasure F C ν θ z) =ᵐ[
      fnCondMeasure F C ν₀ θ₀ z] fun r ↦ fnLogLik F ν₀ θ₀ (r, z) - fnLogLik F ν θ (r, z) := by
    have hrn := hac.ae_eq (Measure.rnDeriv_withDensity₀ (fnCondMeasure F C ν θ z) hq_ae)
    rw [← fnCondMeasure_eq_withDensity F C hθ₀ hθ hτ z hν₀ hν hg₀ hg] at hrn
    exact hrn.mono fun r hr ↦ by
      simp only [llr_def, hr, q, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have h2 : ∀ᵐ r ∂(fnCondMeasure F C ν₀ θ₀ z), r.1 ∈ Set.Icc 0 τ := ae_iff.mpr
    (fnCondMeasure_def F C ν₀ θ₀ z ▸
      withDensity_absolutelyContinuous _ _ (ae_iff.mp (ae_mem_Icc_censoredRef τ)))
  have hint_llr : Integrable (llr (fnCondMeasure F C ν₀ θ₀ z) (fnCondMeasure F C ν θ z))
      (fnCondMeasure F C ν₀ θ₀ z) :=
    ((integrable_const (M₀ + M)).mono' ((hae_l₀.sub hae_l).mono_ac
      (fnCondMeasure_def F C ν₀ θ₀ z ▸ withDensity_absolutelyContinuous _ _)).aestronglyMeasurable
      (by filter_upwards [h2] with r hr
          rw [Real.norm_eq_abs]
          exact (abs_sub _ _).trans (add_le_add (hM₀ r.1 hr r.2) (hM r.1 hr r.2)))).congr hllr.symm
  have h_int_eq :
      ∫ r, (fnLogLik F ν₀ θ₀ (r, z) - fnLogLik F ν θ (r, z)) ∂(fnCondMeasure F C ν₀ θ₀ z) =
      ∫ r, (fnLogLik F ν₀ θ₀ (r, z) - fnLogLik F ν θ (r, z)) *
        fnCondDensity F C ν₀ θ₀ z r ∂(censoredRefMeasure τ) := by
    rw [fnCondMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
      (aemeasurable_fnCondDensity F C hθ₀ hτ z hν₀ hg₀).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun r ↦ by
      simp [ENNReal.toReal_ofReal (fnCondDensity_nonneg F C ν₀ θ₀ z r), mul_comm])
  have hnn := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hac hint_llr
  rw [probReal_univ, probReal_univ, add_sub_cancel_right, integral_congr_ae hllr, h_int_eq] at hnn
  refine ⟨?_, hnn⟩
  rw [InformationTheory.klDiv_of_ac_of_integrable hac hint_llr, probReal_univ, probReal_univ,
    add_sub_cancel_right, integral_congr_ae hllr, h_int_eq]

theorem klDiv_fnCondMeasure_eq :
    InformationTheory.klDiv (fnCondMeasure F C ν₀ θ₀ z) (fnCondMeasure F C ν θ z) =
      ENNReal.ofReal (∫ r, (fnLogLik F ν₀ θ₀ (r, z) - fnLogLik F ν θ (r, z)) *
        fnCondDensity F C ν₀ θ₀ z r ∂(censoredRefMeasure τ)) :=
  (klDiv_fnCondMeasure_facts F C hθ₀ hθ hτ z hν₀ hν hg₀ hg).1

theorem hellingerSq_fnCondMeasure_le_toReal_klDiv :
    InformationTheory.hellingerSq (fnCondMeasure F C ν θ z) (fnCondMeasure F C ν₀ θ₀ z) ≤
      (InformationTheory.klDiv (fnCondMeasure F C ν₀ θ₀ z) (fnCondMeasure F C ν θ z)).toReal := by
  have := isProbabilityMeasure_fnCondMeasure F C hθ₀ hτ z hν₀ hg₀
  have := isProbabilityMeasure_fnCondMeasure F C hθ hτ z hν hg
  obtain ⟨heq, hnn⟩ := klDiv_fnCondMeasure_facts F C hθ₀ hθ hτ z hν₀ hν hg₀ hg
  rw [InformationTheory.hellingerSq_comm]
  have hle := InformationTheory.ofReal_hellingerSq_le_klDiv
    (fnCondMeasure F C ν₀ θ₀ z) (fnCondMeasure F C ν θ z)
  rw [heq] at hle ⊢; rwa [ENNReal.toReal_ofReal hnn, ← ENNReal.ofReal_le_ofReal_iff hnn]

end CondKL

private lemma pfCondMeasure_eq_fnCondMeasure {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ)
    (C : CensoringKernel d τ) (h : ℝ → ℝ) (m : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    pfCondMeasure F C h m θ z = fnCondMeasure F C (fun p ↦ h p.1 + m p.2) θ z := by
  simp only [pfCondMeasure_def, fnCondMeasure_def, pfCondDensity_eq_fnCondDensity]

theorem klDiv_pfCondMeasure_eq {d : ℕ} {τ : ℝ} {Θ : Set ℝ}
    (F : FrailtyFamily Θ) (C : CensoringKernel d τ)
    {h₀ h : ℝ → ℝ} {m₀ m : EuclideanSpace ℝ (Fin d) → ℝ} {θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Θ) (hθ : θ ∈ Θ) (hτ : 0 ≤ τ) (z : EuclideanSpace ℝ (Fin d))
    (hc₀ : ContinuousOn h₀ (Set.Icc 0 τ)) (hc : ContinuousOn h (Set.Icc 0 τ))
    (hg₀ : ContinuousOn (F.g θ₀) (Set.Icc 0 (Real.exp (m₀ z) * pfCumBaseHazard h₀ τ)))
    (hg : ContinuousOn (F.g θ) (Set.Icc 0 (Real.exp (m z) * pfCumBaseHazard h τ))) :
    InformationTheory.klDiv (pfCondMeasure F C h₀ m₀ θ₀ z) (pfCondMeasure F C h m θ z) =
      ENNReal.ofReal (∫ r, (pfLogLik F h₀ m₀ θ₀ (r, z) - pfLogLik F h m θ (r, z)) *
        pfCondDensity F C h₀ m₀ θ₀ z r ∂(censoredRefMeasure τ)) := by
  rw [pfCondMeasure_eq_fnCondMeasure, pfCondMeasure_eq_fnCondMeasure]
  simp only [pfCondDensity_eq_fnCondDensity, pfLogLik_eq_fnLogLik]
  exact klDiv_fnCondMeasure_eq F C hθ₀ hθ hτ z
    (hc₀.add (continuousOn_const : ContinuousOn (fun _ ↦ m₀ z) (Set.Icc 0 τ)))
    (hc.add (continuousOn_const : ContinuousOn (fun _ ↦ m z) (Set.Icc 0 τ)))
    (by rw [← pfCumBaseHazard_mul_eq_fnCumHazard]; exact hg₀)
    (by rw [← pfCumBaseHazard_mul_eq_fnCumHazard]; exact hg)

theorem hellingerSq_pfCondMeasure_le_toReal_klDiv {d : ℕ} {τ : ℝ} {Θ : Set ℝ}
    (F : FrailtyFamily Θ) (C : CensoringKernel d τ)
    {h₀ h : ℝ → ℝ} {m₀ m : EuclideanSpace ℝ (Fin d) → ℝ} {θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Θ) (hθ : θ ∈ Θ) (hτ : 0 ≤ τ) (z : EuclideanSpace ℝ (Fin d))
    (hc₀ : ContinuousOn h₀ (Set.Icc 0 τ)) (hc : ContinuousOn h (Set.Icc 0 τ))
    (hg₀ : ContinuousOn (F.g θ₀) (Set.Icc 0 (Real.exp (m₀ z) * pfCumBaseHazard h₀ τ)))
    (hg : ContinuousOn (F.g θ) (Set.Icc 0 (Real.exp (m z) * pfCumBaseHazard h τ))) :
    InformationTheory.hellingerSq (pfCondMeasure F C h m θ z) (pfCondMeasure F C h₀ m₀ θ₀ z) ≤
      (InformationTheory.klDiv (pfCondMeasure F C h₀ m₀ θ₀ z)
        (pfCondMeasure F C h m θ z)).toReal := by
  rw [pfCondMeasure_eq_fnCondMeasure, pfCondMeasure_eq_fnCondMeasure]
  exact hellingerSq_fnCondMeasure_le_toReal_klDiv F C hθ₀ hθ hτ z
    (hc₀.add (continuousOn_const : ContinuousOn (fun _ ↦ m₀ z) (Set.Icc 0 τ)))
    (hc.add (continuousOn_const : ContinuousOn (fun _ ↦ m z) (Set.Icc 0 τ)))
    (by rw [← pfCumBaseHazard_mul_eq_fnCumHazard]; exact hg₀)
    (by rw [← pfCumBaseHazard_mul_eq_fnCumHazard]; exact hg)

section ObsFN

variable {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ) (C : CensoringKernel d τ)
  (P_Z : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_Z]
  {ν₀ ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ₀ θ : ℝ}
  (hz : ∀ᵐ z ∂P_Z, z ∈ unitCovariateBox d) (hθ₀ : θ₀ ∈ Θ) (hθ : θ ∈ Θ) (hτ : 0 ≤ τ)
  (hν₀ : ContinuousOn ν₀ (jointBox d τ)) (hν : ContinuousOn ν (jointBox d τ))
  (hg₀ : ∀ z ∈ unitCovariateBox d, ContinuousOn (F.g θ₀) (Set.Icc 0 (fnCumHazard ν₀ τ z)))
  (hg : ∀ z ∈ unitCovariateBox d, ContinuousOn (F.g θ) (Set.Icc 0 (fnCumHazard ν τ z)))
include hz hθ₀ hθ hτ hν₀ hν hg₀ hg

private lemma integrable_sub_fnLogLik_obsMeasure :
    Integrable (fun obs ↦ fnLogLik F ν₀ θ₀ obs - fnLogLik F ν θ obs)
      (fnObsMeasure F C P_Z ν₀ θ₀) := by
  have hm_ind : Measurable ((obsSupport d τ).indicator
      fun obs ↦ fnLogLik F ν₀ θ₀ obs - fnLogLik F ν θ obs) := by
    rw [show (obsSupport d τ).indicator (fun obs ↦ fnLogLik F ν₀ θ₀ obs - fnLogLik F ν θ obs) =
        fun obs ↦ (obsSupport d τ).indicator (fnLogLik F ν₀ θ₀) obs -
          (obsSupport d τ).indicator (fnLogLik F ν θ) obs by
      ext obs; by_cases h : obs ∈ obsSupport d τ <;> simp [Set.indicator, h]]
    exact (measurable_indicator_obsSupport_fnLogLik F hθ₀ hτ hν₀ hg₀).sub
      (measurable_indicator_obsSupport_fnLogLik F hθ hτ hν hg)
  have hae_eq : (fun obs ↦ fnLogLik F ν₀ θ₀ obs - fnLogLik F ν θ obs) =ᵐ[
      fnObsMeasure F C P_Z ν₀ θ₀] (obsSupport d τ).indicator
      (fun obs ↦ fnLogLik F ν₀ θ₀ obs - fnLogLik F ν θ obs) := by
    filter_upwards [ae_iff.mpr (fnObsMeasure_compl_obsSupport_eq_zero F C P_Z ν₀ θ₀ hz)]
      with obs hobs
    exact (Set.indicator_of_mem hobs (fun p ↦ fnLogLik F ν₀ θ₀ p - fnLogLik F ν θ p)).symm
  have hbdd {ν' : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ' : ℝ}
      (hθ' : θ' ∈ Θ) (hν' : ContinuousOn ν' (jointBox d τ))
      (hg' : ∀ z ∈ unitCovariateBox d, ContinuousOn (F.g θ') (Set.Icc 0 (fnCumHazard ν' τ z))) :
      ∃ M : ℝ, ∀ obs ∈ obsSupport d τ, |fnLogLik F ν' θ' obs| ≤ M := by
    obtain ⟨Mt, hMt⟩ := (isCompact_jointBox d τ).bddAbove_image
      (continuous_abs.comp_continuousOn (continuousOn_fnLogLik_bool F hθ' hτ hν' hg' true))
    obtain ⟨Mf, hMf⟩ := (isCompact_jointBox d τ).bddAbove_image
      (continuous_abs.comp_continuousOn (continuousOn_fnLogLik_bool F hθ' hτ hν' hg' false))
    refine ⟨max Mt Mf, fun ⟨⟨t, b⟩, z⟩ hobs ↦ ?_⟩
    obtain ⟨ht, hzm⟩ := mem_obsSupport_iff.mp hobs
    cases b <;> [exact (hMf ⟨(t, z), mem_jointBox_iff.mpr ⟨ht, hzm⟩, rfl⟩).trans (le_max_right _ _);
      exact (hMt ⟨(t, z), mem_jointBox_iff.mpr ⟨ht, hzm⟩, rfl⟩).trans (le_max_left _ _)]
  obtain ⟨M₀, hM₀⟩ := hbdd hθ₀ hν₀ hg₀; obtain ⟨M₁, hM₁⟩ := hbdd hθ hν hg
  exact integrable_fnObsMeasure_of_bdd F C P_Z hz hθ₀ hτ hν₀ hg₀
    (hm_ind.aestronglyMeasurable.congr hae_eq.symm) (M := M₀ + M₁)
    fun obs hobs ↦ (abs_sub _ _).trans (add_le_add (hM₀ obs hobs) (hM₁ obs hobs))

private lemma integrable_hellingerSq_fnCondMeasure :
    Integrable (fun z ↦ InformationTheory.hellingerSq
      (fnCondMeasure F C ν θ z) (fnCondMeasure F C ν₀ θ₀ z)) P_Z := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ × Bool → ℝ := fun z r ↦
    (√((obsSupport d τ).indicator (fun p ↦ fnCondDensity F C ν θ p.2 p.1) (r, z)) -
      √((obsSupport d τ).indicator (fun p ↦ fnCondDensity F C ν₀ θ₀ p.2 p.1) (r, z))) ^ 2
  have hm_u : StronglyMeasurable (Function.uncurry g) :=
    ((((Real.continuous_sqrt.measurable.comp
      (measurable_indicator_fnCondDensity F C hθ hτ hν hg)).sub
      (Real.continuous_sqrt.measurable.comp
      (measurable_indicator_fnCondDensity F C hθ₀ hτ hν₀ hg₀))).pow_const 2).comp
      measurable_swap).stronglyMeasurable
  have hae_eq : (fun z ↦ ∫ r, g z r ∂(censoredRefMeasure τ)) =ᵐ[P_Z] fun z ↦
      InformationTheory.hellingerSq (fnCondMeasure F C ν θ z) (fnCondMeasure F C ν₀ θ₀ z) := by
    filter_upwards [hz] with z hzm
    rw [hellingerSq_fnCondMeasure_eq F C hθ hθ₀ hτ z (continuousOn_slice hν hzm)
      (continuousOn_slice hν₀ hzm) (hg z hzm) (hg₀ z hzm)]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Icc_censoredRef τ] with r hr1
    dsimp [g]; rw [Set.indicator_of_mem (mem_obsSupport_iff.mpr ⟨hr1, hzm⟩),
      Set.indicator_of_mem (mem_obsSupport_iff.mpr ⟨hr1, hzm⟩)]
  refine (integrable_const (2 : ℝ)).mono' (hm_u.integral_prod_right.aestronglyMeasurable.congr
    hae_eq) ?_
  filter_upwards [hz] with z hzm
  have := isProbabilityMeasure_fnCondMeasure F C hθ hτ z (continuousOn_slice hν hzm) (hg z hzm)
  have := isProbabilityMeasure_fnCondMeasure F C hθ₀ hτ z (continuousOn_slice hν₀ hzm) (hg₀ z hzm)
  rw [Real.norm_of_nonneg (InformationTheory.hellingerSq_nonneg _ _)]
  exact InformationTheory.hellingerSq_le_two _ _

/-- **Step 1 (FN scheme)**: KL–Hellinger separation with sharp constant `1`:
`d_FN(ν, θ; ν₀, θ₀)^2 ≤ E[(l₀ - l)]`. -/
theorem fnHellingerDist_sq_le_integral_sub :
    fnHellingerDist F C P_Z ν θ ν₀ θ₀ ^ 2 ≤
      ∫ obs, (fnLogLik F ν₀ θ₀ obs - fnLogLik F ν θ obs) ∂(fnObsMeasure F C P_Z ν₀ θ₀) := by
  have hint_l := integrable_sub_fnLogLik_obsMeasure F C P_Z hz hθ₀ hθ hτ hν₀ hν hg₀ hg
  have hint_h := integrable_hellingerSq_fnCondMeasure F C P_Z hz hθ₀ hθ hτ hν₀ hν hg₀ hg
  have hfubini := integral_fnObsMeasure F C P_Z hz hθ₀ hτ hν₀ hg₀ hint_l
  have hint_z :=
    (integrable_mul_fnCondDensity_prod F C P_Z hz hθ₀ hτ hν₀ hg₀ hint_l).integral_prod_right
  rw [fnHellingerDist_def, Real.sq_sqrt (integral_nonneg fun _ ↦
    InformationTheory.hellingerSq_nonneg _ _), hfubini]
  refine integral_mono_ae hint_h hint_z ?_
  filter_upwards [hz] with z hzm
  have hle := hellingerSq_fnCondMeasure_le_toReal_klDiv F C hθ₀ hθ hτ z
    (continuousOn_slice hν₀ hzm) (continuousOn_slice hν hzm) (hg₀ z hzm) (hg z hzm)
  obtain ⟨heq, hnn⟩ := klDiv_fnCondMeasure_facts F C hθ₀ hθ hτ z
    (continuousOn_slice hν₀ hzm) (continuousOn_slice hν hzm) (hg₀ z hzm) (hg z hzm)
  rwa [heq, ENNReal.toReal_ofReal hnn] at hle

private lemma integrable_sq_sub_fnLogLik_obsMeasure {B_diff : ℝ}
    (hB : ∀ obs ∈ obsSupport d τ, |fnLogLik F ν₀ θ₀ obs - fnLogLik F ν θ obs| ≤ B_diff) :
    Integrable (fun obs ↦ (fnLogLik F ν₀ θ₀ obs - fnLogLik F ν θ obs) ^ 2)
      (fnObsMeasure F C P_Z ν₀ θ₀) :=
  integrable_fnObsMeasure_of_bdd F C P_Z hz hθ₀ hτ hν₀ hg₀
    ((integrable_sub_fnLogLik_obsMeasure
      F C P_Z hz hθ₀ hθ hτ hν₀ hν hg₀ hg).aestronglyMeasurable.pow 2)
    (M := B_diff ^ 2) fun obs hobs ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB obs hobs) 2

/-- **Step 2 (FN scheme)**: second-moment Hellinger upper bound:
`E[(l₀ - l)^2] ≤ 4 * exp B_diff * d_FN(ν, θ; ν₀, θ₀)^2`. -/
theorem integral_sq_sub_fnLogLik_le {B_diff : ℝ}
    (hB : ∀ obs ∈ obsSupport d τ, |fnLogLik F ν₀ θ₀ obs - fnLogLik F ν θ obs| ≤ B_diff) :
    ∫ obs, (fnLogLik F ν₀ θ₀ obs - fnLogLik F ν θ obs) ^ 2 ∂(fnObsMeasure F C P_Z ν₀ θ₀) ≤
      4 * Real.exp B_diff * fnHellingerDist F C P_Z ν θ ν₀ θ₀ ^ 2 := by
  have hint_sq := integrable_sq_sub_fnLogLik_obsMeasure F C P_Z hz hθ₀ hθ hτ hν₀ hν hg₀ hg hB
  have hfubini := integral_fnObsMeasure F C P_Z hz hθ₀ hτ hν₀ hg₀ hint_sq
  have hint_z :=
    (integrable_mul_fnCondDensity_prod F C P_Z hz hθ₀ hτ hν₀ hg₀ hint_sq).integral_prod_right
  have hint_h := integrable_hellingerSq_fnCondMeasure F C P_Z hz hθ₀ hθ hτ hν₀ hν hg₀ hg
  have hmono_z : ∫ z, ∫ r, (fnLogLik F ν₀ θ₀ (r, z) - fnLogLik F ν θ (r, z)) ^ 2 *
      fnCondDensity F C ν₀ θ₀ z r ∂(censoredRefMeasure τ) ∂P_Z ≤
      ∫ z, 4 * Real.exp B_diff * InformationTheory.hellingerSq
        (fnCondMeasure F C ν θ z) (fnCondMeasure F C ν₀ θ₀ z) ∂P_Z := by
    refine integral_mono_ae hint_z (hint_h.const_mul _) ?_
    filter_upwards [hz] with z hzm
    have hν₀z := continuousOn_slice hν₀ hzm; have hνz := continuousOn_slice hν hzm
    rw [InformationTheory.hellingerSq_comm,
      hellingerSq_fnCondMeasure_eq F C hθ₀ hθ hτ z hν₀z hνz (hg₀ z hzm) (hg z hzm),
      ← integral_const_mul]
    have hint_r0 := (integral_fnCondDensity_eq_one F C hθ₀ hτ z hν₀z (hg₀ z hzm)).1
    have hint_r1 := (integral_fnCondDensity_eq_one F C hθ hτ z hνz (hg z hzm)).1
    obtain ⟨hae_l₀, _⟩ := aemeasurable_fnLogLik_cond F hθ₀ hτ z hν₀z (hg₀ z hzm)
    obtain ⟨hae_l, _⟩ := aemeasurable_fnLogLik_cond F hθ hτ z hνz (hg z hzm)
    have hint_r_lhs : Integrable (fun r ↦ (fnLogLik F ν₀ θ₀ (r, z) - fnLogLik F ν θ (r, z)) ^ 2 *
        fnCondDensity F C ν₀ θ₀ z r) (censoredRefMeasure τ) :=
      (hint_r0.const_mul (B_diff ^ 2)).mono' (((hae_l₀.sub hae_l).pow_const 2).mul
        (aemeasurable_fnCondDensity F C hθ₀ hτ z hν₀z (hg₀ z hzm))).aestronglyMeasurable
        (by filter_upwards [ae_mem_Icc_censoredRef τ] with r hr1
            rw [Real.norm_eq_abs, abs_mul, abs_pow,
              abs_of_nonneg (fnCondDensity_nonneg F C ν₀ θ₀ z r)]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
              (hB (r, z) (mem_obsSupport_iff.mpr ⟨hr1, hzm⟩)) 2)
              (fnCondDensity_nonneg F C ν₀ θ₀ z r))
    have hint_r_rhs : Integrable (fun r ↦ 4 * Real.exp B_diff *
        (√(fnCondDensity F C ν₀ θ₀ z r) - √(fnCondDensity F C ν θ z r)) ^ 2)
        (censoredRefMeasure τ) :=
      ((hint_r0.add hint_r1).const_mul (4 * Real.exp B_diff)).mono'
        ((((aemeasurable_fnCondDensity F C hθ₀ hτ z hν₀z (hg₀ z hzm)).sqrt.sub
          (aemeasurable_fnCondDensity F C hθ hτ z hνz (hg z hzm)).sqrt).pow_const
          2).const_mul _).aestronglyMeasurable
        (ae_of_all _ fun r ↦ by
          have hp0 := fnCondDensity_nonneg F C ν₀ θ₀ z r
          have hp1 := fnCondDensity_nonneg F C ν θ z r
          dsimp only [Pi.add_apply]
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
          have hsq : (√(fnCondDensity F C ν₀ θ₀ z r) - √(fnCondDensity F C ν θ z r)) ^ 2 ≤
              fnCondDensity F C ν₀ θ₀ z r + fnCondDensity F C ν θ z r := by
            rw [sub_sq, Real.sq_sqrt hp0, Real.sq_sqrt hp1]
            linarith [mul_nonneg (Real.sqrt_nonneg (fnCondDensity F C ν₀ θ₀ z r))
              (Real.sqrt_nonneg (fnCondDensity F C ν θ z r))]
          exact mul_le_mul_of_nonneg_left hsq (by positivity))
    refine integral_mono_ae hint_r_lhs hint_r_rhs ?_
    filter_upwards [ae_mem_Icc_censoredRef τ] with r hr1
    let w : ℝ := if r.2 then C.S_C z r.1 else C.f_C z r.1
    have hw : 0 ≤ w := by dsimp [w]; split_ifs; exacts [C.S_C_nonneg z r.1, C.f_C_nonneg z r.1]
    simpa only [fnCondDensity_def, w] using sq_sub_mul_exp_le_four_mul_exp_mul_sq_sqrt_sub
      hw (hB (r, z) (mem_obsSupport_iff.mpr ⟨hr1, hzm⟩))
  rw [hfubini]
  calc _ ≤ ∫ z, 4 * Real.exp B_diff * InformationTheory.hellingerSq
          (fnCondMeasure F C ν θ z) (fnCondMeasure F C ν₀ θ₀ z) ∂P_Z := hmono_z
    _ = 4 * Real.exp B_diff * fnHellingerDist F C P_Z ν θ ν₀ θ₀ ^ 2 := by
        rw [integral_const_mul, fnHellingerDist_def,
          Real.sq_sqrt (integral_nonneg fun _ ↦ InformationTheory.hellingerSq_nonneg _ _)]

/-- **Step 4 (FN scheme)**: first-moment bias bound from Cauchy–Schwarz and Step 2:
`|E[l₀ - l]| ≤ 2 * exp (B_diff / 2) * d_FN(ν, θ; ν₀, θ₀)`. -/
theorem abs_integral_sub_fnLogLik_le {B_diff : ℝ}
    (hB : ∀ obs ∈ obsSupport d τ, |fnLogLik F ν₀ θ₀ obs - fnLogLik F ν θ obs| ≤ B_diff) :
    |∫ obs, (fnLogLik F ν₀ θ₀ obs - fnLogLik F ν θ obs) ∂(fnObsMeasure F C P_Z ν₀ θ₀)| ≤
      2 * Real.exp (B_diff / 2) * fnHellingerDist F C P_Z ν θ ν₀ θ₀ := by
  have := isProbabilityMeasure_fnObsMeasure F C P_Z hz hθ₀ hτ hν₀ hg₀
  have hcs := sq_integral_le_integral_sq (fnObsMeasure F C P_Z ν₀ θ₀)
    (integrable_sub_fnLogLik_obsMeasure F C P_Z hz hθ₀ hθ hτ hν₀ hν hg₀ hg)
    (integrable_sq_sub_fnLogLik_obsMeasure F C P_Z hz hθ₀ hθ hτ hν₀ hν hg₀ hg hB)
  have hstep2 := integral_sq_sub_fnLogLik_le F C P_Z hz hθ₀ hθ hτ hν₀ hν hg₀ hg hB
  have hsq_eq : (2 * Real.exp (B_diff / 2) * fnHellingerDist F C P_Z ν θ ν₀ θ₀) ^ 2 =
      4 * Real.exp B_diff * fnHellingerDist F C P_Z ν θ ν₀ θ₀ ^ 2 := by
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (B_diff / 2) = B_diff by
      norm_num; ring]; ring
  exact abs_le.mpr (abs_le_of_sq_le_sq' (hsq_eq ▸ hcs.trans hstep2)
    (mul_nonneg (by positivity) (fnHellingerDist_nonneg F C P_Z ν θ ν₀ θ₀)))

end ObsFN

private lemma pfHellingerDist_eq_fnHellingerDist {d : ℕ} {τ : ℝ} {Θ : Set ℝ}
    (F : FrailtyFamily Θ) (C : CensoringKernel d τ) (P_Z : Measure (EuclideanSpace ℝ (Fin d)))
    (h₁ h₂ : ℝ → ℝ) (m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ θ₂ : ℝ) :
    pfHellingerDist F C P_Z h₁ m₁ θ₁ h₂ m₂ θ₂ =
      fnHellingerDist F C P_Z (fun p ↦ h₁ p.1 + m₁ p.2) θ₁ (fun p ↦ h₂ p.1 + m₂ p.2) θ₂ := by
  simp only [pfHellingerDist_def, fnHellingerDist_def, pfCondMeasure_def, fnCondMeasure_def,
    pfCondDensity_eq_fnCondDensity]

section ObsPF

variable {d : ℕ} {τ : ℝ} {Θ : Set ℝ} (F : FrailtyFamily Θ) (C : CensoringKernel d τ)
  (P_Z : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_Z]
  {h₀ h : ℝ → ℝ} {m₀ m : EuclideanSpace ℝ (Fin d) → ℝ} {θ₀ θ : ℝ}
  (hz : ∀ᵐ z ∂P_Z, z ∈ unitCovariateBox d) (hθ₀ : θ₀ ∈ Θ) (hθ : θ ∈ Θ) (hτ : 0 ≤ τ)
  (hc₀ : ContinuousOn h₀ (Set.Icc 0 τ)) (hc : ContinuousOn h (Set.Icc 0 τ))
  (hm₀ : ContinuousOn m₀ (unitCovariateBox d)) (hm : ContinuousOn m (unitCovariateBox d))
  (hg₀ : ∀ z ∈ unitCovariateBox d,
    ContinuousOn (F.g θ₀) (Set.Icc 0 (Real.exp (m₀ z) * pfCumBaseHazard h₀ τ)))
  (hg : ∀ z ∈ unitCovariateBox d,
    ContinuousOn (F.g θ) (Set.Icc 0 (Real.exp (m z) * pfCumBaseHazard h τ)))
include hz hθ₀ hθ hτ hc₀ hc hm₀ hm hg₀ hg

/-- **Step 1 (PF scheme)**: KL–Hellinger separation with sharp constant `1`:
`d_PF(h, m, θ; h₀, m₀, θ₀)^2 ≤ E[(l₀ - l)]`. -/
theorem pfHellingerDist_sq_le_integral_sub :
    pfHellingerDist F C P_Z h m θ h₀ m₀ θ₀ ^ 2 ≤
      ∫ obs, (pfLogLik F h₀ m₀ θ₀ obs - pfLogLik F h m θ obs) ∂(pfObsMeasure F C P_Z h₀ m₀ θ₀) := by
  rw [pfHellingerDist_eq_fnHellingerDist, pfObsMeasure_eq_fnObsMeasure]
  simpa only [← pfLogLik_eq_fnLogLik] using fnHellingerDist_sq_le_integral_sub F C P_Z hz hθ₀ hθ hτ
    (continuousOn_pfSum hc₀ hm₀) (continuousOn_pfSum hc hm)
    (fun z hzm ↦ by rw [← pfCumBaseHazard_mul_eq_fnCumHazard]; exact hg₀ z hzm)
    (fun z hzm ↦ by rw [← pfCumBaseHazard_mul_eq_fnCumHazard]; exact hg z hzm)

/-- **Step 2 (PF scheme)**: second-moment Hellinger upper bound:
`E[(l₀ - l)^2] ≤ 4 * exp B_diff * d_PF(h, m, θ; h₀, m₀, θ₀)^2`. -/
theorem integral_sq_sub_pfLogLik_le {B_diff : ℝ}
    (hB : ∀ obs ∈ obsSupport d τ, |pfLogLik F h₀ m₀ θ₀ obs - pfLogLik F h m θ obs| ≤ B_diff) :
    ∫ obs, (pfLogLik F h₀ m₀ θ₀ obs - pfLogLik F h m θ obs) ^ 2 ∂(pfObsMeasure F C P_Z h₀ m₀ θ₀) ≤
      4 * Real.exp B_diff * pfHellingerDist F C P_Z h m θ h₀ m₀ θ₀ ^ 2 := by
  rw [pfHellingerDist_eq_fnHellingerDist, pfObsMeasure_eq_fnObsMeasure]
  simpa only [← pfLogLik_eq_fnLogLik] using integral_sq_sub_fnLogLik_le F C P_Z hz hθ₀ hθ hτ
    (continuousOn_pfSum hc₀ hm₀) (continuousOn_pfSum hc hm)
    (fun z hzm ↦ by rw [← pfCumBaseHazard_mul_eq_fnCumHazard]; exact hg₀ z hzm)
    (fun z hzm ↦ by rw [← pfCumBaseHazard_mul_eq_fnCumHazard]; exact hg z hzm)
    fun obs hobs ↦ by rw [← pfLogLik_eq_fnLogLik, ← pfLogLik_eq_fnLogLik]; exact hB obs hobs

/-- **Step 4 (PF scheme)**: first-moment bias bound from Cauchy–Schwarz and Step 2:
`|E[l₀ - l]| ≤ 2 * exp (B_diff / 2) * d_PF(h, m, θ; h₀, m₀, θ₀)`. -/
theorem abs_integral_sub_pfLogLik_le {B_diff : ℝ}
    (hB : ∀ obs ∈ obsSupport d τ, |pfLogLik F h₀ m₀ θ₀ obs - pfLogLik F h m θ obs| ≤ B_diff) :
    |∫ obs, (pfLogLik F h₀ m₀ θ₀ obs - pfLogLik F h m θ obs) ∂(pfObsMeasure F C P_Z h₀ m₀ θ₀)| ≤
      2 * Real.exp (B_diff / 2) * pfHellingerDist F C P_Z h m θ h₀ m₀ θ₀ := by
  rw [pfHellingerDist_eq_fnHellingerDist, pfObsMeasure_eq_fnObsMeasure]
  simpa only [← pfLogLik_eq_fnLogLik] using abs_integral_sub_fnLogLik_le F C P_Z hz hθ₀ hθ hτ
    (continuousOn_pfSum hc₀ hm₀) (continuousOn_pfSum hc hm)
    (fun z hzm ↦ by rw [← pfCumBaseHazard_mul_eq_fnCumHazard]; exact hg₀ z hzm)
    (fun z hzm ↦ by rw [← pfCumBaseHazard_mul_eq_fnCumHazard]; exact hg z hzm)
    fun obs hobs ↦ by rw [← pfLogLik_eq_fnLogLik, ← pfLogLik_eq_fnLogLik]; exact hB obs hobs

end ObsPF

end SeparationAndVariance

end Papers.arxiv_2303_10358
