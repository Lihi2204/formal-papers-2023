module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Tomasz Cieślak,
   "Global-in-time regular unique solutions with positive temperature to the 1d
   thermoelasticity", arXiv:2303.12522, https://arxiv.org/abs/2303.12522. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12522.ApproxFisherH2
public import Papers.arxiv_2303_12522.ApproxPositivity

import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Steklov Fisher Convexity Inequality for Approximations (`arXiv:2303.12522`)

This module proves the time-integrated convexity inequality for the Sobolev Fisher functional
`fisherFun` along a lifted approximate Neumann heat solution via forward Steklov time averages.

## Main declarations

* `Papers.«arxiv-2303.12522».fisherFun_integral_ineq`: integral inequality
  `fisherFun hab (θ_n t₂) - fisherFun hab (θ_n t₁) ≤ ∫ s in Ioo t₁ t₂, ⟪E s, θ_nt s⟫_ℝ`
  for all `0 ≤ t₁ ≤ t₂ ≤ T`.

## Source correspondence

* `main.tex`:
  * Section 4.2, proof of Theorem 4.3 (`\label{twosz}`, `\label{minin1}`): time-integrated
    Fisher dissipation inequality for half-Galerkin approximations.

-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

private lemma isFiniteMeasure_Ioo_fs (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  isFiniteMeasure_restrict.2 (by simp)

private lemma memLp_two_Ioo_of_continuousOn_fs {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (volume.restrict (Ioo a b)) := by
  have := isFiniteMeasure_Ioo_fs a b
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.aestronglyMeasurable measurableSet_Icc).mono_set
    Ioo_subset_Icc_self) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hM x (Ioo_subset_Icc_self hx)

private lemma tendsto_steklov_right_endpoint {τ : ℝ} (hτ : 0 < τ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 τ)) :
    Tendsto (fun h ↦ (1 / h) * ∫ s in Ioo (τ - h) τ, g s) (𝓝[>] 0) (𝓝 (g τ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hg τ ⟨hτ.le, le_rfl⟩ (ε / 2) (half_pos hε)
  filter_upwards [inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hδ_pos hτ)))
    self_mem_nhdsWithin] with h ⟨hh_min, (hh : 0 < h)⟩
  have hhδ : h < δ := lt_of_lt_of_le hh_min (min_le_left _ _)
  have hhτ : h < τ := lt_of_lt_of_le hh_min (min_le_right _ _)
  have hi_g : IntegrableOn g (Ioo (τ - h) τ) volume :=
    (hg.mono (Icc_subset_Icc (by linarith) le_rfl)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hi_c : IntegrableOn (fun _ : ℝ ↦ g τ) (Ioo (τ - h) τ) volume :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have hc_eq : (1 / h) * ∫ _ in Ioo (τ - h) τ, g τ = g τ := by
    rw [setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith), show τ - (τ - h) = h by ring]
    field_simp [hh.ne']
  rw [Real.dist_eq]
  conv_lhs => rw [← hc_eq, ← mul_sub, ← integral_sub hi_g hi_c]
  rw [abs_mul, abs_of_pos (by positivity)]
  have hint_le : |∫ s in Ioo (τ - h) τ, (g s - g τ)| ≤ ∫ _ in Ioo (τ - h) τ, (ε / 2) := by
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (.of_forall fun _ ↦ abs_nonneg _)
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs_icc : s ∈ Icc 0 τ := ⟨by linarith [hs.1, hhτ], hs.2.le⟩
    have hdist : dist s τ < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
    exact (hδ s hs_icc hdist).le
  rw [setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith), show τ - (τ - h) = h by ring] at hint_le
  have hdiv : (1 / h) * (h * (ε / 2)) = ε / 2 := by field_simp [hh.ne']
  calc (1 / h) * |∫ s in Ioo (τ - h) τ, (g s - g τ)|
      ≤ (1 / h) * (h * (ε / 2)) := mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = ε / 2 := hdiv
    _ < ε := half_lt_self hε

private lemma tendsto_steklov_left_endpoint {τ : ℝ} (hτ : 0 < τ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 τ)) :
    Tendsto (fun h ↦ (1 / h) * ∫ s in Ioo 0 h, g s) (𝓝[>] 0) (𝓝 (g 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hg 0 ⟨le_rfl, hτ.le⟩ (ε / 2) (half_pos hε)
  filter_upwards [inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hδ_pos hτ)))
    self_mem_nhdsWithin] with h ⟨hh_min, (hh : 0 < h)⟩
  have hhδ : h < δ := lt_of_lt_of_le hh_min (min_le_left _ _)
  have hhτ : h < τ := lt_of_lt_of_le hh_min (min_le_right _ _)
  have hi_g : IntegrableOn g (Ioo 0 h) volume :=
    (hg.mono (Icc_subset_Icc le_rfl hhτ.le)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hi_c : IntegrableOn (fun _ : ℝ ↦ g 0) (Ioo 0 h) volume :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have hc_eq : (1 / h) * ∫ _ in Ioo 0 h, g 0 = g 0 := by
    rw [setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Ioo,
      sub_zero, ENNReal.toReal_ofReal hh.le]
    field_simp [hh.ne']
  rw [Real.dist_eq]
  conv_lhs => rw [← hc_eq, ← mul_sub, ← integral_sub hi_g hi_c]
  rw [abs_mul, abs_of_pos (by positivity)]
  have hint_le : |∫ s in Ioo 0 h, (g s - g 0)| ≤ ∫ _ in Ioo 0 h, (ε / 2) := by
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (.of_forall fun _ ↦ abs_nonneg _)
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs_icc : s ∈ Icc 0 τ := ⟨hs.1.le, hs.2.le.trans hhτ.le⟩
    have hdist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hs.1, hs.2]
    exact (hδ s hs_icc hdist).le
  rw [setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Ioo,
    sub_zero, ENNReal.toReal_ofReal hh.le] at hint_le
  have hdiv : (1 / h) * (h * (ε / 2)) = ε / 2 := by field_simp [hh.ne']
  calc (1 / h) * |∫ s in Ioo 0 h, (g s - g 0)|
      ≤ (1 / h) * (h * (ε / 2)) := mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = ε / 2 := hdiv
    _ < ε := half_lt_self hε

/-- **Integral Fisher convexity inequality** along a half-Galerkin Neumann heat solution:
`fisherFun hab (θ_n t₂) - fisherFun hab (θ_n t₁) ≤ ∫ s in Ioo t₁ t₂, ⟪E s, θ_nt s⟫_ℝ`
for all `0 ≤ t₁ ≤ t₂ ≤ T`. -/
theorem fisherFun_integral_ineq {a b T θ_hat : ℝ} (hab : a < b) (hθ : 0 < θ_hat)
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hsol : IsIntervalNeumannHeatSol a b T 1 θ₀ f θ_n θ_nt)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab (θ_n t) x)
    (U : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (hU_lo : ∀ᵐ t ∂volume.restrict (Ioo 0 T), Wkp.lowerOrder 1 (U t) = θ_n t)
    (hU_ha : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Wkp.derivIntervalRepresentativeL hab (U t) ⟨a, left_mem_Icc.2 hab.le⟩ = 0)
    (hU_hb : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Wkp.derivIntervalRepresentativeL hab (U t) ⟨b, right_mem_Icc.2 hab.le⟩ = 0)
    {E : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hE_mem : MemLp E 2 (volume.restrict (Ioo 0 T)))
    (hE_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∃ hpos_U : ∀ x : Icc a b,
        θ_hat ≤ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (U t)) x,
        E t = fisherEL hab hθ (U t) hpos_U)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (ht12 : t₁ ≤ t₂) :
    fisherFun hab (θ_n t₂) - fisherFun hab (θ_n t₁) ≤ ∫ s in Ioo t₁ t₂, ⟪E s, θ_nt s⟫_ℝ := by
  have := isFiniteMeasure_Ioo_fs 0 T
  rcases eq_or_lt_of_le ht12 with rfl | hlt
  · simp
  let τ : ℝ := t₂ - t₁
  have hτ : 0 < τ := sub_pos.2 hlt
  let T' : ℝ := T - t₁
  have hτT' : τ ≤ T' := by dsimp only [τ, T']; linarith [ht₂.2]
  have hT' : 0 < T' := lt_of_lt_of_le hτ hτT'
  let E_sh : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun s ↦ E (t₁ + s)
  let u'_sh : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun s ↦ θ_nt (t₁ + s)
  have hpre_T' : (fun s : ℝ ↦ t₁ + s) ⁻¹' Ioo t₁ T = Ioo 0 T' := by
    ext s; simp only [T', mem_preimage, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith
  have hmp_T' : MeasurePreserving (fun s : ℝ ↦ t₁ + s) (volume.restrict (Ioo 0 T'))
      (volume.restrict (Ioo t₁ T)) :=
    hpre_T' ▸ (measurePreserving_add_left volume t₁).restrict_preimage measurableSet_Ioo
  have hE_sh : MemLp E_sh 2 (volume.restrict (Ioo 0 T')) :=
    (hE_mem.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left ht₁.1)
      le_rfl)).comp_measurePreserving hmp_T'
  have hu'_sh : MemLp u'_sh 2 (volume.restrict (Ioo 0 T')) :=
    (hsol.2.2.1.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left ht₁.1)
      le_rfl)).comp_measurePreserving hmp_T'
  have hrhs_tend := steklov_inner_tendsto hτ hτT' hE_sh hu'_sh
  have hrhs_eq : ∫ s in Ioo 0 τ, ⟪E_sh s, u'_sh s⟫_ℝ = ∫ s in Ioo t₁ t₂, ⟪E s, θ_nt s⟫_ℝ := by
    let F_rhs : ℝ → ℝ := (Ioo t₁ t₂).indicator (fun t ↦ ⟪E t, θ_nt t⟫_ℝ)
    have hF_eq : (fun s ↦ F_rhs (t₁ + s)) =
        (Ioo 0 τ).indicator (fun s ↦ ⟪E_sh s, u'_sh s⟫_ℝ) := by
      ext s; simp only [F_rhs, E_sh, u'_sh, τ, Set.indicator_apply, mem_Ioo]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; exact h2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · exfalso; exact h1 ⟨by linarith [h2.1], by linarith [h2.2]⟩
      · rfl
    rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← hF_eq, integral_add_left_eq_self F_rhs t₁]
  rw [hrhs_eq] at hrhs_tend
  let g_F : ℝ → ℝ := fun s ↦ fisherFun hab (θ_n (t₁ + s))
  have hgF_cont : ContinuousOn g_F (Icc 0 τ) :=
    (continuousOn_fisherFun hab hθ hsol.1 hpos).comp
      (by fun_prop : Continuous fun s : ℝ ↦ t₁ + s).continuousOn
      fun s hs ↦ ⟨by linarith [ht₁.1, hs.1], by linarith [ht₂.2, hs.2]⟩
  have hgF_int : IntegrableOn g_F (Ioo 0 τ) volume :=
    hgF_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hlhs_tend : Tendsto (fun h ↦ (1 / h) * ∫ s in Ioo 0 (τ - h), (g_F (s + h) - g_F s))
      (𝓝[>] 0) (𝓝 (g_F τ - g_F 0)) := by
    have hlim_diff := (tendsto_steklov_right_endpoint hτ hgF_cont).sub
      (tendsto_steklov_left_endpoint hτ hgF_cont)
    refine hlim_diff.congr' ?_
    filter_upwards [inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hτ)))
      self_mem_nhdsWithin] with h ⟨(hhτ2 : h < τ / 2), (hh : 0 < h)⟩
    have hhτ : h < τ - h := by linarith
    have hh_lt_τ : h < τ := by linarith
    have hshift_F : ∫ s in Ioo 0 (τ - h), g_F (s + h) = ∫ s in Ioo h τ, g_F s := by
      let F_sh : ℝ → ℝ := (Ioo h τ).indicator g_F
      have hF_eq : (fun s ↦ F_sh (s + h)) = (Ioo 0 (τ - h)).indicator (fun s ↦ g_F (s + h)) := by
        ext s; simp only [F_sh, Set.indicator_apply, mem_Ioo]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; exact h2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
        · exfalso; exact h1 ⟨by linarith [h2.1], by linarith [h2.2]⟩
        · rfl
      rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
        ← MeasureTheory.integral_indicator measurableSet_Ioo,
        ← hF_eq, integral_add_right_eq_self F_sh h]
    have hi1 : IntegrableOn (fun s ↦ g_F (s + h)) (Ioo 0 (τ - h)) volume :=
      (hgF_cont.comp (by fun_prop : Continuous fun s : ℝ ↦ s + h).continuousOn
        fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hi2 : IntegrableOn g_F (Ioo 0 (τ - h)) volume :=
      hgF_int.mono_set (Ioo_subset_Ioo_right (by linarith))
    have hsplit1 : ∫ s in Ioo h τ, g_F s =
        (∫ s in Ioo h (τ - h), g_F s) + ∫ s in Ioo (τ - h) τ, g_F s := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
          measurableSet_Ioc
          (hgF_cont.integrableOn_Icc.mono_set fun s hs ↦
            ⟨hh.le.trans hs.1.le, hs.2.trans (by linarith)⟩)
          (hgF_cont.integrableOn_Icc.mono_set fun s hs ↦
            ⟨(by linarith : 0 ≤ τ - h).trans hs.1.le, hs.2⟩),
        Ioc_union_Ioc_eq_Ioc hhτ.le (by linarith)]
    have hsplit2 : ∫ s in Ioo 0 (τ - h), g_F s =
        (∫ s in Ioo 0 h, g_F s) + ∫ s in Ioo h (τ - h), g_F s := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
          measurableSet_Ioc
          (hgF_cont.integrableOn_Icc.mono_set fun s hs ↦
            ⟨hs.1.le, hs.2.trans hh_lt_τ.le⟩)
          (hgF_cont.integrableOn_Icc.mono_set fun s hs ↦
            ⟨hh.le.trans hs.1.le, hs.2.trans (by linarith)⟩),
        Ioc_union_Ioc_eq_Ioc hh.le hhτ.le]
    rw [integral_sub hi1 hi2, hshift_F, hsplit1, hsplit2]
    ring
  have hineq_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (1 / h) * ∫ s in Ioo 0 (τ - h), (g_F (s + h) - g_F s) ≤
      (1 / h) * ∫ s in Ioo 0 (τ - h), ⟪E_sh (s + h), ∫ r in s..(s + h), u'_sh r⟫_ℝ := by
    filter_upwards [inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds hτ)) self_mem_nhdsWithin] with
      h ⟨(hhτ : h < τ), (hh : 0 < h)⟩
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpre_h : (fun s : ℝ ↦ t₁ + (s + h)) ⁻¹' Ioo (t₁ + h) t₂ = Ioo 0 (τ - h) := by
      ext s; simp only [τ, mem_preimage, mem_Ioo]
      constructor <;> intro H <;> constructor <;> linarith
    have hmp_h : MeasurePreserving (fun s : ℝ ↦ t₁ + (s + h)) (volume.restrict (Ioo 0 (τ - h)))
        (volume.restrict (Ioo (t₁ + h) t₂)) := by
      rw [← hpre_h]
      exact ((measurePreserving_add_left volume t₁).comp
        (measurePreserving_add_right volume h)).restrict_preimage measurableSet_Ioo
    have hsub_h : Ioo (t₁ + h) t₂ ⊆ Ioo 0 T :=
      fun t ht ↦ ⟨by linarith [ht₁.1, hh, ht.1], ht.2.trans_le ht₂.2⟩
    have hae_E :=
      hmp_h.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset hsub_h hE_ae)
    have hae_lo :=
      hmp_h.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset hsub_h hU_lo)
    have hae_ha :=
      hmp_h.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset hsub_h hU_ha)
    have hae_hb :=
      hmp_h.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset hsub_h hU_hb)
    have hi_L : IntegrableOn (fun s ↦ g_F (s + h) - g_F s) (Ioo 0 (τ - h)) volume := by
      have hcont_sub : ContinuousOn (fun s ↦ g_F (s + h) - g_F s) (Icc 0 (τ - h)) :=
        (hgF_cont.comp (by fun_prop : Continuous fun s : ℝ ↦ s + h).continuousOn
          fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩).sub
          (hgF_cont.mono (Icc_subset_Icc_right (by linarith)))
      exact hcont_sub.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi_R : IntegrableOn (fun s ↦ ⟪E_sh (s + h), ∫ r in s..(s + h), u'_sh r⟫_ℝ)
        (Ioo 0 (τ - h)) volume := by
      have hE_sub : MemLp (fun s ↦ E_sh (s + h)) 2 (volume.restrict (Ioo 0 (τ - h))) :=
        (hE_mem.mono_measure (Measure.restrict_mono hsub_h le_rfl)).comp_measurePreserving hmp_h
      have hprim := TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
        (hu'_sh.integrable one_le_two) ⟨le_rfl, hT'.le⟩
      have hprim_diff : ContinuousOn (fun s ↦ ∫ r in s..(s + h), u'_sh r) (Icc 0 (τ - h)) := by
        refine ((hprim.comp (by fun_prop : Continuous fun s : ℝ ↦ s + h).continuousOn fun s hs ↦
          ⟨by linarith [hs.1], by linarith [hs.2, hτT']⟩).sub
          (hprim.mono (Icc_subset_Icc_right (by linarith [hτT'])))).congr fun s hs ↦ ?_
        have hi1 : IntervalIntegrable u'_sh volume 0 s :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (a := 0) (b := s) hs.1).mpr
            (IntegrableOn.mono_set (hu'_sh.integrable one_le_two) fun r hr ↦
              ⟨hr.1, by linarith [hr.2, hs.2, hτT']⟩)
        have hi2 : IntervalIntegrable u'_sh volume s (s + h) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (a := s) (b := s + h)
            (by linarith [hh.le])).mpr
            (IntegrableOn.mono_set (hu'_sh.integrable one_le_two) fun r hr ↦
              ⟨by linarith [hs.1, hr.1], by linarith [hr.2, hs.2, hτT']⟩)
        dsimp only [Function.comp_def, Pi.sub_apply]
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, add_sub_cancel_left]
      have hprim_mem : MemLp (fun s ↦ ∫ r in s..(s + h), u'_sh r) 2
          (volume.restrict (Ioo 0 (τ - h))) :=
        memLp_two_Ioo_of_continuousOn_fs hprim_diff
      exact (hE_sub.norm.integrable_mul hprim_mem.norm).mono'
        (hE_sub.aestronglyMeasurable.inner hprim_mem.aestronglyMeasurable)
        (.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
    refine integral_mono_ae hi_L hi_R ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_E, hae_lo, hae_ha, hae_hb] with
      s hs ⟨_, hEt⟩ hlo hha hhb
    have htsh : t₁ + (s + h) ∈ Icc 0 T := ⟨by linarith [ht₁.1, hs.1], by linarith [ht₂.2, hs.2]⟩
    have hts : t₁ + s ∈ Icc 0 T := ⟨by linarith [ht₁.1, hs.1], by linarith [ht₂.2, hs.2]⟩
    have hconv := fisherFun_sub_ge_inner_fisherEL hab hθ (U (t₁ + (s + h))) hlo
      (hpos (t₁ + (s + h)) htsh) (hpos (t₁ + s) hts) hha hhb
    have hdiff_val : W1p.value (θ_n (t₁ + (s + h))) - W1p.value (θ_n (t₁ + s)) =
        ∫ r in s..(s + h), u'_sh r := by
      rw [hsol.2.2.2.1 _ htsh, hsol.2.2.2.1 _ hts, add_sub_add_left_eq_sub]
      have hi1 : IntervalIntegrable θ_nt volume 0 (t₁ + s) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (a := 0) (b := t₁ + s) hts.1).mpr
          ((hsol.2.2.1.integrable one_le_two).mono_measure
            (Measure.restrict_mono (Ioo_subset_Ioo_right hts.2) le_rfl))
      have hi2 : IntervalIntegrable θ_nt volume (t₁ + s) (t₁ + (s + h)) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (a := t₁ + s) (b := t₁ + (s + h))
          (by linarith [hh.le])).mpr
          ((hsol.2.2.1.integrable one_le_two).mono_measure (Measure.restrict_mono
            (Ioo_subset_Ioo hts.1 (by linarith [htsh.2])) le_rfl))
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, add_sub_cancel_left]
      exact (intervalIntegral.integral_comp_add_left (a := s) (b := s + h) θ_nt t₁).symm
    have hsub_inner : ⟪E_sh (s + h), ∫ r in s..(s + h), u'_sh r⟫_ℝ =
        -⟪fisherEL hab hθ (U (t₁ + (s + h))) (hlo ▸ hpos (t₁ + (s + h)) htsh),
          W1p.value (θ_n (t₁ + s)) - W1p.value (θ_n (t₁ + (s + h)))⟫_ℝ := by
      dsimp only [E_sh]
      rw [hEt, ← hdiff_val, ← inner_neg_right, neg_sub]
    dsimp only [g_F]; rw [hsub_inner]; linarith
  have hfinal := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend hineq_ev
  simpa only [g_F, τ, add_sub_cancel, add_zero] using hfinal

end Papers.arxiv_2303_12522
