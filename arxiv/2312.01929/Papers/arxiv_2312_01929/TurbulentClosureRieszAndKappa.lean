module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pritpal Matharu, Bartosz Protas,
   "Adjoint-Based Enforcement of State Constraints in PDE Optimization Problems",
   arXiv:2312.01929 (v2), https://arxiv.org/abs/2312.01929v2, DOI:
   https://doi.org/10.1016/j.jcp.2024.113298. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01929.TurbulentClosureAdjoint
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Pushforward Riesz Gradients, Fourth-Order BVP Bridges, and $\kappa_3 / \kappa_4$ Tests

Formalizes the Radon–Nikodym pushforward representation of the $L^2(0, 1)$ closure gradient and
enstrophy normal element, $H^2(0, 1; \ell_1, \ell_2)$ Riesz representers and classical fourth-order
BVP bridges, subspace invariance of projected closure gradient flows, and Section 4.2 benchmarks
together with $\kappa_3 / \kappa_4$ state-sensitivity convergence (`arXiv:2312.01929v2`,
Sections 3.3 and 4.2) under standard Lean axioms.

## Source correspondence

* `mp23a_v14x.tex` (`arXiv:2312.01929v2`):
  Section 3.3,
  and Section 4.2.

## Formalization Notes

None (see `TurbulentClosureAdjoint.lean` for `\label{eq:Pert}` and `\label{eq:AdjJ2}`).
-/

public section
noncomputable section
namespace Papers.arxiv_2312_01929

open Filter InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix Topology

/-! ### Section 1: Pushforward Measures, Radon–Nikodym Densities, and $L^2(0, 1)$ Gradients -/

section PushforwardMeasuresAndGradL2

private theorem torusBox_eq' :
    torusBox = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) ⁻¹' Ioo 0 (2 * Real.pi)) ∩
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) ⁻¹' Ioo 0 (2 * Real.pi)) := by
  ext x; simp [mem_torusBox_iff]

private theorem measurableSet_torusBox' : MeasurableSet torusBox := by
  rw [torusBox_eq']
  exact (measurableSet_Ioo.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).inter
    (measurableSet_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable)

private theorem isCompact_torusBoxClosure' :
    IsCompact ((fun p : ℝ × ℝ ↦ vec2Mk p.1 p.2) ''
      (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi))) :=
  (isCompact_Icc.prod isCompact_Icc).image continuous_vec2Mk

private theorem torusBox_subset_torusBoxClosure' :
    torusBox ⊆ (fun p : ℝ × ℝ ↦ vec2Mk p.1 p.2) ''
      (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)) := fun x hx ↦
  ⟨(x 0, x 1), ⟨Ioo_subset_Icc_self ((mem_torusBox_iff x).mp hx).1,
    Ioo_subset_Icc_self ((mem_torusBox_iff x).mp hx).2⟩, vec2Mk_eta x⟩

private theorem volume_torusBox_ne_top' : volume torusBox ≠ (∞ : ℝ≥0∞) :=
  ne_top_of_le_ne_top isCompact_torusBoxClosure'.measure_lt_top.ne
    (measure_mono torusBox_subset_torusBoxClosure')

/-- Space-time product measure $(dt \otimes dx)$ on $(0, T) \times (0, 2\pi)^2$. -/
def spaceTimeTorusMeasure (T : ℝ) : Measure (ℝ × Vec2) :=
  (volume.restrict (Ioo 0 T)).prod (volume.restrict torusBox)

theorem spaceTimeTorusMeasure_def (T : ℝ) : spaceTimeTorusMeasure T =
    (volume.restrict (Ioo 0 T)).prod (volume.restrict torusBox) := by rfl

/-- Finiteness of `spaceTimeTorusMeasure T` for every $T \in \mathbb{R}$. -/
theorem isFiniteMeasure_spaceTimeTorusMeasure (T : ℝ) :
    IsFiniteMeasure (spaceTimeTorusMeasure T) := by
  have h1 : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have h2 : IsFiniteMeasure (volume.restrict torusBox) :=
    isFiniteMeasure_restrict.2 volume_torusBox_ne_top'
  rw [spaceTimeTorusMeasure_def]; exact @Measure.prod.instIsFiniteMeasure _ _ _ _ _ _ h1 h2

/-- Normalized gradient-squared state map
$\sigma(t, x) = \|\nabla \tilde{\omega}(t, x)\|^2 / s_{\max}$. -/
def strainStateMap (smax : ℝ) (tw : ℝ → Vec2 → ℝ) (p : ℝ × Vec2) : ℝ :=
  ‖∇ (tw p.1) p.2‖ ^ 2 / smax

theorem strainStateMap_def (smax tw p) :
    strainStateMap smax tw p = ‖∇ (tw p.1) p.2‖ ^ 2 / smax := by rfl

/-- Integrability of space-time continuous functions on $[0, T] \times \mathbb{R}^2$ with respect
to `spaceTimeTorusMeasure T`. -/
theorem integrable_spaceTimeTorus_of_continuousOn {T : ℝ} {F : ℝ × Vec2 → ℝ}
    (hF : ContinuousOn F (Icc 0 T ×ˢ univ)) : Integrable F (spaceTimeTorusMeasure T) := by
  have hfin : (volume.prod volume) (Ioo 0 T ×ˢ torusBox) ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
      volume_torusBox_ne_top'
  rw [spaceTimeTorusMeasure_def, Measure.prod_restrict]
  exact ((hF.mono (Set.prod_mono Subset.rfl (subset_univ _))).integrableOn_of_subset_isCompact
    (isCompact_Icc.prod isCompact_torusBoxClosure') (measurableSet_Ioo.prod measurableSet_torusBox')
    (Set.prod_mono Ioo_subset_Icc_self torusBox_subset_torusBoxClosure') hfin).integrable

/-- Space-time Fubini identity equating $\int F\,d(\mathrm{spaceTimeTorusMeasure}\ T)$ with
$\int_0^T \mathrm{torusIntegral}(F(t, \cdot))\,dt$ for $0 \le T$. -/
theorem integral_spaceTimeTorus_eq_iterated {T : ℝ} (hT : 0 ≤ T) {F : ℝ × Vec2 → ℝ}
    (hF : Integrable F (spaceTimeTorusMeasure T)) :
    ∫ p, F p ∂spaceTimeTorusMeasure T = ∫ t in (0 : ℝ)..T, torusIntegral (fun x ↦ F (t, x)) := by
  rw [spaceTimeTorusMeasure_def] at hF ⊢
  rw [MeasureTheory.integral_prod _ hF, intervalIntegral.integral_of_le hT,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [hF.prod_right_ae] with t ht
  exact (torusIntegral_eq_setIntegral ht).symm

/-- Pushforward of `spaceTimeTorusMeasure T` under `strainStateMap smax tw`. -/
def gradPushforwardMeasure (T smax : ℝ) (tw : ℝ → Vec2 → ℝ) : Measure ℝ :=
  (spaceTimeTorusMeasure T).map (strainStateMap smax tw)

theorem gradPushforwardMeasure_def (T smax tw) : gradPushforwardMeasure T smax tw =
    (spaceTimeTorusMeasure T).map (strainStateMap smax tw) := by rfl

/-- Positive weighted pushforward measure $\sigma_* (w^+\,dt\,dx)$ under `strainStateMap`. -/
def weightedPushforwardPos (T smax : ℝ) (tw : ℝ → Vec2 → ℝ) (w : ℝ × Vec2 → ℝ) : Measure ℝ :=
  ((spaceTimeTorusMeasure T).withDensity
    (fun p ↦ ENNReal.ofReal (max (w p) 0))).map (strainStateMap smax tw)

theorem weightedPushforwardPos_def (T smax tw w) : weightedPushforwardPos T smax tw w =
    ((spaceTimeTorusMeasure T).withDensity
      (fun p ↦ ENNReal.ofReal (max (w p) 0))).map (strainStateMap smax tw) := by rfl

/-- Negative weighted pushforward measure $\sigma_* (w^-\,dt\,dx)$ under `strainStateMap`. -/
def weightedPushforwardNeg (T smax : ℝ) (tw : ℝ → Vec2 → ℝ) (w : ℝ × Vec2 → ℝ) : Measure ℝ :=
  ((spaceTimeTorusMeasure T).withDensity
    (fun p ↦ ENNReal.ofReal (max (-w p) 0))).map (strainStateMap smax tw)

theorem weightedPushforwardNeg_def (T smax tw w) : weightedPushforwardNeg T smax tw w =
    ((spaceTimeTorusMeasure T).withDensity
      (fun p ↦ ENNReal.ofReal (max (-w p) 0))).map (strainStateMap smax tw) := by rfl

/-- Radon–Nikodym $L^1(0, 1)$ pushforward density
$\frac{d(\sigma_* (w^+ dt\,dx))}{d\sigma} - \frac{d(\sigma_* (w^- dt\,dx))}{d\sigma}$. -/
def rnDerivPushforwardDensity (T smax : ℝ) (tw : ℝ → Vec2 → ℝ) (w : ℝ × Vec2 → ℝ) (σ : ℝ) : ℝ :=
  ((weightedPushforwardPos T smax tw w).rnDeriv (volume.restrict (Ioo 0 1)) σ).toReal -
    ((weightedPushforwardNeg T smax tw w).rnDeriv (volume.restrict (Ioo 0 1)) σ).toReal

theorem rnDerivPushforwardDensity_def (T smax tw w σ) :
    rnDerivPushforwardDensity T smax tw w σ =
      ((weightedPushforwardPos T smax tw w).rnDeriv (volume.restrict (Ioo 0 1)) σ).toReal -
        ((weightedPushforwardNeg T smax tw w).rnDeriv (volume.restrict (Ioo 0 1)) σ).toReal := by
  rfl

private theorem aemeasurable_of_ac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} (h : ν ≪ μ) {f : α → β} (hf : AEMeasurable f μ) : AEMeasurable f ν :=
  hf.measurable_mk.aemeasurable.congr
    (hf.ae_eq_mk.filter_mono (Measure.ae_le_iff_absolutelyContinuous.2 h)).symm

private theorem map_withDensity_ac_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} (f : α → ℝ≥0∞) {g : α → β} (hg : AEMeasurable g μ) :
    ((μ.withDensity f).map g) ≪ (μ.map g) :=
  Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ by
    have h1 := withDensity_absolutelyContinuous μ f
    rw [Measure.map_apply_of_aemeasurable (aemeasurable_of_ac h1 hg) hs]
    rw [Measure.map_apply_of_aemeasurable hg hs] at hzero
    exact h1 hzero

/-- Absolute continuity of `weightedPushforwardPos` with respect to `gradPushforwardMeasure`. -/
theorem weightedPushforwardPos_ac_gradPushforward (T smax : ℝ) (tw : ℝ → Vec2 → ℝ)
    (w : ℝ × Vec2 → ℝ) (hsmap : AEMeasurable (strainStateMap smax tw) (spaceTimeTorusMeasure T)) :
    weightedPushforwardPos T smax tw w ≪ gradPushforwardMeasure T smax tw :=
  map_withDensity_ac_map _ hsmap

/-- Absolute continuity of `weightedPushforwardNeg` with respect to `gradPushforwardMeasure`. -/
theorem weightedPushforwardNeg_ac_gradPushforward (T smax : ℝ) (tw : ℝ → Vec2 → ℝ)
    (w : ℝ × Vec2 → ℝ) (hsmap : AEMeasurable (strainStateMap smax tw) (spaceTimeTorusMeasure T)) :
    weightedPushforwardNeg T smax tw w ≪ gradPushforwardMeasure T smax tw :=
  map_withDensity_ac_map _ hsmap

private theorem integral_weightedPushforward_eq {T smax : ℝ} {tw : ℝ → Vec2 → ℝ}
    {dφ : ℝ → ℝ} {u₀ : ℝ × Vec2 → ℝ} (hu_nn : ∀ p, 0 ≤ u₀ p)
    (hu_int : Integrable u₀ (spaceTimeTorusMeasure T))
    (hsmap : AEMeasurable (strainStateMap smax tw) (spaceTimeTorusMeasure T))
    (h_ac : ((spaceTimeTorusMeasure T).withDensity (fun p ↦ ENNReal.ofReal (u₀ p))).map
      (strainStateMap smax tw) ≪ volume.restrict (Ioo 0 1))
    (hdφ : ContinuousOn dφ (Icc 0 1)) :
    let μ := spaceTimeTorusMeasure T
    let ν := volume.restrict (Ioo (0 : ℝ) 1)
    let μ_u := (μ.withDensity (fun p ↦ ENNReal.ofReal (u₀ p))).map (strainStateMap smax tw)
    (Integrable (fun p ↦ u₀ p * dφ (strainStateMap smax tw p)) μ ∧
      IntervalIntegrable (fun σ ↦ (μ_u.rnDeriv ν σ).toReal * dφ σ) volume 0 1) ∧
    ∫ p, u₀ p * dφ (strainStateMap smax tw p) ∂μ =
      ∫ σ in (0 : ℝ)..1, (μ_u.rnDeriv ν σ).toReal * dφ σ := by
  intro μ ν μ_u
  have hμ := isFiniteMeasure_spaceTimeTorusMeasure T
  have hρ := isFiniteMeasure_withDensity_ofReal hu_int.hasFiniteIntegral
  have hμu : IsFiniteMeasure μ_u := Measure.isFiniteMeasure_map _ _
  let ρ := μ.withDensity (fun p ↦ ENNReal.ofReal (u₀ p))
  let dphi_ext : ℝ → ℝ := (Ioo 0 1).indicator (fun r ↦ dφ (projIcc 0 1 zero_le_one r))
  have hdphi_meas : Measurable dphi_ext :=
    (hdφ.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one)))
      fun r ↦ (projIcc 0 1 zero_le_one r).2).measurable.indicator measurableSet_Ioo
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hdφ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (left_mem_Icc.2 zero_le_one))
  have hdphi_bdd : ∀ r : ℝ, ‖dphi_ext r‖ ≤ C := fun r ↦ by
    by_cases hr : r ∈ Ioo (0 : ℝ) 1
    · simp only [dphi_ext, indicator_of_mem hr]; exact hC _ (projIcc 0 1 zero_le_one r).2
    · simp only [dphi_ext, indicator_of_notMem hr, norm_zero]; exact hC0
  have hsmap_ρ : AEMeasurable (strainStateMap smax tw) ρ :=
    aemeasurable_of_ac (withDensity_absolutelyContinuous _ _) hsmap
  have hae_ρ : ∀ᵐ p ∂ρ, strainStateMap smax tw p ∈ Ioo (0 : ℝ) 1 :=
    ae_of_ae_map hsmap_ρ ((ae_restrict_mem measurableSet_Ioo).filter_mono
      (Measure.ae_le_iff_absolutelyContinuous.2 h_ac))
  let u_mk := hu_int.aestronglyMeasurable.mk u₀
  have hu_eq_mk : u₀ =ᵐ[μ] u_mk := hu_int.aestronglyMeasurable.ae_eq_mk
  have hae_μ_mk : ∀ᵐ p ∂μ, u_mk p ≠ 0 → strainStateMap smax tw p ∈ Ioo (0 : ℝ) 1 := by
    have hae_ρ' : ∀ᵐ p ∂μ.withDensity (fun p ↦ ENNReal.ofReal (u_mk p)),
        strainStateMap smax tw p ∈ Ioo (0 : ℝ) 1 :=
      (withDensity_congr_ae (hu_eq_mk.fun_comp ENNReal.ofReal)) ▸ hae_ρ
    rw [ae_withDensity_iff hu_int.aestronglyMeasurable.measurable_mk.ennreal_ofReal] at hae_ρ'
    filter_upwards [hae_ρ', hu_eq_mk] with p hp hmk hne
    exact hp fun h0 ↦ hne (by linarith [ENNReal.ofReal_eq_zero.1 h0, hmk ▸ hu_nn p])
  have hint_L : Integrable (fun p ↦ u₀ p * dφ (strainStateMap smax tw p)) μ :=
    (hu_int.bdd_mul (hdphi_meas.comp_aemeasurable hsmap).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ hdphi_bdd (strainStateMap smax tw p))).congr <| by
      filter_upwards [hae_μ_mk, hu_eq_mk] with p hp hmk
      by_cases h0 : u₀ p = 0
      · simp [h0]
      · have hm := hp (hmk ▸ h0)
        simp only [Function.comp_apply, dphi_ext, indicator_of_mem hm,
          projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hm)]; ring
  have hint_R : IntervalIntegrable (fun σ ↦ (μ_u.rnDeriv ν σ).toReal * dφ σ) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hrn := Measure.integrableOn_toReal_rnDeriv (μ := μ_u) (ν := ν) (s := univ)
      (@measure_ne_top _ _ _ hμu univ)
    rw [integrableOn_univ] at hrn
    have hint_mul : Integrable (fun σ ↦ dφ σ * (μ_u.rnDeriv ν σ).toReal) ν :=
      hrn.bdd_mul (hdφ.aestronglyMeasurable_of_subset_isCompact
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self)
        ((ae_restrict_mem measurableSet_Ioo).mono fun σ hσ ↦ hC σ (Ioo_subset_Icc_self hσ))
    change Integrable (fun σ ↦ (μ_u.rnDeriv ν σ).toReal * dφ σ) ν
    exact hint_mul.congr (Eventually.of_forall fun σ ↦ mul_comm _ _)
  refine ⟨⟨hint_L, hint_R⟩, ?_⟩
  have h1 : ∫ σ in (0 : ℝ)..1, (μ_u.rnDeriv ν σ).toReal * dφ σ =
      ∫ σ, (μ_u.rnDeriv ν σ).toReal * dphi_ext σ ∂ν := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun σ hσ ↦ by
      simp only [dphi_ext, indicator_of_mem hσ,
        projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hσ)])
  have h5 : ∫ p, dφ (strainStateMap smax tw p) ∂ρ =
      ∫ p, u₀ p * dφ (strainStateMap smax tw p) ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀
      hu_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hu_nn p), smul_eq_mul])
  have hae_dφ_ρ : (fun p ↦ dphi_ext (strainStateMap smax tw p)) =ᵐ[ρ]
      fun p ↦ dφ (strainStateMap smax tw p) :=
    hae_ρ.mono fun p hp ↦ by
      simp only [dphi_ext, indicator_of_mem hp,
        projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hp)]
  rw [h1, MeasureTheory.integral_toReal_rnDeriv_mul h_ac,
    MeasureTheory.integral_map hsmap_ρ hdphi_meas.aestronglyMeasurable,
    integral_congr_ae hae_dφ_ρ, h5]

/-- General pushforward change-of-variables formula. -/
theorem integral_weight_mul_comp_strainStateMap {T smax : ℝ} {tw : ℝ → Vec2 → ℝ}
    {dφ : ℝ → ℝ} {w₀ : ℝ × Vec2 → ℝ}
    (hw : Integrable w₀ (spaceTimeTorusMeasure T))
    (hsmap : AEMeasurable (strainStateMap smax tw) (spaceTimeTorusMeasure T))
    (hpos : weightedPushforwardPos T smax tw w₀ ≪ volume.restrict (Ioo 0 1))
    (hneg : weightedPushforwardNeg T smax tw w₀ ≪ volume.restrict (Ioo 0 1))
    (hdφ : ContinuousOn dφ (Icc 0 1)) :
    ∫ p, w₀ p * dφ (strainStateMap smax tw p) ∂spaceTimeTorusMeasure T =
      ∫ σ in (0 : ℝ)..1, rnDerivPushforwardDensity T smax tw w₀ σ * dφ σ := by
  have hp := integral_weightedPushforward_eq (tw := tw) (smax := smax)
    (fun p ↦ le_max_right (w₀ p) 0) hw.pos_part hsmap hpos hdφ
  have hn := integral_weightedPushforward_eq (tw := tw) (smax := smax)
    (fun p ↦ le_max_right (-w₀ p) 0) hw.neg.pos_part hsmap hneg hdφ
  simp_rw [← weightedPushforwardPos_def] at hp; simp_rw [← weightedPushforwardNeg_def] at hn
  have hsub : (fun p ↦ w₀ p * dφ (strainStateMap smax tw p)) = fun p ↦
      max (w₀ p) 0 * dφ (strainStateMap smax tw p) -
        max (-w₀ p) 0 * dφ (strainStateMap smax tw p) := funext fun p ↦ by
    have hm : max (w₀ p) 0 - max (-w₀ p) 0 = w₀ p := by
      rcases le_total 0 (w₀ p) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
    rw [← sub_mul, hm]
  rw [hsub, integral_sub hp.1.1 hn.1.1, hp.2, hn.2,
    show (fun σ ↦ rnDerivPushforwardDensity T smax tw w₀ σ * dφ σ) = fun σ ↦
      ((weightedPushforwardPos T smax tw w₀).rnDeriv (volume.restrict (Ioo 0 1)) σ).toReal * dφ σ -
      ((weightedPushforwardNeg T smax tw w₀).rnDeriv (volume.restrict (Ioo 0 1)) σ).toReal * dφ σ
      from funext fun σ ↦ by rw [rnDerivPushforwardDensity_def]; ring,
    intervalIntegral.integral_sub hp.1.2 hn.1.2]

/-- Space-time adjoint pairing combined with the Radon–Nikodym pushforward change of variables
`\label{eq:dJ2b}`. -/
theorem integral_strain_pushforward {T νN α η ν₀ smax : ℝ} {φ φ' dφ : ℝ → ℝ}
    {tw tψ tw' tψ' W twStar tψStar : ℝ → Vec2 → ℝ}
    (htw_reg : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (tw t) ∧ ContDiff ℝ 2 (tψ t) ∧
      IsDoublyTwoPiPeriodic (tw t) ∧ IsDoublyTwoPiPeriodic (tψ t))
    (hpert : SolvesLESPerturbation T νN α η ν₀ smax φ φ' dφ tw tψ tw' tψ')
    (hadj : SolvesLESAdjoint T νN α η ν₀ smax φ φ' tw tψ W twStar tψStar)
    (hflux' : ∀ t ∈ Ioc 0 T, ContDiff ℝ 1 (fun y ↦
      eddyFluxLinearized νN η ν₀ smax φ φ' (∇ (tw t) y) (∇ (tw' t) y)))
    (hfluxStar : ∀ t ∈ Ioc 0 T, ContDiff ℝ 1 (fun y ↦
      eddyFluxLinearized νN η ν₀ smax φ φ' (∇ (tw t) y) (∇ (twStar t) y)))
    (hc_w' : ContinuousOn (Function.uncurry tw') (Icc 0 T ×ˢ univ))
    (hc_wStar : ContinuousOn (Function.uncurry twStar) (Icc 0 T ×ˢ univ))
    (hc_dw' : ContinuousOn (fun p : ℝ × Vec2 ↦ derivWithin (fun s ↦ tw' s p.2) (Icc 0 T) p.1)
      (Icc 0 T ×ˢ univ))
    (hc_dwStar : ContinuousOn (fun p : ℝ × Vec2 ↦ derivWithin (fun s ↦ twStar s p.2) (Icc 0 T) p.1)
      (Icc 0 T ×ˢ univ))
    (hc_w0 : ContinuousOn (fun p : ℝ × Vec2 ↦ -(eddyViscosityBase η ν₀ (‖∇ (tw p.1) p.2‖ ^ 2) *
      ⟪∇ (tw p.1) p.2, ∇ (twStar p.1) p.2⟫_ℝ)) (Icc 0 T ×ˢ univ))
    (hc_rhs : ContinuousOn (fun p : ℝ × Vec2 ↦ eddyViscosityBase η ν₀ (‖∇ (tw p.1) p.2‖ ^ 2) *
      ⟪∇ (tw p.1) p.2, ∇ (twStar p.1) p.2⟫_ℝ * dφ (‖∇ (tw p.1) p.2‖ ^ 2 / smax))
      (Icc 0 T ×ˢ univ))
    (hdφ : ContinuousOn dφ (Icc 0 1))
    (hsmap : AEMeasurable (strainStateMap smax tw) (spaceTimeTorusMeasure T))
    (hpos : weightedPushforwardPos T smax tw (fun p ↦
      -(eddyViscosityBase η ν₀ (‖∇ (tw p.1) p.2‖ ^ 2) *
        ⟪∇ (tw p.1) p.2, ∇ (twStar p.1) p.2⟫_ℝ)) ≪ volume.restrict (Ioo 0 1))
    (hneg : weightedPushforwardNeg T smax tw (fun p ↦
      -(eddyViscosityBase η ν₀ (‖∇ (tw p.1) p.2‖ ^ 2) *
        ⟪∇ (tw p.1) p.2, ∇ (twStar p.1) p.2⟫_ℝ)) ≪ volume.restrict (Ioo 0 1)) :
    let w₀ : ℝ × Vec2 → ℝ := fun p ↦ -(eddyViscosityBase η ν₀ (‖∇ (tw p.1) p.2‖ ^ 2) *
      ⟪∇ (tw p.1) p.2, ∇ (twStar p.1) p.2⟫_ℝ)
    ∫ t in (0 : ℝ)..T, torusIntegral (fun x ↦ W t x * tw' t x) =
      ∫ σ in (0 : ℝ)..1, rnDerivPushforwardDensity T smax tw w₀ σ * dφ σ := by
  intro w₀; have hT : 0 < T := ((solvesLESPerturbation_def ..).1 hpert).1
  have hint_prod : Integrable (fun p : ℝ × Vec2 ↦
      w₀ p * dφ (strainStateMap smax tw p)) (spaceTimeTorusMeasure T) :=
    integrable_spaceTimeTorus_of_continuousOn <| by
      rw [show (fun p : ℝ × Vec2 ↦ w₀ p * dφ (strainStateMap smax tw p)) = fun p ↦
          -(eddyViscosityBase η ν₀ (‖∇ (tw p.1) p.2‖ ^ 2) *
            ⟪∇ (tw p.1) p.2, ∇ (twStar p.1) p.2⟫_ℝ * dφ (‖∇ (tw p.1) p.2‖ ^ 2 / smax)) from
        funext fun p ↦ by rw [strainStateMap_def]; ring]
      exact hc_rhs.neg
  have hneg_iter : -∫ t in (0 : ℝ)..T, torusIntegral (fun x ↦
      eddyViscosityBase η ν₀ (‖∇ (tw t) x‖ ^ 2) * ⟪∇ (tw t) x, ∇ (twStar t) x⟫_ℝ *
        dφ (‖∇ (tw t) x‖ ^ 2 / smax)) =
      ∫ p, w₀ p * dφ (strainStateMap smax tw p) ∂spaceTimeTorusMeasure T := by
    rw [integral_spaceTimeTorus_eq_iterated hT.le hint_prod, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← torusIntegral_neg]; congr 1; ext x; rw [strainStateMap_def]; ring
  exact (les_adjoint_gradient_pairing htw_reg hpert hadj hflux' hfluxStar hc_w' hc_wStar hc_dw'
    hc_dwStar hc_rhs).trans (hneg_iter.trans (integral_weight_mul_comp_strainStateMap
    (integrable_spaceTimeTorus_of_continuousOn hc_w0) hsmap hpos hneg hdφ))

/-- $L^2(0, 1)$ gradient $\nabla_\varphi^{L^2}\mathcal{J}(\sigma)$ of the palinstrophy objective
`\label{eq:gradL2b}`, defined via Radon–Nikodym pushforward density of the adjoint flux pairing
under `strainStateMap`. -/
def closureGradL2 (T η ν₀ smax : ℝ) (tw twStar : ℝ → Vec2 → ℝ) (σ : ℝ) : ℝ :=
  rnDerivPushforwardDensity T smax tw (fun p ↦ -(eddyViscosityBase η ν₀
    (‖∇ (tw p.1) p.2‖ ^ 2) * ⟪∇ (tw p.1) p.2, ∇ (twStar p.1) p.2⟫_ℝ)) σ

theorem closureGradL2_def (T η ν₀ smax tw twStar σ) : closureGradL2 T η ν₀ smax tw twStar σ =
    rnDerivPushforwardDensity T smax tw (fun p ↦ -(eddyViscosityBase η ν₀
      (‖∇ (tw p.1) p.2‖ ^ 2) * ⟪∇ (tw p.1) p.2, ∇ (twStar p.1) p.2⟫_ℝ)) σ := by rfl

/-- $L^2(0, 1)$ normal element $\mathcal{N}_\varphi^{L^2}(\sigma)$ of the enstrophy constraint
manifold `\label{eq:gradL2E0b}`. -/
def closureNormalL2 (T η ν₀ smax : ℝ) (tw tbwStar : ℝ → Vec2 → ℝ) (σ : ℝ) : ℝ :=
  rnDerivPushforwardDensity T smax tw (fun p ↦ -(eddyViscosityBase η ν₀
    (‖∇ (tw p.1) p.2‖ ^ 2) * ⟪∇ (tw p.1) p.2, ∇ (tbwStar p.1) p.2⟫_ℝ)) σ

theorem closureNormalL2_def (T η ν₀ smax tw tbwStar σ) :
    closureNormalL2 T η ν₀ smax tw tbwStar σ =
      rnDerivPushforwardDensity T smax tw (fun p ↦ -(eddyViscosityBase η ν₀
        (‖∇ (tw p.1) p.2‖ ^ 2) * ⟪∇ (tw p.1) p.2, ∇ (tbwStar p.1) p.2⟫_ℝ)) σ := by rfl

/-- Adjoint pushforward $L^2(0, 1)$ pairing `\label{eq:dJ2b}` for the palinstrophy objective. -/
theorem closureObj_pushforward_pairing {T D νN α η ν₀ smax : ℝ} {Ptarget : ℝ → ℝ}
    {φ φ' dφ : ℝ → ℝ} {tw tψ tw' tψ' twStar tψStar : ℝ → Vec2 → ℝ}
    (htw_reg : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (tw t) ∧ ContDiff ℝ 2 (tψ t) ∧
      IsDoublyTwoPiPeriodic (tw t) ∧ IsDoublyTwoPiPeriodic (tψ t))
    (hpert : SolvesLESPerturbation T νN α η ν₀ smax φ φ' dφ tw tψ tw' tψ')
    (hadj : SolvesLESObjAdjoint T D νN α η ν₀ smax Ptarget φ φ' tw tψ twStar tψStar)
    (hflux' : ∀ t ∈ Ioc 0 T, ContDiff ℝ 1 (fun y ↦
      eddyFluxLinearized νN η ν₀ smax φ φ' (∇ (tw t) y) (∇ (tw' t) y)))
    (hfluxStar : ∀ t ∈ Ioc 0 T, ContDiff ℝ 1 (fun y ↦
      eddyFluxLinearized νN η ν₀ smax φ φ' (∇ (tw t) y) (∇ (twStar t) y)))
    (hc_w' : ContinuousOn (Function.uncurry tw') (Icc 0 T ×ˢ univ))
    (hc_wStar : ContinuousOn (Function.uncurry twStar) (Icc 0 T ×ˢ univ))
    (hc_dw' : ContinuousOn (fun p : ℝ × Vec2 ↦ derivWithin (fun s ↦ tw' s p.2) (Icc 0 T) p.1)
      (Icc 0 T ×ˢ univ))
    (hc_dwStar : ContinuousOn (fun p : ℝ × Vec2 ↦ derivWithin (fun s ↦ twStar s p.2) (Icc 0 T) p.1)
      (Icc 0 T ×ˢ univ))
    (hc_w0 : ContinuousOn (fun p : ℝ × Vec2 ↦ -(eddyViscosityBase η ν₀ (‖∇ (tw p.1) p.2‖ ^ 2) *
      ⟪∇ (tw p.1) p.2, ∇ (twStar p.1) p.2⟫_ℝ)) (Icc 0 T ×ˢ univ))
    (hc_rhs : ContinuousOn (fun p : ℝ × Vec2 ↦ eddyViscosityBase η ν₀ (‖∇ (tw p.1) p.2‖ ^ 2) *
      ⟪∇ (tw p.1) p.2, ∇ (twStar p.1) p.2⟫_ℝ * dφ (‖∇ (tw p.1) p.2‖ ^ 2 / smax))
      (Icc 0 T ×ˢ univ))
    (hdφ : ContinuousOn dφ (Icc 0 1))
    (hsmap : AEMeasurable (strainStateMap smax tw) (spaceTimeTorusMeasure T))
    (hpos : weightedPushforwardPos T smax tw (fun p ↦
      -(eddyViscosityBase η ν₀ (‖∇ (tw p.1) p.2‖ ^ 2) *
        ⟪∇ (tw p.1) p.2, ∇ (twStar p.1) p.2⟫_ℝ)) ≪ volume.restrict (Ioo 0 1))
    (hneg : weightedPushforwardNeg T smax tw (fun p ↦
      -(eddyViscosityBase η ν₀ (‖∇ (tw p.1) p.2‖ ^ 2) *
        ⟪∇ (tw p.1) p.2, ∇ (twStar p.1) p.2⟫_ℝ)) ≪ volume.restrict (Ioo 0 1)) :
    (1 / D) * ∫ t in (0 : ℝ)..T, (Ptarget t - palinstrophy2D tw t) *
        torusIntegral (fun x ↦ Δ (tw t) x * tw' t x) =
      ∫ σ in (0 : ℝ)..1, closureGradL2 T η ν₀ smax tw twStar σ * dφ σ := by
  have h1 := les_obj_adjoint_gradient_pairing htw_reg hpert hadj hflux' hfluxStar hc_w' hc_wStar
    hc_dw' hc_dwStar hc_rhs
  have hadj' := (solvesLESObjAdjoint_def ..).1 hadj
  have h2 := integral_strain_pushforward htw_reg hpert hadj' hflux' hfluxStar hc_w' hc_wStar hc_dw'
    hc_dwStar hc_w0 hc_rhs hdφ hsmap hpos hneg
  have h3 := les_adjoint_gradient_pairing htw_reg hpert hadj' hflux' hfluxStar hc_w' hc_wStar
    hc_dw' hc_dwStar hc_rhs
  rw [h1, ← h3, h2]
  simp_rw [closureGradL2_def]

/-- Adjoint pushforward $L^2(0, 1)$ pairing `\label{eq:RieszE0}` for the time-averaged enstrophy
constraint. -/
theorem closureEnstrophy_pushforward_pairing {T νN α η ν₀ smax : ℝ}
    {φ φ' dφ : ℝ → ℝ} {tw tψ tw' tψ' tbwStar tbψStar : ℝ → Vec2 → ℝ}
    (htw_reg : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (tw t) ∧ ContDiff ℝ 2 (tψ t) ∧
      IsDoublyTwoPiPeriodic (tw t) ∧ IsDoublyTwoPiPeriodic (tψ t))
    (hpert : SolvesLESPerturbation T νN α η ν₀ smax φ φ' dφ tw tψ tw' tψ')
    (hadj : SolvesLESEnstrophyAdjoint T νN α η ν₀ smax φ φ' tw tψ tbwStar tbψStar)
    (hflux' : ∀ t ∈ Ioc 0 T, ContDiff ℝ 1 (fun y ↦
      eddyFluxLinearized νN η ν₀ smax φ φ' (∇ (tw t) y) (∇ (tw' t) y)))
    (hfluxStar : ∀ t ∈ Ioc 0 T, ContDiff ℝ 1 (fun y ↦
      eddyFluxLinearized νN η ν₀ smax φ φ' (∇ (tw t) y) (∇ (tbwStar t) y)))
    (hc_w' : ContinuousOn (Function.uncurry tw') (Icc 0 T ×ˢ univ))
    (hc_wStar : ContinuousOn (Function.uncurry tbwStar) (Icc 0 T ×ˢ univ))
    (hc_dw' : ContinuousOn (fun p : ℝ × Vec2 ↦ derivWithin (fun s ↦ tw' s p.2) (Icc 0 T) p.1)
      (Icc 0 T ×ˢ univ))
    (hc_dwStar : ContinuousOn (fun p : ℝ × Vec2 ↦ derivWithin (fun s ↦ tbwStar s p.2) (Icc 0 T) p.1)
      (Icc 0 T ×ˢ univ))
    (hc_w0 : ContinuousOn (fun p : ℝ × Vec2 ↦ -(eddyViscosityBase η ν₀ (‖∇ (tw p.1) p.2‖ ^ 2) *
      ⟪∇ (tw p.1) p.2, ∇ (tbwStar p.1) p.2⟫_ℝ)) (Icc 0 T ×ˢ univ))
    (hc_rhs : ContinuousOn (fun p : ℝ × Vec2 ↦ eddyViscosityBase η ν₀ (‖∇ (tw p.1) p.2‖ ^ 2) *
      ⟪∇ (tw p.1) p.2, ∇ (tbwStar p.1) p.2⟫_ℝ * dφ (‖∇ (tw p.1) p.2‖ ^ 2 / smax))
      (Icc 0 T ×ˢ univ))
    (hdφ : ContinuousOn dφ (Icc 0 1))
    (hsmap : AEMeasurable (strainStateMap smax tw) (spaceTimeTorusMeasure T))
    (hpos : weightedPushforwardPos T smax tw (fun p ↦
      -(eddyViscosityBase η ν₀ (‖∇ (tw p.1) p.2‖ ^ 2) *
        ⟪∇ (tw p.1) p.2, ∇ (tbwStar p.1) p.2⟫_ℝ)) ≪ volume.restrict (Ioo 0 1))
    (hneg : weightedPushforwardNeg T smax tw (fun p ↦
      -(eddyViscosityBase η ν₀ (‖∇ (tw p.1) p.2‖ ^ 2) *
        ⟪∇ (tw p.1) p.2, ∇ (tbwStar p.1) p.2⟫_ℝ)) ≪ volume.restrict (Ioo 0 1)) :
    T⁻¹ * ∫ t in (0 : ℝ)..T, torusIntegral (fun x ↦ tw t x * tw' t x) =
      ∫ σ in (0 : ℝ)..1, closureNormalL2 T η ν₀ smax tw tbwStar σ * dφ σ := by
  have h1 := les_enstrophy_adjoint_gradient_pairing htw_reg hpert hadj hflux' hfluxStar hc_w'
    hc_wStar hc_dw' hc_dwStar hc_rhs
  have hadj' := (solvesLESEnstrophyAdjoint_def ..).1 hadj
  have h2 := integral_strain_pushforward htw_reg hpert hadj' hflux' hfluxStar hc_w' hc_wStar hc_dw'
    hc_dwStar hc_w0 hc_rhs hdφ hsmap hpos hneg
  have h3 := les_adjoint_gradient_pairing htw_reg hpert hadj' hflux' hfluxStar hc_w' hc_wStar
    hc_dw' hc_dwStar hc_rhs
  rw [h1, ← h3, h2]
  simp_rw [closureNormalL2_def]

end PushforwardMeasuresAndGradL2

/-! ### Section 2: $H^2(0, 1; \ell_1, \ell_2)$ Riesz Gradients, Classical Bridges, and Flows -/

section SobolevRieszAndFlow

/-- Canonical embedding of a smooth closure control $d\varphi \in \mathcal{S}$ into the Neumann
Sobolev space `WeightedH2Neumann ℓ₁ ℓ₂`. -/
def closureControlToH2Neumann (ℓ₁ ℓ₂ : ℝ) [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)]
    (dφ : ℝ → ℝ) (hdφ : dφ ∈ closureControlSubmodule) : WeightedH2Neumann ℓ₁ ℓ₂ :=
  let hd := (isClosureControl_def dφ).1 ((mem_closureControlSubmodule_iff dφ).1 hdφ)
  ⟨ofContDiffOnWeightedHp (a := 0) (b := 1) zero_lt_one ![1, ℓ₁, ℓ₂] dφ (hd.1.of_le (by norm_num)),
    ofContDiffOnWeightedHp_mem_weightedH2Neumann (hd.1.of_le (by norm_num)) hd.2.1 hd.2.2.1⟩

/-- Underlying `WeightedH2` value of `closureControlToH2Neumann`. -/
theorem closureControlToH2Neumann_coe (ℓ₁ ℓ₂ : ℝ) [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)]
    (dφ : ℝ → ℝ) (hdφ : dφ ∈ closureControlSubmodule) :
    (closureControlToH2Neumann ℓ₁ ℓ₂ dφ hdφ : WeightedH2 ℓ₁ ℓ₂) =
      ofContDiffOnWeightedHp (a := 0) (b := 1) zero_lt_one ![1, ℓ₁, ℓ₂] dφ
        (((isClosureControl_def dφ).1 ((mem_closureControlSubmodule_iff dφ).1 hdφ)).1.of_le
          (by norm_num)) := by rfl

/-- Riesz representation pairing in `WeightedH2Neumann ℓ₁ ℓ₂` between `fourthOrderL2Riesz` and
any closure control perturbation $d\varphi \in \mathcal{S}$. -/
theorem inner_fourthOrderL2Riesz_closureControl {ℓ₁ ℓ₂ : ℝ} [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)]
    {gL2 dφ : ℝ → ℝ} (hg : MemLp gL2 2 (volume.restrict (Ioo 0 1)))
    (hdφ : dφ ∈ closureControlSubmodule) :
    ⟪fourthOrderL2Riesz ℓ₁ ℓ₂ (hg.toLp gL2), closureControlToH2Neumann ℓ₁ ℓ₂ dφ hdφ⟫_ℝ =
      ∫ σ in (0 : ℝ)..1, gL2 σ * dφ σ := by
  have hdφ2 : ContDiffOn ℝ 2 dφ (Icc 0 1) :=
    ((isClosureControl_def dφ).1 ((mem_closureControlSubmodule_iff dφ).1 hdφ)).1.of_le
      (by norm_num)
  rw [fourthOrderL2Riesz_inner, L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp, value_ofContDiffOnWeightedHp_ae (a := 0) (b := 1) (p := 2)
    zero_lt_one ![1, ℓ₁, ℓ₂] dφ hdφ2] with σ hgσ hvσ
  rw [closureControlToH2Neumann_coe, wkpScalarDerivL_zero_apply, hgσ, hvσ, RCLike.inner_apply,
    conj_trivial, mul_comm]

/-- $H^2(0, 1; \ell_1, \ell_2)$ Riesz gradient `\label{eq:RieszJ2}` in `WeightedH2Neumann ℓ₁ ℓ₂`
associated with `closureGradL2`. -/
def closureSobolevGradH2 (T η ν₀ smax ℓ₁ ℓ₂ : ℝ) [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)]
    (tw twStar : ℝ → Vec2 → ℝ)
    (hmem : MemLp (closureGradL2 T η ν₀ smax tw twStar) 2 (volume.restrict (Ioo 0 1))) :
    WeightedH2Neumann ℓ₁ ℓ₂ :=
  fourthOrderL2Riesz ℓ₁ ℓ₂ (hmem.toLp (closureGradL2 T η ν₀ smax tw twStar))

theorem closureSobolevGradH2_def (T η ν₀ smax ℓ₁ ℓ₂ : ℝ) [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)]
    (tw twStar : ℝ → Vec2 → ℝ)
    (hmem : MemLp (closureGradL2 T η ν₀ smax tw twStar) 2 (volume.restrict (Ioo 0 1))) :
    closureSobolevGradH2 T η ν₀ smax ℓ₁ ℓ₂ tw twStar hmem =
      fourthOrderL2Riesz ℓ₁ ℓ₂ (hmem.toLp (closureGradL2 T η ν₀ smax tw twStar)) := by rfl

/-- $H^2(0, 1; \ell_1, \ell_2)$ normal element `\label{eq:RieszE0}` in `WeightedH2Neumann ℓ₁ ℓ₂`
associated with `closureNormalL2`. -/
def closureSobolevNormalH2 (T η ν₀ smax ℓ₁ ℓ₂ : ℝ) [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)]
    (tw tbwStar : ℝ → Vec2 → ℝ)
    (hmem : MemLp (closureNormalL2 T η ν₀ smax tw tbwStar) 2 (volume.restrict (Ioo 0 1))) :
    WeightedH2Neumann ℓ₁ ℓ₂ :=
  fourthOrderL2Riesz ℓ₁ ℓ₂ (hmem.toLp (closureNormalL2 T η ν₀ smax tw tbwStar))

theorem closureSobolevNormalH2_def (T η ν₀ smax ℓ₁ ℓ₂ : ℝ) [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)]
    (tw tbwStar : ℝ → Vec2 → ℝ)
    (hmem : MemLp (closureNormalL2 T η ν₀ smax tw tbwStar) 2 (volume.restrict (Ioo 0 1))) :
    closureSobolevNormalH2 T η ν₀ smax ℓ₁ ℓ₂ tw tbwStar hmem =
      fourthOrderL2Riesz ℓ₁ ℓ₂ (hmem.toLp (closureNormalL2 T η ν₀ smax tw tbwStar)) := by rfl

/-- Variational $H^2(0, 1; \ell_1, \ell_2)$ Riesz identity `\label{eq:RieszJ2}` for
`closureSobolevGradH2` against any closure perturbation $d\varphi \in \mathcal{S}$. -/
theorem closureSobolevGradH2_inner {T η ν₀ smax ℓ₁ ℓ₂ : ℝ} [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)]
    {tw twStar : ℝ → Vec2 → ℝ}
    (hmem : MemLp (closureGradL2 T η ν₀ smax tw twStar) 2 (volume.restrict (Ioo 0 1)))
    {dφ : ℝ → ℝ} (hdφ : dφ ∈ closureControlSubmodule) :
    ⟪closureSobolevGradH2 T η ν₀ smax ℓ₁ ℓ₂ tw twStar hmem,
        closureControlToH2Neumann ℓ₁ ℓ₂ dφ hdφ⟫_ℝ =
      ∫ σ in (0 : ℝ)..1, closureGradL2 T η ν₀ smax tw twStar σ * dφ σ := by
  rw [closureSobolevGradH2_def]
  exact inner_fourthOrderL2Riesz_closureControl hmem hdφ

/-- Variational $H^2(0, 1; \ell_1, \ell_2)$ Riesz identity `\label{eq:RieszE0}` for
`closureSobolevNormalH2` against any closure perturbation $d\varphi \in \mathcal{S}$. -/
theorem closureSobolevNormalH2_inner {T η ν₀ smax ℓ₁ ℓ₂ : ℝ} [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)]
    {tw tbwStar : ℝ → Vec2 → ℝ}
    (hmem : MemLp (closureNormalL2 T η ν₀ smax tw tbwStar) 2 (volume.restrict (Ioo 0 1)))
    {dφ : ℝ → ℝ} (hdφ : dφ ∈ closureControlSubmodule) :
    ⟪closureSobolevNormalH2 T η ν₀ smax ℓ₁ ℓ₂ tw tbwStar hmem,
        closureControlToH2Neumann ℓ₁ ℓ₂ dφ hdφ⟫_ℝ =
      ∫ σ in (0 : ℝ)..1, closureNormalL2 T η ν₀ smax tw tbwStar σ * dφ σ := by
  rw [closureSobolevNormalH2_def]
  exact inner_fourthOrderL2Riesz_closureControl hmem hdφ

/-- Classical-to-Sobolev bridge: any classical solution $g$ to
`SolvesFourthOrderRieszBVP` with continuous source `closureGradL2` lies in $\mathcal{S}$ and
embeds as `closureSobolevGradH2`. -/
theorem solvesFourthOrderRieszBVP_closureGradL2_eq_sobolevGrad {T η ν₀ smax ℓ₁ ℓ₂ : ℝ}
    [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)] {tw twStar : ℝ → Vec2 → ℝ} {gCl : ℝ → ℝ}
    (hcont : ContinuousOn (closureGradL2 T η ν₀ smax tw twStar) (Icc 0 1))
    (hg : SolvesFourthOrderRieszBVP ℓ₁ ℓ₂ (closureGradL2 T η ν₀ smax tw twStar) gCl) :
    gCl ∈ closureControlSubmodule ∧
      ∃ hgN : ofContDiffOnWeightedHp (a := (0 : ℝ)) (b := 1) zero_lt_one ![1, ℓ₁, ℓ₂] gCl
          (hg.contDiffOn.of_le (by norm_num)) ∈ WeightedH2Neumann ℓ₁ ℓ₂,
        (⟨ofContDiffOnWeightedHp (a := (0 : ℝ)) (b := 1) zero_lt_one ![1, ℓ₁, ℓ₂] gCl
            (hg.contDiffOn.of_le (by norm_num)), hgN⟩ : WeightedH2Neumann ℓ₁ ℓ₂) =
          closureSobolevGradH2 T η ν₀ smax ℓ₁ ℓ₂ tw twStar
            (memLp_two_of_continuousOn_Icc hcont) :=
  ⟨hg.mem_closureControlSubmodule, ofContDiffOnWeightedHp_eq_fourthOrderL2Riesz hcont hg⟩

/-- Classical-to-Sobolev bridge for the normal element
`closureSobolevNormalH2`. -/
theorem solvesFourthOrderRieszBVP_closureNormalL2_eq_sobolevNormal {T η ν₀ smax ℓ₁ ℓ₂ : ℝ}
    [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)] {tw tbwStar : ℝ → Vec2 → ℝ} {nCl : ℝ → ℝ}
    (hcont : ContinuousOn (closureNormalL2 T η ν₀ smax tw tbwStar) (Icc 0 1))
    (hn : SolvesFourthOrderRieszBVP ℓ₁ ℓ₂ (closureNormalL2 T η ν₀ smax tw tbwStar) nCl) :
    nCl ∈ closureControlSubmodule ∧
      ∃ hnN : ofContDiffOnWeightedHp (a := (0 : ℝ)) (b := 1) zero_lt_one ![1, ℓ₁, ℓ₂] nCl
          (hn.contDiffOn.of_le (by norm_num)) ∈ WeightedH2Neumann ℓ₁ ℓ₂,
        (⟨ofContDiffOnWeightedHp (a := (0 : ℝ)) (b := 1) zero_lt_one ![1, ℓ₁, ℓ₂] nCl
            (hn.contDiffOn.of_le (by norm_num)), hnN⟩ : WeightedH2Neumann ℓ₁ ℓ₂) =
          closureSobolevNormalH2 T η ν₀ smax ℓ₁ ℓ₂ tw tbwStar
            (memLp_two_of_continuousOn_Icc hcont) :=
  ⟨hn.mem_closureControlSubmodule, ofContDiffOnWeightedHp_eq_fourthOrderL2Riesz hcont hn⟩

/-- Classical integration-by-parts identity for a
classical fourth-order Riesz gradient $g$ against any $d\varphi \in \mathcal{S}$. -/
theorem solvesFourthOrderRieszBVP_closureGradL2_ibp {T η ν₀ smax ℓ₁ ℓ₂ : ℝ}
    {tw twStar : ℝ → Vec2 → ℝ} {gCl dφ : ℝ → ℝ}
    (hg : SolvesFourthOrderRieszBVP ℓ₁ ℓ₂ (closureGradL2 T η ν₀ smax tw twStar) gCl)
    (hdφ : dφ ∈ closureControlSubmodule) :
    ∫ σ in (0 : ℝ)..1, closureGradL2 T η ν₀ smax tw twStar σ * dφ σ =
      (∫ σ in (0 : ℝ)..1, gCl σ * dφ σ) +
        ℓ₁ ^ 2 * (∫ σ in (0 : ℝ)..1,
          iteratedDerivWithin 1 gCl (Icc 0 1) σ * iteratedDerivWithin 1 dφ (Icc 0 1) σ) +
        ℓ₂ ^ 4 * (∫ σ in (0 : ℝ)..1,
          iteratedDerivWithin 2 gCl (Icc 0 1) σ * iteratedDerivWithin 2 dφ (Icc 0 1) σ) := by
  have hd := (isClosureControl_def dφ).1 ((mem_closureControlSubmodule_iff dφ).1 hdφ)
  exact fourthOrderRiesz_ibp hg (hd.1.of_le (by norm_num)) hd.2.1 hd.2.2.1

/-- Classical integration-by-parts identity for a
classical fourth-order Riesz normal element $n$ against any $d\varphi \in \mathcal{S}$. -/
theorem solvesFourthOrderRieszBVP_closureNormalL2_ibp {T η ν₀ smax ℓ₁ ℓ₂ : ℝ}
    {tw tbwStar : ℝ → Vec2 → ℝ} {nCl dφ : ℝ → ℝ}
    (hn : SolvesFourthOrderRieszBVP ℓ₁ ℓ₂ (closureNormalL2 T η ν₀ smax tw tbwStar) nCl)
    (hdφ : dφ ∈ closureControlSubmodule) :
    ∫ σ in (0 : ℝ)..1, closureNormalL2 T η ν₀ smax tw tbwStar σ * dφ σ =
      (∫ σ in (0 : ℝ)..1, nCl σ * dφ σ) +
        ℓ₁ ^ 2 * (∫ σ in (0 : ℝ)..1,
          iteratedDerivWithin 1 nCl (Icc 0 1) σ * iteratedDerivWithin 1 dφ (Icc 0 1) σ) +
        ℓ₂ ^ 4 * (∫ σ in (0 : ℝ)..1,
          iteratedDerivWithin 2 nCl (Icc 0 1) σ * iteratedDerivWithin 2 dφ (Icc 0 1) σ) := by
  have hd := (isClosureControl_def dφ).1 ((mem_closureControlSubmodule_iff dφ).1 hdφ)
  exact fourthOrderRiesz_ibp hn (hd.1.of_le (by norm_num)) hd.2.1 hd.2.2.1

/-- Subspace invariance in `WeightedH2Neumann ℓ₁ ℓ₂` along `projGradFlow`: if the gradient and
normal maps preserve `WeightedH2Neumann ℓ₁ ℓ₂`, every iterate remains in `WeightedH2Neumann ℓ₁ ℓ₂`
and has vanishing weak first-derivative endpoint trace $u'(0) = u'(1) = 0$. -/
theorem projGradFlow_mem_weightedH2Neumann {ℓ₁ ℓ₂ : ℝ} [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)]
    (gradJ normalC : WeightedH2 ℓ₁ ℓ₂ → WeightedH2 ℓ₁ ℓ₂)
    (hgrad : ∀ φ ∈ WeightedH2Neumann ℓ₁ ℓ₂, gradJ φ ∈ WeightedH2Neumann ℓ₁ ℓ₂)
    (hnorm : ∀ φ ∈ WeightedH2Neumann ℓ₁ ℓ₂, normalC φ ∈ WeightedH2Neumann ℓ₁ ℓ₂)
    (τ : ℕ → ℝ) {φ₀ : WeightedH2 ℓ₁ ℓ₂} (hφ₀ : φ₀ ∈ WeightedH2Neumann ℓ₁ ℓ₂) (n : ℕ) :
    projGradFlow gradJ normalC τ φ₀ n ∈ WeightedH2Neumann ℓ₁ ℓ₂ ∧
      TauCeti.W1p.intervalTraceL (a := (0 : ℝ)) (b := 1) zero_lt_one
        (weightedH2FirstDerivW1pCLM ℓ₁ ℓ₂ (projGradFlow gradJ normalC τ φ₀ n)) = 0 :=
  have hmem := projGradFlow_mem_submodule (WeightedH2Neumann ℓ₁ ℓ₂) hgrad hnorm hφ₀ n
  ⟨hmem, (mem_weightedH2Neumann_iff_intervalTraceL_eq_zero _).1 hmem⟩

/-- Smooth $C^3([0, 1])$ invariance in `closureControlSubmodule` along any classical projected
gradient flow $\varphi^{(n+1)} = \varphi^{(n)} - \tau_n (g_n - \zeta_n n_n)$ driven by
`closureControlSubmodule` gradients and normal directions. -/
theorem classicalClosureFlow_mem_closureControlSubmodule
    (gradJ normalC : (ℝ → ℝ) → (ℝ → ℝ)) (ζ : (ℝ → ℝ) → ℝ) (τ : ℕ → ℝ)
    (hgrad : ∀ φ ∈ closureControlSubmodule, gradJ φ ∈ closureControlSubmodule)
    (hnorm : ∀ φ ∈ closureControlSubmodule, normalC φ ∈ closureControlSubmodule)
    {φ₀ : ℝ → ℝ} (hφ₀ : φ₀ ∈ closureControlSubmodule) :
    let step : (ℝ → ℝ) → ℕ → (ℝ → ℝ) := fun φ₀ k ↦ Nat.rec φ₀
      (fun m ψ ↦ ψ - τ m • (gradJ ψ - ζ ψ • normalC ψ)) k
    ∀ n : ℕ, step φ₀ n ∈ closureControlSubmodule := by
  intro step n
  induction n with
  | zero => exact hφ₀
  | succ m ih =>
      change step φ₀ m - τ m • (gradJ (step φ₀ m) - ζ (step φ₀ m) • normalC (step φ₀ m)) ∈
        closureControlSubmodule
      exact closureControlSubmodule.sub_mem ih (closureControlSubmodule.smul_mem _
        (closureControlSubmodule.sub_mem (hgrad _ ih)
          (closureControlSubmodule.smul_mem _ (hnorm _ ih))))

end SobolevRieszAndFlow

/-! ### Section 3: Section 4.2 Benchmarks, State-Sensitivity Derivatives, and
$\kappa_3 / \kappa_4$ -/

section BenchmarksAndKappa

/-- Section 4.2 Navier–Stokes molecular kinematic viscosity $\nu_N = 4 \times 10^{-4}$. -/
def closureBenchmarkNuN : ℝ := 4e-4
/-- Section 4.2 linear Ekman damping $\alpha = 5 \times 10^{-3}$. -/
def closureBenchmarkAlpha : ℝ := 5e-3
/-- Section 4.2 optimization time window $T = 50$. -/
def closureBenchmarkT : ℝ := 50
/-- Section 4.2 LES box-filter cutoff wavenumber $k_c = 8$. -/
def closureBenchmarkKc : ℝ := 8
/-- Section 4.2 Leith constant $C_L = 4.702 \times 10^{-3}$. -/
def closureBenchmarkCL : ℝ := 4.702e-3
/-- Section 4.2 first Sobolev length scale $\ell_1 = 1000$. -/
def closureBenchmarkEll1 : ℝ := 1000
/-- Section 4.2 second Sobolev length scale $\ell_2 = 100$. -/
def closureBenchmarkEll2 : ℝ := 100

theorem closureBenchmarkNuN_def : closureBenchmarkNuN = 4e-4 := by rfl
theorem closureBenchmarkAlpha_def : closureBenchmarkAlpha = 5e-3 := by rfl
theorem closureBenchmarkT_def : closureBenchmarkT = 50 := by rfl
theorem closureBenchmarkKc_def : closureBenchmarkKc = 8 := by rfl
theorem closureBenchmarkCL_def : closureBenchmarkCL = 4.702e-3 := by rfl
theorem closureBenchmarkEll1_def : closureBenchmarkEll1 = 1000 := by rfl
theorem closureBenchmarkEll2_def : closureBenchmarkEll2 = 100 := by rfl

/-- Positivity of the characteristic eddy turnover time `eddyTurnoverTime T w` whenever $T > 0$
and the time-integrated enstrophy is strictly
positive. -/
theorem eddyTurnoverTime_pos {T : ℝ} (hT : 0 < T) {w : ℝ → Vec2 → ℝ}
    (hE : 0 < ∫ t in (0 : ℝ)..T, enstrophy2D w t) : 0 < eddyTurnoverTime T w := by
  rw [eddyTurnoverTime_def]
  exact Real.rpow_pos_of_pos (div_pos hE (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos
    Real.pi_pos)) hT)) _

/-- Nondimensional closure control function $\varphi(\xi) := \nu(s_{\max}\xi) /
(\eta^3 \sqrt{s_{\max}\xi} + \nu_0)$ inverting ansatz `\label{eq:nu}` from a prescribed
dimensional eddy viscosity $\nu(s)$. -/
def closureControlOfViscosity (η ν₀ smax : ℝ) (ν : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ν (smax * ξ) / eddyViscosityBase η ν₀ (smax * ξ)

theorem closureControlOfViscosity_def (η ν₀ smax : ℝ) (ν : ℝ → ℝ) (ξ : ℝ) :
    closureControlOfViscosity η ν₀ smax ν ξ = ν (smax * ξ) / eddyViscosityBase η ν₀ (smax * ξ) :=
  by rfl

/-- Inversion identity: `eddyViscosity` with `closureControlOfViscosity` recovers $\nu(s)$ whenever
$s_{\max} > 0$, $\eta \ge 0$, and $\nu_0 > 0$. -/
theorem eddyViscosity_closureControlOfViscosity {η ν₀ smax s : ℝ} (hsmax : 0 < smax)
    (hη : 0 ≤ η) (hν₀ : 0 < ν₀) (ν : ℝ → ℝ) :
    eddyViscosity η ν₀ smax (closureControlOfViscosity η ν₀ smax ν) s = ν s := by
  rw [eddyViscosity_def, closureControlOfViscosity_def,
    show smax * (s / smax) = s from mul_div_cancel₀ s hsmax.ne']
  have hbase : 0 < eddyViscosityBase η ν₀ s := by
    rw [eddyViscosityBase_def]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (pow_nonneg hη 3) (Real.sqrt_nonneg s)) hν₀
  exact mul_div_cancel₀ (ν s) hbase.ne'

private theorem hasDerivAt_of_sub_littleO {f g : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d 0)
    (h0 : f 0 = g 0) (hlo : Tendsto (fun ε ↦ |ε|⁻¹ * |f ε - g ε|) (𝓝[≠] 0) (𝓝 0)) :
    HasDerivAt f d 0 := by
  have hd0 : HasDerivAt (fun ε ↦ f ε - g ε) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine squeeze_zero_norm (fun ε ↦ ?_) hlo
    rw [slope_def_module, sub_zero, smul_eq_mul, h0, sub_self, sub_zero, Real.norm_eq_abs,
      abs_mul, abs_inv]
  rw [show f = (fun ε ↦ f ε - g ε) + g from funext fun ε ↦ by simp [Pi.add_apply]]
  exact (hd0.add hg).congr_deriv (zero_add d)

private theorem continuousOn_torusIntegral' {T : ℝ} (hT : 0 ≤ T) {g : ℝ → Vec2 → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (fun t ↦ torusIntegral (g t)) (Icc 0 T) := by
  let p2 : ℝ → ℝ := fun s ↦ (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le s : ℝ)
  have hp2 : Continuous p2 := continuous_subtype_val.comp continuous_projIcc
  let G : (Icc 0 T × ℝ) × ℝ → ℝ := fun q ↦ g q.1.1.1 (vec2Mk (p2 q.1.2) (p2 q.2))
  have hG : Continuous G :=
    hg.comp_continuous ((continuous_subtype_val.comp continuous_fst.fst).prodMk
      (continuous_vec2Mk.comp ((hp2.comp continuous_fst.snd).prodMk (hp2.comp continuous_snd))))
      fun q ↦ ⟨q.1.1.2, trivial⟩
  have h1 : Continuous fun p : Icc 0 T × ℝ ↦ ∫ x₁ in (0 : ℝ)..(2 * Real.pi), G (p, x₁) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : Icc 0 T × ℝ) x₁ ↦ G (p, x₁)) hG 0 (2 * Real.pi)
  have h2 : Continuous fun t : Icc 0 T ↦
      ∫ x₀ in (0 : ℝ)..(2 * Real.pi), ∫ x₁ in (0 : ℝ)..(2 * Real.pi), G ((t, x₀), x₁) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (t : Icc 0 T) x₀ ↦ ∫ x₁ in (0 : ℝ)..(2 * Real.pi), G ((t, x₀), x₁)) h1 0
      (2 * Real.pi)
  refine (h2.comp (continuous_projIcc (h := hT))).continuousOn.congr fun t ht ↦ ?_
  simp only [Function.comp_apply, torusIntegral_def, projIcc_of_mem hT ht]
  refine intervalIntegral.integral_congr fun x₀ hx₀ ↦ intervalIntegral.integral_congr
    fun x₁ hx₁ ↦ ?_
  rw [uIcc_of_le Real.two_pi_pos.le] at hx₀ hx₁
  simp [G, p2, projIcc_of_mem Real.two_pi_pos.le hx₀, projIcc_of_mem Real.two_pi_pos.le hx₁]

private theorem abs_torusIntegral_le_mul {f : Vec2 → ℝ} (hf : Continuous f) {C : ℝ}
    (hfb : ∀ x ∈ torusBox, |f x| ≤ C) : |torusIntegral f| ≤ (volume torusBox).toReal * C := by
  have hint : IntegrableOn f torusBox volume :=
    hf.continuousOn.integrableOn_of_subset_isCompact isCompact_torusBoxClosure'
      measurableSet_torusBox' torusBox_subset_torusBoxClosure' volume_torusBox_ne_top'
  rw [torusIntegral_eq_setIntegral hint, ← Real.norm_eq_abs]
  have hbound : ‖∫ x in torusBox, f x ∂volume‖ ≤ C * (volume torusBox).toReal :=
    norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.2 volume_torusBox_ne_top')
      fun x hx ↦ by simpa only [Real.norm_eq_abs] using hfb x hx
  linarith

private theorem abs_integral_Icc_le_mul {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    {C : ℝ} (hfb : ∀ t ∈ Icc 0 T, |f t| ≤ C) :
    |∫ t in (0 : ℝ)..T, f t| ≤ T * C := by
  rw [intervalIntegral.integral_of_le hT, ← Real.norm_eq_abs]
  have hbound : norm (∫ t in Ioc 0 T, f t) ≤ C * (volume (Ioc 0 T)).toReal :=
    norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
      fun t ht ↦ by simpa only [Real.norm_eq_abs] using hfb t (Ioc_subset_Icc_self ht)
  rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT] at hbound
  linarith

/-- Gâteaux derivative of `closureAvgEnstrophy T (twSol (φ + ε • dφ))` at `ε = 0` derived from
uniform $o(\varepsilon)$ first-order state sensitivity on $[0, T] \times (0, 2\pi)^2$. -/
theorem hasDerivAt_closureAvgEnstrophy_of_stateDeriv {T : ℝ} (hT : 0 < T)
    {φ dφ : ℝ → ℝ} {twSol : (ℝ → ℝ) → ℝ → Vec2 → ℝ} {tw' : ℝ → Vec2 → ℝ}
    (htw_cont : ContinuousOn (Function.uncurry (twSol φ)) (Icc 0 T ×ˢ univ))
    (htw'_cont : ContinuousOn (Function.uncurry tw') (Icc 0 T ×ˢ univ))
    (hwε_cont : ∀ ε : ℝ, ContinuousOn (Function.uncurry (twSol (φ + ε • dφ))) (Icc 0 T ×ˢ univ))
    {M : ℝ → ℝ} (hM_tend : Tendsto (fun ε ↦ |ε|⁻¹ * M ε) (𝓝[≠] 0) (𝓝 0))
    (hM_bound : ∀ ε t x, t ∈ Icc 0 T → x ∈ torusBox →
      |twSol (φ + ε • dφ) t x - (twSol φ t x + ε * tw' t x)| ≤ M ε) :
    HasDerivAt (fun ε : ℝ ↦ closureAvgEnstrophy T (twSol (φ + ε • dφ)))
      (T⁻¹ * ∫ t in (0 : ℝ)..T, torusIntegral (fun x ↦ twSol φ t x * tw' t x)) 0 := by
  have hg := hasDerivAt_closureAvgEnstrophy_perturbation hT.le htw_cont htw'_cont
  refine hasDerivAt_of_sub_littleO hg (by simp [closureAvgEnstrophy_def]) ?_
  have hK : IsCompact (Icc 0 T ×ˢ ((fun p : ℝ × ℝ ↦ vec2Mk p.1 p.2) ''
      (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)))) :=
    isCompact_Icc.prod isCompact_torusBoxClosure'
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn
    (htw_cont.mono (Set.prod_mono Subset.rfl (subset_univ _)))
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn
    (htw'_cont.mono (Set.prod_mono Subset.rfl (subset_univ _)))
  have hB₁0 : 0 ≤ B₁ := (norm_nonneg _).trans
    (hB₁ (0, vec2Mk 0 0) ⟨left_mem_Icc.2 hT.le, ⟨(0, 0), by simp [Real.two_pi_pos.le], rfl⟩⟩)
  have hB₂0 : 0 ≤ B₂ := (norm_nonneg _).trans
    (hB₂ (0, vec2Mk 0 0) ⟨left_mem_Icc.2 hT.le, ⟨(0, 0), by simp [Real.two_pi_pos.le], rfl⟩⟩)
  have hM0 : ∀ ε, 0 ≤ M ε := fun ε ↦ (abs_nonneg _).trans
    (hM_bound ε 0 (vec2Mk Real.pi Real.pi) (left_mem_Icc.2 hT.le)
      ((mem_torusBox_iff _).2 <| by
        rw [vec2Mk_apply_zero, vec2Mk_apply_one]
        exact ⟨⟨Real.pi_pos, by linarith [Real.pi_pos]⟩,
          ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩⟩))
  let V : ℝ := (volume torusBox).toReal
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  let C₁ : ℝ := V * (B₁ + B₂)
  let C₂ : ℝ := (1 / 2 : ℝ) * V
  have hbound : ∀ᶠ ε in 𝓝[≠] 0,
      |closureAvgEnstrophy T (twSol (φ + ε • dφ)) -
        closureAvgEnstrophy T (fun s x ↦ twSol φ s x + ε * tw' s x)| ≤
        C₁ * M ε + C₂ * M ε ^ 2 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with ε hε
    have hε1 : |ε| ≤ 1 := by simpa [Real.dist_eq] using (Metric.mem_ball.1 hε).le
    let E₁ : ℝ → ℝ := enstrophy2D (twSol (φ + ε • dφ))
    let E₀ : ℝ → ℝ := enstrophy2D (fun s x ↦ twSol φ s x + ε * tw' s x)
    have hE₁c : ContinuousOn E₁ (Icc 0 T) := by
      rw [show E₁ = fun t ↦ (1 / 2 : ℝ) * torusIntegral (fun x ↦ twSol (φ + ε • dφ) t x ^ 2)
        from funext (enstrophy2D_def _)]
      exact continuousOn_const.mul (continuousOn_torusIntegral' hT.le ((hwε_cont ε).pow 2))
    have hE₀c : ContinuousOn E₀ (Icc 0 T) := by
      rw [show E₀ = fun t ↦ (1 / 2 : ℝ) * torusIntegral (fun x ↦ (twSol φ t x + ε * tw' t x) ^ 2)
        from funext (enstrophy2D_def _)]
      exact continuousOn_const.mul (continuousOn_torusIntegral' hT.le
        ((htw_cont.add ((continuousOn_const (c := ε)).mul htw'_cont)).pow 2))
    have hi1 : IntervalIntegrable E₁ volume 0 T := hE₁c.intervalIntegrable_of_Icc hT.le
    have hi0 : IntervalIntegrable E₀ volume 0 T := hE₀c.intervalIntegrable_of_Icc hT.le
    have hpt : ∀ t ∈ Icc 0 T, |E₁ t - E₀ t| ≤ C₁ * M ε + C₂ * M ε ^ 2 := fun t ht ↦ by
      have hwε_t : Continuous (fun x ↦ twSol (φ + ε • dφ) t x) :=
        (hwε_cont ε).comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial⟩
      have htw_t : Continuous (fun x ↦ twSol φ t x) :=
        htw_cont.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial⟩
      have htw'_t : Continuous (fun x ↦ tw' t x) :=
        htw'_cont.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial⟩
      rw [show E₁ t - E₀ t = (1 / 2 : ℝ) * torusIntegral (fun x ↦
          twSol (φ + ε • dφ) t x ^ 2 - (twSol φ t x + ε * tw' t x) ^ 2) by
        dsimp only [E₁, E₀]
        rw [enstrophy2D_def, enstrophy2D_def, ← mul_sub, show torusIntegral (fun x ↦
          twSol (φ + ε • dφ) t x ^ 2) - torusIntegral (fun x ↦ (twSol φ t x + ε * tw' t x) ^ 2) =
          torusIntegral (fun x ↦ twSol (φ + ε • dφ) t x ^ 2 - (twSol φ t x + ε * tw' t x) ^ 2)
          from by
            rw [sub_eq_add_neg, ← torusIntegral_neg,
              ← torusIntegral_add (f := fun x ↦ twSol (φ + ε • dφ) t x ^ 2)
                (g := fun x ↦ -(twSol φ t x + ε * tw' t x) ^ 2) (hwε_t.pow 2)
                ((htw_t.add ((continuous_const (y := ε)).mul htw'_t)).pow 2).neg]
            rfl]]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have htor := abs_torusIntegral_le_mul
        ((hwε_t.pow 2).sub ((htw_t.add ((continuous_const (y := ε)).mul htw'_t)).pow 2))
        (C := (2 * (B₁ + B₂) + M ε) * M ε) fun x hx ↦ by
        have hxK : (t, x) ∈ Icc 0 T ×ˢ ((fun p : ℝ × ℝ ↦ vec2Mk p.1 p.2) ''
            (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi))) :=
          ⟨ht, torusBox_subset_torusBoxClosure' hx⟩
        have hb1 : |twSol φ t x| ≤ B₁ := by
          simpa only [Real.norm_eq_abs, Function.uncurry_apply_pair] using hB₁ (t, x) hxK
        have hb2 : |tw' t x| ≤ B₂ := by
          simpa only [Real.norm_eq_abs, Function.uncurry_apply_pair] using hB₂ (t, x) hxK
        have hlin : |twSol φ t x + ε * tw' t x| ≤ B₁ + B₂ := by
          calc |twSol φ t x + ε * tw' t x|
              ≤ |twSol φ t x| + |ε * tw' t x| := abs_add_le _ _
            _ = |twSol φ t x| + |ε| * |tw' t x| := by rw [abs_mul]
            _ ≤ B₁ + 1 * B₂ := add_le_add hb1 (mul_le_mul hε1 hb2 (abs_nonneg _) zero_le_one)
            _ = B₁ + B₂ := by ring
        set r := twSol (φ + ε • dφ) t x - (twSol φ t x + ε * tw' t x)
        have hr : |r| ≤ M ε := hM_bound ε t x ht hx
        have hsq : twSol (φ + ε • dφ) t x ^ 2 - (twSol φ t x + ε * tw' t x) ^ 2 =
            (2 * (twSol φ t x + ε * tw' t x) + r) * r := by dsimp [r]; ring
        change |twSol (φ + ε • dφ) t x ^ 2 - (twSol φ t x + ε * tw' t x) ^ 2| ≤ _
        rw [hsq, abs_mul]
        refine mul_le_mul ?_ hr (abs_nonneg _) (by have := hM0 ε; positivity)
        calc |2 * (twSol φ t x + ε * tw' t x) + r|
            ≤ |2 * (twSol φ t x + ε * tw' t x)| + |r| := abs_add_le _ _
          _ = 2 * |twSol φ t x + ε * tw' t x| + |r| := by
              rw [abs_mul, abs_of_nonneg (by norm_num)]
          _ ≤ 2 * (B₁ + B₂) + M ε := add_le_add (mul_le_mul_of_nonneg_left hlin (by norm_num)) hr
      calc (1 / 2 : ℝ) * |torusIntegral _|
          ≤ (1 / 2 : ℝ) * (V * ((2 * (B₁ + B₂) + M ε) * M ε)) :=
            mul_le_mul_of_nonneg_left htor (by norm_num)
        _ = C₁ * M ε + C₂ * M ε ^ 2 := by dsimp [C₁, C₂]; ring
    rw [closureAvgEnstrophy_def, closureAvgEnstrophy_def, timeAvg_def, timeAvg_def, ← mul_sub,
      ← intervalIntegral.integral_sub hi1 hi0, abs_mul, abs_inv, abs_of_pos hT]
    calc T⁻¹ * |∫ t in (0 : ℝ)..T, E₁ t - E₀ t|
        ≤ T⁻¹ * (T * (C₁ * M ε + C₂ * M ε ^ 2)) :=
          mul_le_mul_of_nonneg_left (abs_integral_Icc_le_mul hT.le hpt) (inv_pos.2 hT).le
      _ = C₁ * M ε + C₂ * M ε ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul]
  have hM_to0 : Tendsto M (𝓝[≠] 0) (𝓝 0) := by
    have h := (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds |>.mul hM_tend
    refine (by simpa using h : Tendsto (fun ε ↦ |ε| * (|ε|⁻¹ * M ε)) (𝓝[≠] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
    rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.2 hε), one_mul]
  have hlo_rhs : Tendsto (fun ε ↦ |ε|⁻¹ * (C₁ * M ε + C₂ * M ε ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
    have h_eq : (fun ε ↦ |ε|⁻¹ * (C₁ * M ε + C₂ * M ε ^ 2)) =
        fun ε ↦ C₁ * (|ε|⁻¹ * M ε) + C₂ * (|ε|⁻¹ * M ε) * M ε := funext fun ε ↦ by ring
    rw [h_eq]
    simpa using ((tendsto_const_nhds.mul hM_tend).add
      ((tendsto_const_nhds.mul hM_tend).mul hM_to0))
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
    (hbound.mono fun ε hε ↦ mul_le_mul_of_nonneg_left hε (inv_nonneg.2 (abs_nonneg _))) hlo_rhs

/-- Gâteaux derivative of `closureObjective T D Ptarget (twSol (φ + ε • dφ))` at `ε = 0` derived
from uniform $o(\varepsilon)$ first-order spatial-gradient sensitivity on $[0, T] \times
(0, 2\pi)^2$. -/
theorem hasDerivAt_closureObjective_of_stateDeriv {T D : ℝ} (hT : 0 < T) {Ptarget : ℝ → ℝ}
    (hP : ContinuousOn Ptarget (Icc 0 T)) {φ dφ : ℝ → ℝ} {twSol : (ℝ → ℝ) → ℝ → Vec2 → ℝ}
    {tw' : ℝ → Vec2 → ℝ}
    (htw : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (twSol φ t) ∧ IsDoublyTwoPiPeriodic (twSol φ t))
    (htw' : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (tw' t) ∧ IsDoublyTwoPiPeriodic (tw' t))
    (hgrad : ContinuousOn (fun p : ℝ × Vec2 ↦ ∇ (twSol φ p.1) p.2) (Icc 0 T ×ˢ univ))
    (hgrad' : ContinuousOn (fun p : ℝ × Vec2 ↦ ∇ (tw' p.1) p.2) (Icc 0 T ×ˢ univ))
    (hgradε : ∀ ε : ℝ, ContinuousOn (fun p : ℝ × Vec2 ↦ ∇ (twSol (φ + ε • dφ) p.1) p.2)
      (Icc 0 T ×ˢ univ))
    {M : ℝ → ℝ} (hM_tend : Tendsto (fun ε ↦ |ε|⁻¹ * M ε) (𝓝[≠] 0) (𝓝 0))
    (hM_bound : ∀ ε t x, t ∈ Icc 0 T → x ∈ torusBox →
      ‖∇ (twSol (φ + ε • dφ) t) x - (∇ (twSol φ t) x + ε • ∇ (tw' t) x)‖ ≤ M ε) :
    HasDerivAt (fun ε : ℝ ↦ closureObjective T D Ptarget (twSol (φ + ε • dφ)))
      ((1 / D) * ∫ t in (0 : ℝ)..T, (Ptarget t - palinstrophy2D (twSol φ) t) *
        torusIntegral (fun x ↦ Δ (twSol φ t) x * tw' t x)) 0 := by
  have hg := hasDerivAt_closureObjective_perturbation (T := T) (D := D) hT.le hP htw htw'
    hgrad hgrad'
  refine hasDerivAt_of_sub_littleO hg (by simp [closureObjective_def]) ?_
  have hK : IsCompact (Icc 0 T ×ˢ ((fun p : ℝ × ℝ ↦ vec2Mk p.1 p.2) ''
      (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)))) :=
    isCompact_Icc.prod isCompact_torusBoxClosure'
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn
    (hgrad.mono (Set.prod_mono Subset.rfl (subset_univ _)))
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn
    (hgrad'.mono (Set.prod_mono Subset.rfl (subset_univ _)))
  obtain ⟨BP, hBP⟩ := isCompact_Icc.exists_bound_of_continuousOn hP
  have hB₁0 : 0 ≤ B₁ := (norm_nonneg _).trans
    (hB₁ (0, vec2Mk 0 0) ⟨left_mem_Icc.2 hT.le, ⟨(0, 0), by simp [Real.two_pi_pos.le], rfl⟩⟩)
  have hB₂0 : 0 ≤ B₂ := (norm_nonneg _).trans
    (hB₂ (0, vec2Mk 0 0) ⟨left_mem_Icc.2 hT.le, ⟨(0, 0), by simp [Real.two_pi_pos.le], rfl⟩⟩)
  have hBP0 : 0 ≤ BP := (norm_nonneg _).trans (hBP 0 (left_mem_Icc.2 hT.le))
  have hM0 : ∀ ε, 0 ≤ M ε := fun ε ↦ (norm_nonneg _).trans
    (hM_bound ε 0 (vec2Mk Real.pi Real.pi) (left_mem_Icc.2 hT.le)
      ((mem_torusBox_iff _).2 <| by
        rw [vec2Mk_apply_zero, vec2Mk_apply_one]
        exact ⟨⟨Real.pi_pos, by linarith [Real.pi_pos]⟩,
          ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩⟩))
  let V : ℝ := (volume torusBox).toReal
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  let E : ℝ → ℝ := fun ε ↦ V * (B₁ + B₂) * M ε + (1 / 2 : ℝ) * V * M ε ^ 2
  have hE0 : ∀ ε, 0 ≤ E ε := fun ε ↦ by dsimp [E]; have := hM0 ε; positivity
  let C₀ : ℝ := 2 * BP + V * (B₁ + B₂) ^ 2
  have hC₀0 : 0 ≤ C₀ := by dsimp [C₀]; positivity
  let Kobj : ℝ := |1 / (2 * D)| * T
  have hKobj0 : 0 ≤ Kobj := by positivity
  have hbound : ∀ᶠ ε in 𝓝[≠] 0,
      |closureObjective T D Ptarget (twSol (φ + ε • dφ)) -
        closureObjective T D Ptarget (fun s x ↦ twSol φ s x + ε * tw' s x)| ≤
        Kobj * (C₀ * E ε + E ε ^ 2) := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with ε hε
    have hε1 : |ε| ≤ 1 := by simpa [Real.dist_eq] using (Metric.mem_ball.1 hε).le
    let P₁ : ℝ → ℝ := palinstrophy2D (twSol (φ + ε • dφ))
    let P₀ : ℝ → ℝ := palinstrophy2D (fun s x ↦ twSol φ s x + ε * tw' s x)
    have hgrad_lin : ContinuousOn (fun p : ℝ × Vec2 ↦ ∇ (fun x ↦ twSol φ p.1 x + ε * tw' p.1 x)
        p.2) (Icc 0 T ×ˢ univ) :=
      (hgrad.add ((continuousOn_const (c := ε)).smul hgrad')).congr fun p hp ↦ by
        simp only [Pi.add_apply]
        exact gradient_add_smul ((htw p.1 hp.1).1.of_le (by norm_num)) (htw' p.1 hp.1).1 ε p.2
    have hcP₁ : ContinuousOn P₁ (Icc 0 T) := by
      rw [show P₁ = fun t ↦ (1 / 2 : ℝ) * torusIntegral (fun x ↦
          ‖∇ (twSol (φ + ε • dφ) t) x‖ ^ 2) from funext (palinstrophy2D_def _)]
      exact continuousOn_const.mul (continuousOn_torusIntegral' hT.le ((hgradε ε).norm.pow 2))
    have hcP₀ : ContinuousOn P₀ (Icc 0 T) := by
      rw [show P₀ = fun t ↦ (1 / 2 : ℝ) * torusIntegral (fun x ↦
          ‖∇ (fun y ↦ twSol φ t y + ε * tw' t y) x‖ ^ 2) from funext (palinstrophy2D_def _)]
      exact continuousOn_const.mul (continuousOn_torusIntegral' hT.le (hgrad_lin.norm.pow 2))
    have hP_diff : ∀ t ∈ Icc 0 T, |P₁ t - P₀ t| ≤ E ε := fun t ht ↦ by
      have hg₁_c : Continuous (fun x ↦ ∇ (twSol (φ + ε • dφ) t) x) :=
        (hgradε ε).comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial⟩
      have hg₀_c : Continuous (fun x ↦ ∇ (twSol φ t) x + ε • ∇ (tw' t) x) :=
        (hgrad.add ((continuousOn_const (c := ε)).smul hgrad')).comp_continuous
          (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial⟩
      have heq_P0 : P₀ t = (1 / 2 : ℝ) * torusIntegral (fun x ↦
          ‖∇ (twSol φ t) x + ε • ∇ (tw' t) x‖ ^ 2) := by
        dsimp only [P₀]
        rw [palinstrophy2D_def]; congr 2; ext x
        rw [gradient_add_smul ((htw t ht).1.of_le (by norm_num)) (htw' t ht).1 ε x]
      rw [show P₁ t - P₀ t = (1 / 2 : ℝ) * torusIntegral (fun x ↦
          ‖∇ (twSol (φ + ε • dφ) t) x‖ ^ 2 - ‖∇ (twSol φ t) x + ε • ∇ (tw' t) x‖ ^ 2) by
        dsimp only [P₁]
        rw [palinstrophy2D_def, heq_P0, ← mul_sub, sub_eq_add_neg, ← torusIntegral_neg,
          ← torusIntegral_add (f := fun x ↦ ‖∇ (twSol (φ + ε • dφ) t) x‖ ^ 2)
            (g := fun x ↦ -‖∇ (twSol φ t) x + ε • ∇ (tw' t) x‖ ^ 2)
            (hg₁_c.norm.pow 2) (hg₀_c.norm.pow 2).neg]
        rfl]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have htor := abs_torusIntegral_le_mul ((hg₁_c.norm.pow 2).sub (hg₀_c.norm.pow 2))
        (C := M ε * (2 * (B₁ + B₂) + M ε)) fun x hx ↦ by
        have hxK : (t, x) ∈ Icc 0 T ×ˢ ((fun p : ℝ × ℝ ↦ vec2Mk p.1 p.2) ''
            (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi))) :=
          ⟨ht, torusBox_subset_torusBoxClosure' hx⟩
        let a := ∇ (twSol (φ + ε • dφ) t) x
        let b := ∇ (twSol φ t) x + ε • ∇ (tw' t) x
        have hb : ‖b‖ ≤ B₁ + B₂ := by
          calc ‖b‖ ≤ ‖∇ (twSol φ t) x‖ + ‖ε • ∇ (tw' t) x‖ := norm_add_le _ _
            _ = ‖∇ (twSol φ t) x‖ + |ε| * ‖∇ (tw' t) x‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ B₁ + 1 * B₂ := add_le_add (hB₁ (t, x) hxK)
                (mul_le_mul hε1 (hB₂ (t, x) hxK) (norm_nonneg _) zero_le_one)
            _ = B₁ + B₂ := by ring
        have hd : ‖a - b‖ ≤ M ε := hM_bound ε t x ht hx
        have hsq : ‖a‖ ^ 2 - ‖b‖ ^ 2 = ⟪a - b, (a - b) + (2 : ℝ) • b⟫_ℝ := by
          rw [show (a - b) + (2 : ℝ) • b = a + b by module]
          have hs1 : ⟪a - b, a + b⟫_ℝ = ⟪a, a + b⟫_ℝ - ⟪b, a + b⟫_ℝ := inner_sub_left _ _ _
          have hs2 : ⟪a, a + b⟫_ℝ = ⟪a, a⟫_ℝ + ⟪a, b⟫_ℝ := inner_add_right _ _ _
          have hs3 : ⟪b, a + b⟫_ℝ = ⟪b, a⟫_ℝ + ⟪b, b⟫_ℝ := inner_add_right _ _ _
          have h1 : ⟪a - b, a + b⟫_ℝ = ⟪a, a⟫_ℝ - ⟪b, b⟫_ℝ := by
            rw [hs1, hs2, hs3, real_inner_comm b a]; ring
          rw [h1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        have hnorm_ab : ‖(a - b) + (2 : ℝ) • b‖ ≤ 2 * (B₁ + B₂) + M ε := by
          calc ‖(a - b) + (2 : ℝ) • b‖
              ≤ ‖a - b‖ + ‖(2 : ℝ) • b‖ := norm_add_le _ _
            _ = ‖a - b‖ + 2 * ‖b‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
            _ ≤ M ε + 2 * (B₁ + B₂) := add_le_add hd (mul_le_mul_of_nonneg_left hb (by norm_num))
            _ = 2 * (B₁ + B₂) + M ε := by ring
        change |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ _
        rw [hsq]
        calc |⟪a - b, (a - b) + (2 : ℝ) • b⟫_ℝ|
            ≤ ‖a - b‖ * ‖(a - b) + (2 : ℝ) • b‖ := abs_real_inner_le_norm _ _
          _ ≤ M ε * (2 * (B₁ + B₂) + M ε) := mul_le_mul hd hnorm_ab (norm_nonneg _) (hM0 ε)
      calc (1 / 2 : ℝ) * |torusIntegral _|
          ≤ (1 / 2 : ℝ) * (V * (M ε * (2 * (B₁ + B₂) + M ε))) :=
            mul_le_mul_of_nonneg_left htor (by norm_num)
        _ = E ε := by dsimp [E]; ring
    have hP₀_le : ∀ t ∈ Icc 0 T, |P₀ t| ≤ (1 / 2 : ℝ) * V * (B₁ + B₂) ^ 2 := fun t ht ↦ by
      have hg₀_c : Continuous (fun x ↦ ∇ (twSol φ t) x + ε • ∇ (tw' t) x) :=
        (hgrad.add ((continuousOn_const (c := ε)).smul hgrad')).comp_continuous
          (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial⟩
      dsimp only [P₀]
      rw [palinstrophy2D_def, show (fun x ↦ ‖∇ (fun y ↦ twSol φ t y + ε * tw' t y) x‖ ^ 2) =
          fun x ↦ ‖∇ (twSol φ t) x + ε • ∇ (tw' t) x‖ ^ 2 from funext fun x ↦ by
        rw [gradient_add_smul ((htw t ht).1.of_le (by norm_num)) (htw' t ht).1 ε x],
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have htor := abs_torusIntegral_le_mul (hg₀_c.norm.pow 2) (C := (B₁ + B₂) ^ 2) fun x hx ↦ by
        have hxK : (t, x) ∈ Icc 0 T ×ˢ ((fun p : ℝ × ℝ ↦ vec2Mk p.1 p.2) ''
            (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi))) :=
          ⟨ht, torusBox_subset_torusBoxClosure' hx⟩
        have hb : ‖∇ (twSol φ t) x + ε • ∇ (tw' t) x‖ ≤ B₁ + B₂ := by
          calc ‖∇ (twSol φ t) x + ε • ∇ (tw' t) x‖
              ≤ ‖∇ (twSol φ t) x‖ + ‖ε • ∇ (tw' t) x‖ := norm_add_le _ _
            _ = ‖∇ (twSol φ t) x‖ + |ε| * ‖∇ (tw' t) x‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ B₁ + 1 * B₂ := add_le_add (hB₁ (t, x) hxK)
                (mul_le_mul hε1 (hB₂ (t, x) hxK) (norm_nonneg _) zero_le_one)
            _ = B₁ + B₂ := by ring
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hb 2
      calc (1 / 2 : ℝ) * |torusIntegral _| ≤ (1 / 2 : ℝ) * (V * (B₁ + B₂) ^ 2) :=
            mul_le_mul_of_nonneg_left htor (by norm_num)
        _ = (1 / 2 : ℝ) * V * (B₁ + B₂) ^ 2 := by ring
    have hi1 : IntervalIntegrable (fun t ↦ (Ptarget t - P₁ t) ^ 2) volume 0 T :=
      ((hP.sub hcP₁).pow 2).intervalIntegrable_of_Icc hT.le
    have hi0 : IntervalIntegrable (fun t ↦ (Ptarget t - P₀ t) ^ 2) volume 0 T :=
      ((hP.sub hcP₀).pow 2).intervalIntegrable_of_Icc hT.le
    have hpt_sq : ∀ t ∈ Icc 0 T, |(Ptarget t - P₁ t) ^ 2 - (Ptarget t - P₀ t) ^ 2| ≤
        C₀ * E ε + E ε ^ 2 := fun t ht ↦ by
      have hfac : (Ptarget t - P₁ t) ^ 2 - (Ptarget t - P₀ t) ^ 2 =
          (P₀ t - P₁ t) * (2 * (Ptarget t - P₀ t) - (P₁ t - P₀ t)) := by ring
      have hbp : |Ptarget t| ≤ BP := by simpa only [Real.norm_eq_abs] using hBP t ht
      have hp0 := hP₀_le t ht
      have hpd := hP_diff t ht
      rw [hfac, abs_mul]
      calc |P₀ t - P₁ t| * |2 * (Ptarget t - P₀ t) - (P₁ t - P₀ t)|
          ≤ E ε * (C₀ + E ε) := by
            refine mul_le_mul (by simpa only [abs_sub_comm] using hpd) ?_
              (abs_nonneg _) (hE0 ε)
            calc |2 * (Ptarget t - P₀ t) - (P₁ t - P₀ t)|
                ≤ |2 * (Ptarget t - P₀ t)| + |P₁ t - P₀ t| := abs_sub _ _
              _ = 2 * |Ptarget t - P₀ t| + |P₁ t - P₀ t| := by
                  rw [abs_mul, abs_of_nonneg (by norm_num)]
              _ ≤ 2 * (|Ptarget t| + |P₀ t|) + |P₁ t - P₀ t| :=
                  add_le_add (mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)) le_rfl
              _ ≤ 2 * (BP + (1 / 2 : ℝ) * V * (B₁ + B₂) ^ 2) + E ε :=
                  add_le_add (mul_le_mul_of_nonneg_left (add_le_add hbp hp0) (by norm_num)) hpd
              _ = C₀ + E ε := by dsimp [C₀]; ring
        _ = C₀ * E ε + E ε ^ 2 := by ring
    rw [closureObjective_def, closureObjective_def, ← mul_sub,
      ← intervalIntegral.integral_sub hi1 hi0, abs_mul]
    calc |1 / (2 * D)| * |∫ t in (0 : ℝ)..T, (Ptarget t - P₁ t) ^ 2 - (Ptarget t - P₀ t) ^ 2|
        ≤ |1 / (2 * D)| * (T * (C₀ * E ε + E ε ^ 2)) :=
          mul_le_mul_of_nonneg_left (abs_integral_Icc_le_mul hT.le hpt_sq) (abs_nonneg _)
      _ = Kobj * (C₀ * E ε + E ε ^ 2) := by dsimp [Kobj]; ring
  have hM_to0 : Tendsto M (𝓝[≠] 0) (𝓝 0) := by
    have h := (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds |>.mul hM_tend
    refine (by simpa using h : Tendsto (fun ε ↦ |ε| * (|ε|⁻¹ * M ε)) (𝓝[≠] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
    rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.2 hε), one_mul]
  have hE_to0 : Tendsto E (𝓝[≠] 0) (𝓝 0) := by
    simpa [E] using ((tendsto_const_nhds.mul hM_to0).add (tendsto_const_nhds.mul (hM_to0.pow 2)))
  have hE_lo : Tendsto (fun ε ↦ |ε|⁻¹ * E ε) (𝓝[≠] 0) (𝓝 0) := by
    rw [show (fun ε ↦ |ε|⁻¹ * E ε) =
        fun ε ↦ V * (B₁ + B₂) * (|ε|⁻¹ * M ε) + (1 / 2 : ℝ) * V * (|ε|⁻¹ * M ε) * M ε from
      funext fun ε ↦ by dsimp [E]; ring]
    simpa using ((tendsto_const_nhds.mul hM_tend).add
      ((tendsto_const_nhds.mul hM_tend).mul hM_to0))
  have hlo_rhs : Tendsto (fun ε ↦ |ε|⁻¹ * (Kobj * (C₀ * E ε + E ε ^ 2))) (𝓝[≠] 0) (𝓝 0) := by
    rw [show (fun ε ↦ |ε|⁻¹ * (Kobj * (C₀ * E ε + E ε ^ 2))) =
        fun ε ↦ Kobj * (C₀ * (|ε|⁻¹ * E ε) + (|ε|⁻¹ * E ε) * E ε) from funext fun ε ↦ by ring]
    simpa using (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hE_lo).add (hE_lo.mul hE_to0)))
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
    (hbound.mono fun ε hε ↦ mul_le_mul_of_nonneg_left hε (inv_nonneg.2 (abs_nonneg _))) hlo_rhs

/-- Convergence $\kappa_3(\epsilon) \to 1$ as $\epsilon \to 0^+$ validating
the pushforward $L^2(0, 1)$ objective gradient `closureGradL2`. -/
theorem tendsto_kappa3_one {T D νN α η ν₀ smax : ℝ} {Ptarget : ℝ → ℝ}
    (hP : ContinuousOn Ptarget (Icc 0 T)) {φ φ' dφ : ℝ → ℝ}
    {twSol : (ℝ → ℝ) → ℝ → Vec2 → ℝ} {tψ tw' tψ' twStar tψStar : ℝ → Vec2 → ℝ}
    (htw_reg : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (twSol φ t) ∧ ContDiff ℝ 2 (tψ t) ∧
      IsDoublyTwoPiPeriodic (twSol φ t) ∧ IsDoublyTwoPiPeriodic (tψ t))
    (hpert : SolvesLESPerturbation T νN α η ν₀ smax φ φ' dφ (twSol φ) tψ tw' tψ')
    (hadj : SolvesLESObjAdjoint T D νN α η ν₀ smax Ptarget φ φ' (twSol φ) tψ twStar tψStar)
    (hflux' : ∀ t ∈ Ioc 0 T, ContDiff ℝ 1 (fun y ↦
      eddyFluxLinearized νN η ν₀ smax φ φ' (∇ (twSol φ t) y) (∇ (tw' t) y)))
    (hfluxStar : ∀ t ∈ Ioc 0 T, ContDiff ℝ 1 (fun y ↦
      eddyFluxLinearized νN η ν₀ smax φ φ' (∇ (twSol φ t) y) (∇ (twStar t) y)))
    (hc_w' : ContinuousOn (Function.uncurry tw') (Icc 0 T ×ˢ univ))
    (hc_wStar : ContinuousOn (Function.uncurry twStar) (Icc 0 T ×ˢ univ))
    (hc_dw' : ContinuousOn (fun p : ℝ × Vec2 ↦ derivWithin (fun s ↦ tw' s p.2) (Icc 0 T) p.1)
      (Icc 0 T ×ˢ univ))
    (hc_dwStar : ContinuousOn (fun p : ℝ × Vec2 ↦ derivWithin (fun s ↦ twStar s p.2) (Icc 0 T) p.1)
      (Icc 0 T ×ˢ univ))
    (hc_w0 : ContinuousOn (fun p : ℝ × Vec2 ↦ -(eddyViscosityBase η ν₀ (‖∇ (twSol φ p.1) p.2‖ ^ 2)
      * ⟪∇ (twSol φ p.1) p.2, ∇ (twStar p.1) p.2⟫_ℝ)) (Icc 0 T ×ˢ univ))
    (hc_rhs : ContinuousOn (fun p : ℝ × Vec2 ↦ eddyViscosityBase η ν₀ (‖∇ (twSol φ p.1) p.2‖ ^ 2)
      * ⟪∇ (twSol φ p.1) p.2, ∇ (twStar p.1) p.2⟫_ℝ * dφ (‖∇ (twSol φ p.1) p.2‖ ^ 2 / smax))
      (Icc 0 T ×ˢ univ))
    (hdφ : ContinuousOn dφ (Icc 0 1))
    (hgrad : ContinuousOn (fun p : ℝ × Vec2 ↦ ∇ (twSol φ p.1) p.2) (Icc 0 T ×ˢ univ))
    (hgrad' : ContinuousOn (fun p : ℝ × Vec2 ↦ ∇ (tw' p.1) p.2) (Icc 0 T ×ˢ univ))
    (hgradε : ∀ ε : ℝ, ContinuousOn (fun p : ℝ × Vec2 ↦ ∇ (twSol (φ + ε • dφ) p.1) p.2)
      (Icc 0 T ×ˢ univ))
    {M : ℝ → ℝ} (hM_tend : Tendsto (fun ε ↦ |ε|⁻¹ * M ε) (𝓝[≠] 0) (𝓝 0))
    (hM_bound : ∀ ε t x, t ∈ Icc 0 T → x ∈ torusBox →
      ‖∇ (twSol (φ + ε • dφ) t) x - (∇ (twSol φ t) x + ε • ∇ (tw' t) x)‖ ≤ M ε)
    (hsmap : AEMeasurable (strainStateMap smax (twSol φ)) (spaceTimeTorusMeasure T))
    (hpos : weightedPushforwardPos T smax (twSol φ) (fun p ↦
      -(eddyViscosityBase η ν₀ (‖∇ (twSol φ p.1) p.2‖ ^ 2) *
        ⟪∇ (twSol φ p.1) p.2, ∇ (twStar p.1) p.2⟫_ℝ)) ≪ volume.restrict (Ioo 0 1))
    (hneg : weightedPushforwardNeg T smax (twSol φ) (fun p ↦
      -(eddyViscosityBase η ν₀ (‖∇ (twSol φ p.1) p.2‖ ^ 2) *
        ⟪∇ (twSol φ p.1) p.2, ∇ (twStar p.1) p.2⟫_ℝ)) ≪ volume.restrict (Ioo 0 1))
    (hdJ : ∫ σ in (0 : ℝ)..1, closureGradL2 T η ν₀ smax (twSol φ) twStar σ * dφ σ ≠ 0) :
    let dJ := ∫ σ in (0 : ℝ)..1, closureGradL2 T η ν₀ smax (twSol φ) twStar σ * dφ σ
    Tendsto (kappaRatio (fun s : ℝ ↦ closureObjective T D Ptarget (twSol (φ + s • dφ))) 0 1 dJ)
      (𝓝[>] 0) (𝓝 1) := by
  intro dJ
  have hT : 0 < T := ((solvesLESPerturbation_def ..).1 hpert).1
  have hp := solvesLESPerturbation_def .. |>.1 hpert
  have htw_1 : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (twSol φ t) ∧ IsDoublyTwoPiPeriodic (twSol φ t) :=
    fun t ht ↦ ⟨(htw_reg t ht).1, (htw_reg t ht).2.2.1⟩
  have htw'_1 : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (tw' t) ∧ IsDoublyTwoPiPeriodic (tw' t) :=
    fun t ht ↦ ⟨(hp.2.2.1 t ht).1.of_le (by norm_num), (hp.2.2.1 t ht).2.2.1⟩
  have hd := hasDerivAt_closureObjective_of_stateDeriv (D := D) hT hP htw_1 htw'_1 hgrad hgrad'
    hgradε hM_tend hM_bound
  rw [closureObj_pushforward_pairing htw_reg hpert hadj hflux' hfluxStar hc_w' hc_wStar hc_dw'
    hc_dwStar hc_w0 hc_rhs hdφ hsmap hpos hneg] at hd
  refine tendsto_kappaRatio_one ?_ hdJ
  simpa [HasLineDerivAt, HasLineDerivWithinAt, hasDerivWithinAt_univ, smul_eq_mul] using hd

/-- Convergence $\kappa_4(\epsilon) \to 1$ as $\epsilon \to 0^+$ validating
the pushforward $L^2(0, 1)$ normal element `closureNormalL2`. -/
theorem tendsto_kappa4_one {T νN α η ν₀ smax : ℝ}
    {φ φ' dφ : ℝ → ℝ} {twSol : (ℝ → ℝ) → ℝ → Vec2 → ℝ} {tψ tw' tψ' tbwStar tbψStar : ℝ → Vec2 → ℝ}
    (htw_reg : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (twSol φ t) ∧ ContDiff ℝ 2 (tψ t) ∧
      IsDoublyTwoPiPeriodic (twSol φ t) ∧ IsDoublyTwoPiPeriodic (tψ t))
    (hpert : SolvesLESPerturbation T νN α η ν₀ smax φ φ' dφ (twSol φ) tψ tw' tψ')
    (hadj : SolvesLESEnstrophyAdjoint T νN α η ν₀ smax φ φ' (twSol φ) tψ tbwStar tbψStar)
    (hflux' : ∀ t ∈ Ioc 0 T, ContDiff ℝ 1 (fun y ↦
      eddyFluxLinearized νN η ν₀ smax φ φ' (∇ (twSol φ t) y) (∇ (tw' t) y)))
    (hfluxStar : ∀ t ∈ Ioc 0 T, ContDiff ℝ 1 (fun y ↦
      eddyFluxLinearized νN η ν₀ smax φ φ' (∇ (twSol φ t) y) (∇ (tbwStar t) y)))
    (hc_w' : ContinuousOn (Function.uncurry tw') (Icc 0 T ×ˢ univ))
    (hc_wStar : ContinuousOn (Function.uncurry tbwStar) (Icc 0 T ×ˢ univ))
    (hc_dw' : ContinuousOn (fun p : ℝ × Vec2 ↦ derivWithin (fun s ↦ tw' s p.2) (Icc 0 T) p.1)
      (Icc 0 T ×ˢ univ))
    (hc_dwStar : ContinuousOn (fun p : ℝ × Vec2 ↦ derivWithin (fun s ↦ tbwStar s p.2) (Icc 0 T) p.1)
      (Icc 0 T ×ˢ univ))
    (hc_w0 : ContinuousOn (fun p : ℝ × Vec2 ↦ -(eddyViscosityBase η ν₀ (‖∇ (twSol φ p.1) p.2‖ ^ 2)
      * ⟪∇ (twSol φ p.1) p.2, ∇ (tbwStar p.1) p.2⟫_ℝ)) (Icc 0 T ×ˢ univ))
    (hc_rhs : ContinuousOn (fun p : ℝ × Vec2 ↦ eddyViscosityBase η ν₀ (‖∇ (twSol φ p.1) p.2‖ ^ 2)
      * ⟪∇ (twSol φ p.1) p.2, ∇ (tbwStar p.1) p.2⟫_ℝ * dφ (‖∇ (twSol φ p.1) p.2‖ ^ 2 / smax))
      (Icc 0 T ×ˢ univ))
    (hdφ : ContinuousOn dφ (Icc 0 1))
    (htw_cont : ContinuousOn (Function.uncurry (twSol φ)) (Icc 0 T ×ˢ univ))
    (hwε_cont : ∀ ε : ℝ, ContinuousOn (Function.uncurry (twSol (φ + ε • dφ))) (Icc 0 T ×ˢ univ))
    {M : ℝ → ℝ} (hM_tend : Tendsto (fun ε ↦ |ε|⁻¹ * M ε) (𝓝[≠] 0) (𝓝 0))
    (hM_bound : ∀ ε t x, t ∈ Icc 0 T → x ∈ torusBox →
      |twSol (φ + ε • dφ) t x - (twSol φ t x + ε * tw' t x)| ≤ M ε)
    (hsmap : AEMeasurable (strainStateMap smax (twSol φ)) (spaceTimeTorusMeasure T))
    (hpos : weightedPushforwardPos T smax (twSol φ) (fun p ↦
      -(eddyViscosityBase η ν₀ (‖∇ (twSol φ p.1) p.2‖ ^ 2) *
        ⟪∇ (twSol φ p.1) p.2, ∇ (tbwStar p.1) p.2⟫_ℝ)) ≪ volume.restrict (Ioo 0 1))
    (hneg : weightedPushforwardNeg T smax (twSol φ) (fun p ↦
      -(eddyViscosityBase η ν₀ (‖∇ (twSol φ p.1) p.2‖ ^ 2) *
        ⟪∇ (twSol φ p.1) p.2, ∇ (tbwStar p.1) p.2⟫_ℝ)) ≪ volume.restrict (Ioo 0 1))
    (hdE : ∫ σ in (0 : ℝ)..1, closureNormalL2 T η ν₀ smax (twSol φ) tbwStar σ * dφ σ ≠ 0) :
    let dE := ∫ σ in (0 : ℝ)..1, closureNormalL2 T η ν₀ smax (twSol φ) tbwStar σ * dφ σ
    Tendsto (kappaRatio (fun s : ℝ ↦ closureAvgEnstrophy T (twSol (φ + s • dφ))) 0 1 dE)
      (𝓝[>] 0) (𝓝 1) := by
  intro dE
  have hT : 0 < T := ((solvesLESPerturbation_def ..).1 hpert).1
  have hd := hasDerivAt_closureAvgEnstrophy_of_stateDeriv hT htw_cont hc_w' hwε_cont hM_tend
    hM_bound
  rw [closureEnstrophy_pushforward_pairing htw_reg hpert hadj hflux' hfluxStar hc_w' hc_wStar
    hc_dw' hc_dwStar hc_w0 hc_rhs hdφ hsmap hpos hneg] at hd
  refine tendsto_kappaRatio_one ?_ hdE
  simpa [HasLineDerivAt, HasLineDerivWithinAt, hasDerivWithinAt_univ, smul_eq_mul] using hd

end BenchmarksAndKappa

end Papers.arxiv_2312_01929
