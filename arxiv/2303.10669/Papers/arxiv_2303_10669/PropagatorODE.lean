module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ravshan Ashurov and Oqila Mukhiddinova, "Inverse problem of determining the order of the
fractional derivative in the Rayleigh-Stokes equation", arXiv:2303.10669 (v1),
https://arxiv.org/abs/2303.10669. Original paper copyright (c) 2023 Ravshan Ashurov and Oqila
Mukhiddinova, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2303_10669.PropagatorRegularity
public import Papers.arxiv_2303_10669.VolterraUniqueness

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Mode Propagator Abel-Volterra ODE Solution, Decay Bounds, and Endpoint Estimates

This module establishes the Laplace transform, Abel-Volterra integral equation, unique scalar
Cauchy problem solution, uniform decay and time-integral estimates, and boundary-layer bounds at
$\gamma = 1$, $\lambda = 1$ for the mode propagator $B_\alpha(\lambda, t)$:
1. The Laplace transform $\int_0^\infty e^{-s t} B_\alpha(\lambda, t)\,\mathrm{d}t =
   \frac{1}{s + \lambda(1 + \gamma s^\alpha)}$ and the second-kind Abel-Volterra identity via
   Lerch's uniqueness theorem, showing that $y(t) = y_0 B_\alpha(\lambda, t)$ is the unique
   guarded solution of the scalar fractional Rayleigh-Stokes Cauchy problem.
2. Uniform decay $\lambda B_\alpha(\lambda, t) < C(\gamma, \alpha) \min(t^{-1}, t^{\alpha - 1})$,
   integrability $\int_0^T B_\alpha(\lambda, t)\,\mathrm{d}t \le \lambda^{-1}$, and endpoint
   boundary-layer bounds at $\gamma = 1$, $\lambda = 1$.

## Main declarations

* `laplace_propagator`, `volterra_propagator`,
  `isScalarCauchySolutionIci_propagator`,
  `isScalarCauchySolution_propagator`,
  `isScalarCauchySolutionIci_mul_propagator`,
  `isScalarCauchySolution_mul_propagator`,
  `eq_mul_propagator_of_isScalarCauchySolution`.
* `propagatorDecayConst`, `propagatorDecayConst_pos`,
  `mul_propagator_lt_min`, `exists_mul_propagator_lt_min`,
  `setIntegral_propagator_le_inv`, `integral_propagator_le_inv`.
* `propagator_one_one_le_near_zero`,
  `propagator_one_one_le_near_one`, `propagator_one_half_one_gt`.

## Source correspondence

Formalizes Section 3 of `arXiv:2303.10669v1`:
* Equations `\label{B}`, `\label{BCauchySolutionIN}` and Lemma
  `\label{BazhEquation}`: `laplace_propagator`,
  `volterra_propagator`, `isScalarCauchySolutionIci_propagator`,
  `isScalarCauchySolution_propagator`,
  `isScalarCauchySolutionIci_mul_propagator`,
  `isScalarCauchySolution_mul_propagator`,
  `eq_mul_propagator_of_isScalarCauchySolution`.
* Lemma `\label{Bazh}` item (3): `propagatorDecayConst`,
  `propagatorDecayConst_pos`, `mul_propagator_lt_min`,
  `exists_mul_propagator_lt_min`.
* Lemma `\label{Bazh}` item (4): `setIntegral_propagator_le_inv`,
  `integral_propagator_le_inv`.
* Endpoint boundary-layer bounds: `propagator_one_one_le_near_zero`,
  `propagator_one_one_le_near_one`, `propagator_one_half_one_gt`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2303_10669

private lemma sin_pi_pos' {α : ℝ} (hα : α ∈ Set.Ioo 0 1) : 0 < Real.sin (α * Real.pi) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos hα.1 Real.pi_pos) (mul_lt_of_lt_one_left Real.pi_pos hα.2)

private lemma integrableOn_spectralDensity' {γ α lam : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam : 0 < lam) : IntegrableOn (spectralDensity γ α lam) (Set.Ioi (0 : ℝ)) := by
  simpa only [mul_zero, Real.exp_zero, one_mul] using
    integrableOn_exp_neg_mul_spectralDensity hγ hα hlam le_rfl

private lemma continuousOn_spectralDensity_Ici'' {γ α lam : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) :
    ContinuousOn (spectralDensity γ α lam) (Set.Ici 0) := by
  have : Continuous (fun r : ℝ ↦ r ^ α) := Real.continuous_rpow_const hα.1.le
  rw [funext (spectralDensity_def γ α lam)]
  refine (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
    fun r (hr : 0 ≤ r) ↦ ?_
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [Real.zero_rpow hα.1.ne', (sq_pos_of_pos hlam).ne']
  · have := sin_pi_pos' hα; have := Real.rpow_pos_of_pos hr_pos α
    exact (by positivity : 0 < (-r + lam * γ * r ^ α * Real.cos (α * Real.pi) + lam) ^ 2 +
      (lam * γ * r ^ α * Real.sin (α * Real.pi)) ^ 2).ne'

private lemma integrableOn_rpow_mul_exp_neg_mul {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    IntegrableOn (fun r : ℝ ↦ r ^ (a - 1) * Real.exp (-(t * r))) (Set.Ioi 0) := by
  have hcomp : IntegrableOn (fun r ↦ Real.exp (-(t * r)) * (t * r) ^ (a - 1)) (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun x ↦ Real.exp (-x) * x ^ (a - 1)) 0 ht).mpr
      (by simpa only [mul_zero] using Real.GammaIntegral_convergent ha)
  have hmul : IntegrableOn (fun r ↦ (t ^ (a - 1))⁻¹ * (Real.exp (-(t * r)) * (t * r) ^ (a - 1)))
      (Set.Ioi 0) := hcomp.const_mul (t ^ (a - 1))⁻¹
  refine hmul.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.mul_rpow ht.le (mem_Ioi.mp hr).le]
  have : t ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  field_simp

private lemma mul_exp_neg_mul_le_inv' {r t : ℝ} (ht : 0 < t) : r * Real.exp (-r * t) ≤ 1 / t := by
  have h1 : r * t ≤ Real.exp (r * t) :=
    (by linarith : r * t ≤ r * t + 1).trans (Real.add_one_le_exp (r * t))
  have h2 : (r * t) * Real.exp (-(r * t)) ≤ 1 := by
    calc (r * t) * Real.exp (-(r * t))
        ≤ Real.exp (r * t) * Real.exp (-(r * t)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [le_div_iff₀ ht]; linarith [show r * Real.exp (-r * t) * t = (r * t) * Real.exp (-(r * t)) by
    rw [neg_mul]; ring]

/-! ### Laplace transform, Abel-Volterra identity, and scalar Cauchy problem -/

private lemma integrableOn_and_integral_Ioi_sub_right {g : ℝ → ℝ} (τ : ℝ)
    (hg : IntegrableOn g (Set.Ioi (0 : ℝ))) :
    IntegrableOn (fun t ↦ g (t - τ)) (Set.Ioi τ) ∧
      (∫ t in Set.Ioi τ, g (t - τ)) = ∫ u in Set.Ioi (0 : ℝ), g u := by
  have hind : (Set.Ioi τ).indicator (fun t ↦ g (t - τ)) =
      fun t ↦ (Set.Ioi (0 : ℝ)).indicator g (t - τ) := by
    ext t; by_cases h : τ < t
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (sub_pos.mpr h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (by simpa [sub_pos] using h)]
  have hg_ind := (integrable_indicator_iff measurableSet_Ioi).mpr hg
  exact ⟨by rw [← integrable_indicator_iff measurableSet_Ioi, hind]; exact hg_ind.comp_sub_right τ,
    by rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi, hind,
      integral_sub_right_eq_self]⟩

/-- **Laplace transform of the mode propagator**: for $\gamma > 0$, $\alpha \in (0, 1)$,
$\lambda > 0$, and $s > 0$,
$\int_0^\infty e^{-s t} B_\alpha(\lambda, t)\,\mathrm{d}t =
\frac{1}{s + \lambda(1 + \gamma s^\alpha)}$. -/
theorem laplace_propagator {γ α lam s : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam : 0 < lam) (hs : 0 < s) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * propagator γ α lam t =
      1 / (s + lam * (1 + γ * s ^ α)) := by
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun t r ↦ Real.exp (-((s + r) * t)) * spectralDensity γ α lam r
  have hmeas_F : AEStronglyMeasurable F.uncurry (μ.prod μ) := by
    have hprod_eq : μ.prod μ = (volume.prod volume).restrict (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
      dsimp [μ]; rw [Measure.prod_restrict]
    rw [hprod_eq]
    exact ((Continuous.continuousOn (by fun_prop)).mul
      ((continuousOn_spectralDensity_Ici'' hγ hα hlam).comp continuous_snd.continuousOn
        fun _ (hp : _ ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) ↦ hp.2.le)).aestronglyMeasurable
      (measurableSet_Ioi.prod measurableSet_Ioi)
  have hint_t : ∀ r > 0, IntegrableOn (fun t ↦ F t r) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), F t r) = spectralDensity γ α lam r / (s + r) := fun r hr ↦ by
    have hsr : -(s + r) < 0 := by linarith
    rw [show (fun t ↦ F t r) = fun t ↦ Real.exp (-(s + r) * t) * spectralDensity γ α lam r from
      funext fun t ↦ by dsimp [F]; ring_nf]
    refine ⟨(integrableOn_exp_mul_Ioi hsr 0).mul_const _, ?_⟩
    rw [integral_mul_const, integral_exp_mul_Ioi hsr 0]; simp only [mul_zero, Real.exp_zero]
    field_simp [(add_pos hs hr).ne']
  have hint_prod : Integrable F.uncurry (μ.prod μ) := by
    rw [integrable_prod_iff' hmeas_F]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr; exact (hint_t r hr).1
    · have hcongr : (fun r ↦ ∫ t, ‖Function.uncurry F (t, r)‖ ∂μ) =ᵐ[μ]
          fun r ↦ spectralDensity γ α lam r * (s + r)⁻¹ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hnn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ F t r := fun t _ ↦
          mul_nonneg (Real.exp_pos _).le (spectralDensity_nonneg hγ hα hlam hr.le)
        have hcongr_t : (fun t ↦ ‖Function.uncurry F (t, r)‖) =ᵐ[μ] fun t ↦ F t r := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact Real.norm_of_nonneg (hnn t ht)
        rw [integral_congr_ae hcongr_t, (hint_t r hr).2, div_eq_mul_inv]
      have hdom : IntegrableOn (fun r ↦ (1 / s) * spectralDensity γ α lam r) (Set.Ioi 0) :=
        (integrableOn_spectralDensity' hγ hα hlam).const_mul (1 / s)
      refine hdom.mono' (((integrableOn_spectralDensity' hγ hα hlam).aestronglyMeasurable.mul
        (continuous_const.add continuous_id).measurable.inv.aestronglyMeasurable).congr hcongr.symm)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hnn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ F t r := fun t _ ↦
        mul_nonneg (Real.exp_pos _).le (spectralDensity_nonneg hγ hα hlam hr.le)
      have hcongr_t : (fun t ↦ ‖Function.uncurry F (t, r)‖) =ᵐ[μ] fun t ↦ F t r := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact Real.norm_of_nonneg (hnn t ht)
      have heq : (∫ t, ‖Function.uncurry F (t, r)‖ ∂μ) = spectralDensity γ α lam r / (s + r) := by
        rw [integral_congr_ae hcongr_t, (hint_t r hr).2]
      have hsn := spectralDensity_nonneg hγ hα hlam hr.le
      rw [heq, Real.norm_of_nonneg (div_nonneg hsn (add_pos hs hr).le), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right
        (((inv_le_inv₀ (add_pos hs hr) hs).mpr (by linarith [mem_Ioi.mp hr])).trans_eq
          (one_div s).symm) hsn
  calc ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * propagator γ α lam t
      = ∫ t, (∫ r, F t r ∂μ) ∂μ := setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
          rw [propagator_def, ← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
            dsimp [F]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    _ = ∫ r, (∫ t, F t r ∂μ) ∂μ := integral_integral_swap hint_prod
    _ = ∫ r in Set.Ioi (0 : ℝ), spectralDensity γ α lam r / (s + r) :=
          setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ (hint_t r hr).2
    _ = 1 / (s + lam * (1 + γ * s ^ α)) := integral_spectralDensity_div_add hγ hα hlam hs

private lemma laplace_riemannLiouvilleIntegral {β s : ℝ} {f : ℝ → ℝ}
    (hβ : 0 < β) (hs : 0 < s) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) (hf_le : ∀ t ≥ 0, f t ≤ 1) :
    IntegrableOn (fun t ↦ Real.exp (-(s * t)) * riemannLiouvilleIntegral β 0 f t) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * riemannLiouvilleIntegral β 0 f t) =
        (1 / s) ^ β * ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-(s * τ)) * f τ := by
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}
  have hS_meas : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_snd).measurableSet.inter
      (isOpen_lt continuous_snd continuous_fst).measurableSet
  let raw : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (-(s * p.1)) * (((p.1 - p.2) ^ (β - 1) / Real.Gamma β) * f p.2)
  let K : ℝ → ℝ → ℝ := fun t τ ↦ S.indicator raw (t, τ)
  have hK_meas : AEStronglyMeasurable K.uncurry (μ.prod μ) := by
    have hprod_eq : μ.prod μ = (volume.prod volume).restrict (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
      dsimp [μ]; rw [Measure.prod_restrict]
    have hcont_S : ContinuousOn raw S :=
      (Continuous.continuousOn (by fun_prop)).mul
        ((((continuous_fst.sub continuous_snd).continuousOn.rpow_const
          fun _ (hp : _ ∈ S) ↦ Or.inl (sub_pos.mpr hp.2).ne').div_const _).mul
          (hf_cont.comp continuous_snd.continuousOn fun _ (hp : _ ∈ S) ↦ hp.1.le))
    rw [hprod_eq]
    have hK_vm : AEStronglyMeasurable K.uncurry (volume.prod volume) :=
      (aestronglyMeasurable_indicator_iff hS_meas).mpr (hcont_S.aestronglyMeasurable hS_meas)
    exact hK_vm.mono_measure Measure.restrict_le_self
  have hGamma_pos : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hg_base := integrableOn_rpow_mul_exp_neg_mul hβ hs
  have hinner_t : ∀ τ > 0, IntegrableOn (fun t ↦ K t τ) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), K t τ) = (1 / s) ^ β * (Real.exp (-(s * τ)) * f τ) := fun τ hτ ↦ by
    let g : ℝ → ℝ := fun u ↦
      (Real.exp (-(s * τ)) * f τ / Real.Gamma β) * (u ^ (β - 1) * Real.exp (-(s * u)))
    obtain ⟨hshift_int, hshift_eq⟩ :=
      integrableOn_and_integral_Ioi_sub_right τ (hg_base.const_mul _)
    have hind_eq : Set.EqOn (fun t ↦ K t τ)
        (Set.indicator (Set.Ioi τ) (fun t ↦ g (t - τ))) (Set.Ioi 0) := fun t _ ↦ by
      dsimp only
      by_cases hlt : τ < t
      · have hm : (t, τ) ∈ S := ⟨hτ, hlt⟩
        have h1 : K t τ = raw (t, τ) := Set.indicator_of_mem hm raw
        rw [h1, Set.indicator_of_mem hlt]
        dsimp [raw, g]
        rw [show Real.exp (-(s * t)) = Real.exp (-(s * τ)) * Real.exp (-(s * (t - τ))) by
          rw [← Real.exp_add]; congr 1; ring]
        ring
      · have hnm : (t, τ) ∉ S := fun hm ↦ hlt hm.2
        have h1 : K t τ = 0 := Set.indicator_of_notMem hnm raw
        rw [h1, Set.indicator_of_notMem hlt]
    refine ⟨((integrable_indicator_iff measurableSet_Ioi).mpr hshift_int).integrableOn.congr_fun
      hind_eq.symm measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hind_eq, ← integral_indicator measurableSet_Ioi,
      Set.indicator_indicator, Set.inter_comm, Set.Ioi_inter_Ioi, max_eq_left hτ.le,
      integral_indicator measurableSet_Ioi, hshift_eq]
    rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hβ hs]
    field_simp [hGamma_pos.ne']
  have hf_lap_int : IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * f τ) (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (by linarith : -s < 0) 0).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        ((hf_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hf_nn τ hτ.le)),
      show -(s * τ) = -s * τ by ring]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (hf_le τ hτ.le)
  have hK_nn : ∀ t τ, 0 ≤ K t τ := fun t τ ↦ by
    by_cases hm : (t, τ) ∈ S
    · rw [show K t τ = raw (t, τ) from Set.indicator_of_mem hm raw]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (div_nonneg
        (Real.rpow_nonneg (sub_pos.mpr hm.2).le _) hGamma_pos.le) (hf_nn τ hm.1.le))
    · rw [show K t τ = 0 from Set.indicator_of_notMem hm raw]
  have hprod_int : Integrable K.uncurry (μ.prod μ) := by
    rw [integrable_prod_iff' hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ; exact (hinner_t τ hτ).1
    · have hdom : IntegrableOn (fun τ ↦ (1 / s) ^ β * (Real.exp (-(s * τ)) * f τ)) (Set.Ioi 0) :=
        hf_lap_int.const_mul ((1 / s) ^ β)
      refine hdom.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioi
      simp_rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (hK_nn _ τ)]
      exact ((hinner_t τ hτ).2).symm
  have houter_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∫ τ in Set.Ioi (0 : ℝ), K t τ) = Real.exp (-(s * t)) * riemannLiouvilleIntegral β 0 f t := by
    intro t _
    rw [riemannLiouvilleIntegral_def, ← integral_const_mul,
      ← Measure.restrict_restrict_of_subset Set.Ioo_subset_Ioi_self,
      ← integral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    by_cases hlt : τ < t
    · have hm : (t, τ) ∈ S := ⟨hτ, hlt⟩
      have hm' : τ ∈ Set.Ioo 0 t := ⟨hτ, hlt⟩
      have h1 : K t τ = raw (t, τ) := Set.indicator_of_mem hm raw
      rw [h1, Set.indicator_of_mem hm']
      change Real.exp (-(s * t)) * ((t - τ) ^ (β - 1) / Real.Gamma β * f τ) =
        Real.exp (-(s * t)) * (((t - τ) ^ (β - 1) / Real.Gamma β) • f τ)
      rw [smul_eq_mul]
    · have hnm : (t, τ) ∉ S := fun hm ↦ hlt hm.2
      have hnm' : τ ∉ Set.Ioo 0 t := fun hm ↦ hlt hm.2
      have h1 : K t τ = 0 := Set.indicator_of_notMem hnm raw
      rw [h1, Set.indicator_of_notMem hnm']
  have hint_outer : IntegrableOn (fun t ↦ ∫ τ in Set.Ioi (0 : ℝ), K t τ) (Set.Ioi 0) :=
    hprod_int.integral_prod_left
  exact ⟨hint_outer.congr_fun houter_eq measurableSet_Ioi,
    by calc (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * riemannLiouvilleIntegral β 0 f t)
          = ∫ t, (∫ τ, K t τ ∂μ) ∂μ :=
            setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (houter_eq t ht).symm
        _ = ∫ τ, (∫ t, K t τ ∂μ) ∂μ := integral_integral_swap hprod_int
        _ = (1 / s) ^ β * ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-(s * τ)) * f τ := by
            rw [← integral_const_mul]
            exact setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ (hinner_t τ hτ).2⟩

/-- **Abel-Volterra integral equation for the mode propagator**: for $\gamma > 0$,
$\alpha \in (0, 1)$, $\lambda > 0$, and $t \ge 0$,
$B_\alpha(\lambda, t) + \lambda \int_0^t B_\alpha(\lambda, \tau)\,\mathrm{d}\tau +
\lambda \gamma (I_{0^+}^{1 - \alpha} B_\alpha(\lambda, \cdot))(t) = 1$. -/
theorem volterra_propagator {γ α lam t : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam : 0 < lam) (ht : 0 ≤ t) :
    propagator γ α lam t + lam * (∫ τ in Set.Ioo 0 t, propagator γ α lam τ) +
      lam * γ * MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (propagator γ α lam) t = 1 := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [propagator_zero hγ hα hlam, riemannLiouvilleIntegral_same]
  · let B := propagator γ α lam
    have hB_cont := continuousOn_propagator_Ici hγ hα hlam
    have hB_nn : ∀ τ ≥ 0, 0 ≤ B τ := fun τ hτ ↦ (propagator_pos hγ hα hlam hτ).le
    have hB_le : ∀ τ ≥ 0, B τ ≤ 1 := fun τ hτ ↦ by
      rcases hτ.eq_or_lt with rfl | hpos
      · exact (propagator_zero hγ hα hlam).le
      · exact (propagator_lt_one hγ hα hlam hpos).le
    have h1α : 0 < 1 - α := sub_pos.mpr hα.2
    let L : ℝ → ℝ := fun τ ↦ B τ + lam * riemannLiouvilleIntegral 1 0 B τ +
      lam * γ * riemannLiouvilleIntegral (1 - α) 0 B τ
    have hL_cont : ContinuousOn L (Set.Ioi 0) := fun τ (hτ : 0 < τ) ↦ by
      have hIcc : ContinuousOn L (Set.Icc 0 (τ + 1)) :=
        ((hB_cont.mono Set.Icc_subset_Ici_self).add (continuousOn_const.mul
          (continuousOn_riemannLiouvilleIntegral one_pos (by linarith)
            (hB_cont.mono Set.Icc_subset_Ici_self)))).add (continuousOn_const.mul
          (continuousOn_riemannLiouvilleIntegral h1α (by linarith)
            (hB_cont.mono Set.Icc_subset_Ici_self)))
      exact (hIcc.continuousAt (Icc_mem_nhds hτ (lt_add_one τ))).continuousWithinAt
    have hB_lap1 : IntegrableOn (fun τ ↦ Real.exp (-(1 * τ)) * B τ) (Set.Ioi 0) := by
      refine (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          ((hB_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hB_nn τ hτ.le)),
        show -(1 * τ) = -1 * τ by ring]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (hB_le τ hτ.le)
    have hL_int1 : IntegrableOn (fun τ ↦ Real.exp (-(1 * τ)) * L τ) (Set.Ioi 0) :=
      ((hB_lap1.add
        ((laplace_riemannLiouvilleIntegral one_pos one_pos hB_cont hB_nn hB_le).1.const_mul
          lam)).add
        ((laplace_riemannLiouvilleIntegral h1α one_pos hB_cont hB_nn hB_le).1.const_mul
          (lam * γ))).congr_fun (fun τ _ ↦ by dsimp [L]; ring) measurableSet_Ioi
    have hconst_int1 : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(1 * τ)) * 1) (Set.Ioi 0) := by
      simpa [neg_mul] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    have heq_on : Set.EqOn L (fun _ ↦ 1) (Set.Ioi 0) := by
      refine eq_of_laplace_eq_of_continuousOn hL_cont continuousOn_const hL_int1 hconst_int1
        fun s (hs : 1 ≤ s) ↦ ?_
      have hs_pos : 0 < s := zero_lt_one.trans_le hs
      have hB_s := integrableOn_exp_neg_mul_of_le hB_lap1 hs
      obtain ⟨hrl1_int, hrl1_eq⟩ :=
        laplace_riemannLiouvilleIntegral one_pos hs_pos hB_cont hB_nn hB_le
      obtain ⟨hrlα_int, hrlα_eq⟩ :=
        laplace_riemannLiouvilleIntegral h1α hs_pos hB_cont hB_nn hB_le
      have hadd1 : IntegrableOn (fun t ↦ Real.exp (-(s * t)) * B t +
          lam * (Real.exp (-(s * t)) * riemannLiouvilleIntegral 1 0 B t)) (Set.Ioi 0) :=
        hB_s.add (hrl1_int.const_mul lam)
      have hcongr : Set.EqOn (fun τ ↦ Real.exp (-(s * τ)) * L τ)
          (fun τ ↦ (Real.exp (-(s * τ)) * B τ +
            lam * (Real.exp (-(s * τ)) * riemannLiouvilleIntegral 1 0 B τ)) +
            lam * γ * (Real.exp (-(s * τ)) * riemannLiouvilleIntegral (1 - α) 0 B τ))
          (Set.Ioi 0) := fun τ _ ↦ by dsimp [L]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
        integral_add hadd1 (hrlα_int.const_mul (lam * γ)),
        integral_add hB_s (hrl1_int.const_mul lam), integral_const_mul, integral_const_mul,
        hrl1_eq, hrlα_eq, laplace_propagator hγ hα hlam hs_pos, show (∫ τ in Set.Ioi (0 : ℝ),
          Real.exp (-(s * τ)) * 1) = 1 / s by
          simpa only [mul_one, neg_mul, mul_zero, Real.exp_zero, neg_div_neg_eq] using
            integral_exp_mul_Ioi (show -s < 0 by linarith) 0,
        Real.rpow_one, show (1 / s) ^ (1 - α) = s⁻¹ ^ (1 - α) by rw [one_div],
        Real.inv_rpow hs_pos.le, Real.rpow_sub hs_pos, Real.rpow_one]
      have : s ≠ 0 := hs_pos.ne'
      have : 0 < s ^ α := Real.rpow_pos_of_pos hs_pos α
      have : 0 < s + lam * (1 + γ * s ^ α) := by positivity
      field_simp; ring
    simpa only [L, B, riemannLiouvilleIntegral_one] using heq_on ht_pos

/-- For $\gamma > 0$, $\alpha \in (0, 1)$, and $\lambda > 0$, $B_\alpha(\lambda, \cdot)$ solves
`IsScalarCauchySolutionIci γ α lam 1`. -/
theorem isScalarCauchySolutionIci_propagator {γ α lam : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) :
    IsScalarCauchySolutionIci γ α lam 1 (propagator γ α lam) :=
  isScalarCauchySolutionIci_of_volterra hγ hlam (continuousOn_propagator_Ici hγ hα hlam)
    (propagator_zero hγ hα hlam) (differentiableOn_propagator_Ioi hγ hα hlam)
    (continuousOn_deriv_propagator_Ioi hγ hα hlam)
    fun t ht ↦ by linarith [volterra_propagator hγ hα hlam ht.le]

/-- For $\gamma > 0$, $\alpha \in (0, 1)$, $\lambda > 0$, and $T \in \mathbb{R}$,
$B_\alpha(\lambda, \cdot)$ solves `IsScalarCauchySolution γ α lam T 1`. -/
theorem isScalarCauchySolution_propagator {γ α lam : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) (T : ℝ) :
    IsScalarCauchySolution γ α lam T 1 (propagator γ α lam) :=
  (isScalarCauchySolutionIci_propagator hγ hα hlam).restrict T

/-- For $\gamma > 0$, $\alpha \in (0, 1)$, $\lambda > 0$, and $y_0 \in \mathbb{R}$,
$t \mapsto y_0 B_\alpha(\lambda, t)$ solves `IsScalarCauchySolutionIci γ α lam y₀`. -/
theorem isScalarCauchySolutionIci_mul_propagator {γ α lam : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) (y₀ : ℝ) :
    IsScalarCauchySolutionIci γ α lam y₀ (fun t ↦ y₀ * propagator γ α lam t) := by
  simpa only [mul_one] using (isScalarCauchySolutionIci_propagator hγ hα hlam).const_mul y₀

/-- For $\gamma > 0$, $\alpha \in (0, 1)$, $\lambda > 0$, and $T, y_0 \in \mathbb{R}$,
$t \mapsto y_0 B_\alpha(\lambda, t)$ solves `IsScalarCauchySolution γ α lam T y₀`. -/
theorem isScalarCauchySolution_mul_propagator {γ α lam : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) (T y₀ : ℝ) :
    IsScalarCauchySolution γ α lam T y₀ (fun t ↦ y₀ * propagator γ α lam t) :=
  (isScalarCauchySolutionIci_mul_propagator hγ hα hlam y₀).restrict T

/-- **Unique propagator representation for the scalar fractional Rayleigh-Stokes Cauchy problem**:
for $\gamma > 0$, $\alpha \in (0, 1)$, and $\lambda > 0$, every solution $y$ of
`IsScalarCauchySolution γ α lam T y₀ y` satisfies $y(t) = y_0 B_\alpha(\lambda, t)$ on $[0, T]$. -/
theorem eq_mul_propagator_of_isScalarCauchySolution {γ α lam T y₀ : ℝ} {y : ℝ → ℝ}
    (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (hy : IsScalarCauchySolution γ α lam T y₀ y) :
    ∀ t ∈ Set.Icc 0 T, y t = y₀ * propagator γ α lam t :=
  hy.eq_mul_of_one hα.2 (isScalarCauchySolution_propagator hγ hα hlam T)

/-! ### Decay and time-integral bounds for the mode propagator -/

/-- Explicit decay constant $C(\gamma, \alpha) = \frac{\Gamma(1 - \alpha)}{\pi \gamma
\sin(\alpha \pi)} + \frac{2}{\pi \sin(\alpha \pi)} + 2$ governing the short- and long-time upper
bound on $\lambda B_\alpha(\lambda, t)$. -/
noncomputable def propagatorDecayConst (γ α : ℝ) : ℝ :=
  Real.Gamma (1 - α) / (Real.pi * γ * Real.sin (α * Real.pi)) +
    2 / (Real.pi * Real.sin (α * Real.pi)) + 2

theorem propagatorDecayConst_def (γ α : ℝ) :
    propagatorDecayConst γ α =
      Real.Gamma (1 - α) / (Real.pi * γ * Real.sin (α * Real.pi)) +
        2 / (Real.pi * Real.sin (α * Real.pi)) + 2 := rfl

/-- Strict positivity of `propagatorDecayConst γ α` for $\gamma > 0$ and $\alpha \in (0, 1)$. -/
theorem propagatorDecayConst_pos {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) :
    0 < propagatorDecayConst γ α := by
  have hsin := sin_pi_pos' hα; have hG := Real.Gamma_pos_of_pos (sub_pos.mpr hα.2)
  rw [propagatorDecayConst_def]
  exact add_pos (add_pos (div_pos hG (mul_pos (mul_pos Real.pi_pos hγ) hsin))
    (div_pos two_pos (mul_pos Real.pi_pos hsin))) two_pos

/-- **Pointwise decay bound**: for $\gamma > 0$, $\alpha \in (0, 1)$, $\lambda > 0$, and $t > 0$,
$\lambda B_\alpha(\lambda, t) < C(\gamma, \alpha) \min(t^{-1}, t^{\alpha - 1})$ with
$C(\gamma, \alpha) = \mathrm{propagatorDecayConst}(\gamma, \alpha)$. -/
theorem mul_propagator_lt_min {γ α lam t : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam : 0 < lam) (ht : 0 < t) :
    lam * propagator γ α lam t < propagatorDecayConst γ α * min t⁻¹ (t ^ (α - 1)) := by
  have hsin := sin_pi_pos' hα; have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hG := Real.Gamma_pos_of_pos h1α
  let K₁ : ℝ := 1 / (Real.pi * γ * Real.sin (α * Real.pi))
  let C₁ : ℝ := Real.Gamma (1 - α) / (Real.pi * γ * Real.sin (α * Real.pi))
  let C₂ : ℝ := 2 / (Real.pi * Real.sin (α * Real.pi)) + 2
  have hK₁_pos : 0 < K₁ := by dsimp [K₁]; positivity
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  have hint_prop := integrableOn_exp_neg_mul_spectralDensity hγ hα hlam ht.le
  have hbound_rpow : lam * propagator γ α lam t ≤ C₁ * t ^ (α - 1) := by
    have hrpow_int : IntegrableOn (fun r : ℝ ↦ K₁ * (r ^ ((1 - α) - 1) * Real.exp (-(t * r))))
        (Set.Ioi 0) := (integrableOn_rpow_mul_exp_neg_mul h1α ht).const_mul K₁
    rw [propagator_def, ← integral_const_mul]
    calc (∫ r in Set.Ioi (0 : ℝ), lam * (Real.exp (-r * t) * spectralDensity γ α lam r))
        ≤ ∫ r in Set.Ioi (0 : ℝ), K₁ * (r ^ ((1 - α) - 1) * Real.exp (-(t * r))) := by
          refine setIntegral_mono_on (hint_prop.const_mul lam) hrpow_int measurableSet_Ioi
            fun r hr ↦ ?_
          have hr_pos : 0 < r := Set.mem_Ioi.mp hr
          have hrα_pos := Real.rpow_pos_of_pos hr_pos α
          have hden_ge : (lam * γ * r ^ α * Real.sin (α * Real.pi)) ^ 2 ≤
              (-r + lam * γ * r ^ α * Real.cos (α * Real.pi) + lam) ^ 2 +
                (lam * γ * r ^ α * Real.sin (α * Real.pi)) ^ 2 :=
            le_add_of_nonneg_left (sq_nonneg _)
          have hspec_le : lam * spectralDensity γ α lam r ≤ K₁ * r ^ ((1 - α) - 1) := by
            rw [spectralDensity_def]
            calc lam * ((γ / Real.pi) * (lam * r ^ α * Real.sin (α * Real.pi)) / _)
                ≤ lam * ((γ / Real.pi) * (lam * r ^ α * Real.sin (α * Real.pi)) /
                    (lam * γ * r ^ α * Real.sin (α * Real.pi)) ^ 2) :=
                  mul_le_mul_of_nonneg_left
                    (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge) hlam.le
              _ = K₁ * (r ^ α)⁻¹ := by dsimp [K₁]; field_simp
              _ = K₁ * r ^ ((1 - α) - 1) := by rw [← Real.rpow_neg hr_pos.le]; ring_nf
          calc lam * (Real.exp (-r * t) * spectralDensity γ α lam r)
              = (lam * spectralDensity γ α lam r) * Real.exp (-(t * r)) := by
                  rw [show -r * t = -(t * r) by ring]; ring
            _ ≤ (K₁ * r ^ ((1 - α) - 1)) * Real.exp (-(t * r)) :=
                mul_le_mul_of_nonneg_right hspec_le (Real.exp_pos _).le
            _ = _ := by ring
      _ = C₁ * t ^ (α - 1) := by
          rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi h1α ht, one_div,
            Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, show -(1 - α) = α - 1 by ring]
          dsimp [K₁, C₁]; ring
  have hbound_inv : lam * propagator γ α lam t ≤ C₂ * t⁻¹ := by
    have hint_mul : IntegrableOn (fun r ↦ lam * (Real.exp (-r * t) * spectralDensity γ α lam r))
        (Set.Ioi 0) := (hint_prop.const_mul lam : Integrable _ _)
    rw [propagator_def, ← integral_const_mul, ← Set.Ioc_union_Ioi_eq_Ioi (half_pos hlam).le,
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint_mul.mono_set Set.Ioc_subset_Ioi_self)
        (hint_mul.mono_set (Set.Ioi_subset_Ioi (half_pos hlam).le))]
    let K₂ : ℝ := 2 / (Real.pi * Real.sin (α * Real.pi))
    have hexp_int : IntegrableOn (fun r : ℝ ↦ K₂ * Real.exp (-t * r)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul K₂
    have hlow : (∫ r in Set.Ioc 0 (lam / 2),
          lam * (Real.exp (-r * t) * spectralDensity γ α lam r)) ≤ K₂ * t⁻¹ := by
      calc (∫ r in Set.Ioc 0 (lam / 2), lam * (Real.exp (-r * t) * spectralDensity γ α lam r))
          ≤ ∫ r in Set.Ioc 0 (lam / 2), K₂ * Real.exp (-t * r) := by
            refine setIntegral_mono_on (hint_mul.mono_set Set.Ioc_subset_Ioi_self)
              (hexp_int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun r hr ↦ ?_
            have hrα_pos := Real.rpow_pos_of_pos hr.1 α
            let X := lam - r; let Y := lam * γ * r ^ α
            have hden_id : (-r + lam * γ * r ^ α * Real.cos (α * Real.pi) + lam) ^ 2 +
                (lam * γ * r ^ α * Real.sin (α * Real.pi)) ^ 2 =
                (Y + X * Real.cos (α * Real.pi)) ^ 2 + (X * Real.sin (α * Real.pi)) ^ 2 := by
              have hsc := Real.cos_sq_add_sin_sq (α * Real.pi)
              calc (-r + lam * γ * r ^ α * Real.cos (α * Real.pi) + lam) ^ 2 +
                    (lam * γ * r ^ α * Real.sin (α * Real.pi)) ^ 2
                  = X ^ 2 + 2 * X * Y * Real.cos (α * Real.pi) + Y ^ 2 := by
                      dsimp [X, Y]
                      linear_combination (lam * γ * r ^ α) ^ 2 * hsc
                _ = (Y + X * Real.cos (α * Real.pi)) ^ 2 + (X * Real.sin (α * Real.pi)) ^ 2 := by
                    linear_combination -X ^ 2 * hsc
            have hden_ge : (lam / 2) * Y * Real.sin (α * Real.pi) ^ 2 ≤
                (-r + lam * γ * r ^ α * Real.cos (α * Real.pi) + lam) ^ 2 +
                  (lam * γ * r ^ α * Real.sin (α * Real.pi)) ^ 2 := by
              set D := (-r + lam * γ * r ^ α * Real.cos (α * Real.pi) + lam) ^ 2 +
                (lam * γ * r ^ α * Real.sin (α * Real.pi)) ^ 2
              have hD1 : (Y * Real.sin (α * Real.pi)) ^ 2 ≤ D :=
                le_add_of_nonneg_left (sq_nonneg _)
              have hD2 : (X * Real.sin (α * Real.pi)) ^ 2 ≤ D := by
                rw [hden_id]; exact le_add_of_nonneg_left (sq_nonneg _)
              have ham : 2 * (X * Real.sin (α * Real.pi)) * (Y * Real.sin (α * Real.pi)) ≤
                  (X * Real.sin (α * Real.pi)) ^ 2 + (Y * Real.sin (α * Real.pi)) ^ 2 := by
                nlinarith [sq_nonneg (X * Real.sin (α * Real.pi) - Y * Real.sin (α * Real.pi))]
              have hXY : X * Y * Real.sin (α * Real.pi) ^ 2 ≤ D := by nlinarith
              have hX : lam / 2 ≤ X := by dsimp [X]; linarith [hr.2]
              have hY : 0 < Y := by dsimp [Y]; positivity
              calc (lam / 2) * Y * Real.sin (α * Real.pi) ^ 2
                  ≤ X * Y * Real.sin (α * Real.pi) ^ 2 := by gcongr
                _ ≤ D := hXY
            have hspec_le : lam * spectralDensity γ α lam r ≤ K₂ := by
              have hY : 0 < Y := by dsimp [Y]; positivity
              rw [spectralDensity_def]
              calc lam * ((γ / Real.pi) * (lam * r ^ α * Real.sin (α * Real.pi)) / _)
                  ≤ lam * ((γ / Real.pi) * (lam * r ^ α * Real.sin (α * Real.pi)) /
                      ((lam / 2) * Y * Real.sin (α * Real.pi) ^ 2)) :=
                    mul_le_mul_of_nonneg_left
                      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge) hlam.le
                _ = K₂ := by dsimp [Y, K₂]; field_simp
            rw [show lam * (Real.exp (-r * t) * spectralDensity γ α lam r) =
                (lam * spectralDensity γ α lam r) * Real.exp (-t * r) by
                rw [show -r * t = -t * r by ring]; ring]
            exact mul_le_mul_of_nonneg_right hspec_le (Real.exp_pos _).le
        _ ≤ ∫ r in Set.Ioi (0 : ℝ), K₂ * Real.exp (-t * r) := by
            refine setIntegral_mono_set hexp_int ?_ (Eventually.of_forall Set.Ioc_subset_Ioi_self)
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with _ _
            exact mul_nonneg (by dsimp [K₂]; positivity) (Real.exp_pos _).le
        _ = K₂ * t⁻¹ := by
            rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
            simp only [mul_zero, Real.exp_zero]; field_simp
    have hhigh : (∫ r in Set.Ioi (lam / 2),
          lam * (Real.exp (-r * t) * spectralDensity γ α lam r)) ≤ 2 * t⁻¹ := by
      have hint0 := integrableOn_spectralDensity' hγ hα hlam
      have hint0_mul : IntegrableOn (fun r ↦ (2 * t⁻¹) * spectralDensity γ α lam r) (Set.Ioi 0) :=
        (hint0.const_mul (2 * t⁻¹) : Integrable _ _)
      calc (∫ r in Set.Ioi (lam / 2), lam * (Real.exp (-r * t) * spectralDensity γ α lam r))
          ≤ ∫ r in Set.Ioi (lam / 2), (2 * t⁻¹) * spectralDensity γ α lam r := by
            refine setIntegral_mono_on (hint_mul.mono_set (Set.Ioi_subset_Ioi (half_pos hlam).le))
              (hint0_mul.mono_set (Set.Ioi_subset_Ioi (half_pos hlam).le))
              measurableSet_Ioi fun r hr ↦ ?_
            have hr_gt : lam / 2 < r := Set.mem_Ioi.mp hr
            have h1 := mul_le_mul_of_nonneg_right (by linarith : lam ≤ 2 * r)
              (Real.exp_pos (-r * t)).le
            have h2 := (mul_exp_neg_mul_le_inv' (r := r) ht).trans_eq (one_div t)
            rw [show lam * (Real.exp (-r * t) * spectralDensity γ α lam r) =
                (lam * Real.exp (-r * t)) * spectralDensity γ α lam r by ring]
            exact mul_le_mul_of_nonneg_right (h1.trans (by linarith))
              (spectralDensity_nonneg hγ hα hlam ((half_pos hlam).trans hr_gt).le)
        _ ≤ ∫ r in Set.Ioi (0 : ℝ), (2 * t⁻¹) * spectralDensity γ α lam r := by
            refine setIntegral_mono_set hint0_mul ?_
              (Eventually.of_forall (Set.Ioi_subset_Ioi (half_pos hlam).le))
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
            exact mul_nonneg (by positivity) (spectralDensity_nonneg hγ hα hlam hr.le)
        _ = 2 * t⁻¹ := by
            rw [integral_const_mul, integral_spectralDensity_eq_one hγ hα hlam, mul_one]
    dsimp [C₂, K₂] at hlow ⊢; linarith
  rw [show propagatorDecayConst γ α = C₁ + C₂ by
    rw [propagatorDecayConst_def]; dsimp [C₁, C₂]; ring]
  rcases le_total t⁻¹ (t ^ (α - 1)) with hle | hle
  · rw [min_eq_left hle]; nlinarith [inv_pos.mpr ht]
  · rw [min_eq_right hle]; nlinarith [Real.rpow_pos_of_pos ht (α - 1)]

/-- Existential form of the mode propagator decay bound: for $\gamma > 0$ and $\alpha \in (0, 1)$,
there exists $C > 0$ such that $\lambda B_\alpha(\lambda, t) < C \min(t^{-1}, t^{\alpha - 1})$ for
all $\lambda > 0$ and $t > 0$. -/
theorem exists_mul_propagator_lt_min {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) :
    ∃ C > 0, ∀ lam > 0, ∀ t > 0, lam * propagator γ α lam t < C * min t⁻¹ (t ^ (α - 1)) :=
  ⟨propagatorDecayConst γ α, propagatorDecayConst_pos hγ hα,
    fun _ hlam _ ht ↦ mul_propagator_lt_min hγ hα hlam ht⟩

/-- Time-integral bound $\int_{(0, T)} B_\alpha(\lambda, t)\,\mathrm{d}t \le \frac{1}{\lambda}$ for
$\gamma > 0$, $\alpha \in (0, 1)$, $\lambda > 0$, and $T > 0$. -/
theorem setIntegral_propagator_le_inv {γ α lam T : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam : 0 < lam) (hT : 0 < T) :
    (∫ t in Set.Ioo 0 T, propagator γ α lam t) ≤ 1 / lam := by
  have hv := volterra_propagator hγ hα hlam hT.le
  have hB := propagator_pos hγ hα hlam hT.le
  have hrl : 0 ≤ riemannLiouvilleIntegral (1 - α) 0 (propagator γ α lam) T :=
    riemannLiouvilleIntegral_nonneg (sub_pos.mpr hα.2) fun τ (hτ : τ ∈ Set.Ioo 0 T) ↦
      (propagator_pos hγ hα hlam hτ.1.le).le
  have hlg : 0 ≤ lam * γ * riemannLiouvilleIntegral (1 - α) 0 (propagator γ α lam) T := by
    positivity
  rw [le_div_iff₀ hlam]; linarith

/-- Interval-integral bound $\int_0^T B_\alpha(\lambda, t)\,\mathrm{d}t \le \frac{1}{\lambda}$ for
$\gamma > 0$, $\alpha \in (0, 1)$, $\lambda > 0$, and $T > 0$. -/
theorem integral_propagator_le_inv {γ α lam T : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam : 0 < lam) (hT : 0 < T) :
    (∫ t in (0 : ℝ)..T, propagator γ α lam t) ≤ 1 / lam := by
  rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_propagator_le_inv hγ hα hlam hT

/-! ### Endpoint boundary-layer bounds at $\gamma = 1, \lambda = 1$ -/

private lemma integral_exp_neg_mul_spectralDensity_Ioi_le {γ α lam t₀ c : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) (ht₀ : 0 < t₀) (hc : 0 ≤ c) :
    (∫ r in Set.Ioi c, Real.exp (-r * t₀) * spectralDensity γ α lam r) ≤ Real.exp (-c * t₀) := by
  have hint := integrableOn_exp_neg_mul_spectralDensity hγ hα hlam ht₀.le
  have hint0 := integrableOn_spectralDensity' hγ hα hlam
  have hint0_mul : IntegrableOn (fun r ↦ Real.exp (-c * t₀) * spectralDensity γ α lam r)
      (Set.Ioi 0) := (hint0.const_mul _ : Integrable _ _)
  calc (∫ r in Set.Ioi c, Real.exp (-r * t₀) * spectralDensity γ α lam r)
      ≤ ∫ r in Set.Ioi c, Real.exp (-c * t₀) * spectralDensity γ α lam r := by
        refine setIntegral_mono_on (hint.mono_set (Set.Ioi_subset_Ioi hc))
          (hint0_mul.mono_set (Set.Ioi_subset_Ioi hc))
          measurableSet_Ioi fun r hr ↦
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [Set.mem_Ioi.mp hr]))
            (spectralDensity_nonneg hγ hα hlam (hc.trans (Set.mem_Ioi.mp hr).le))
    _ ≤ ∫ r in Set.Ioi (0 : ℝ), Real.exp (-c * t₀) * spectralDensity γ α lam r := by
        refine setIntegral_mono_set hint0_mul ?_ (Eventually.of_forall (Set.Ioi_subset_Ioi hc))
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        exact mul_nonneg (Real.exp_pos _).le (spectralDensity_nonneg hγ hα hlam hr.le)
    _ = Real.exp (-c * t₀) := by
        rw [integral_const_mul, integral_spectralDensity_eq_one hγ hα hlam, mul_one]

/-- Upper bound near $\alpha = 0$: for $\alpha \in (0, 1 / 3]$ and $t_0 > 0$,
$B_\alpha(1, t_0) \le 4 \alpha + e^{-t_0}$ at $\gamma = 1$. -/
theorem propagator_one_one_le_near_zero {α t₀ : ℝ} (hα : α ∈ Set.Ioc 0 (1 / 3)) (ht₀ : 0 < t₀) :
    propagator 1 α 1 t₀ ≤ 4 * α + Real.exp (-t₀) := by
  have hα_Ioo : α ∈ Set.Ioo 0 1 := ⟨hα.1, hα.2.trans_lt (by norm_num)⟩
  have hint := integrableOn_exp_neg_mul_spectralDensity one_pos hα_Ioo one_pos ht₀.le
  rw [propagator_def, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
  refine add_le_add ?_ (by simpa only [neg_mul, one_mul] using
    integral_exp_neg_mul_spectralDensity_Ioi_le one_pos hα_Ioo one_pos ht₀ zero_le_one)
  calc (∫ r in Set.Ioc (0 : ℝ) 1, Real.exp (-r * t₀) * spectralDensity 1 α 1 r)
      ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, (4 * α) := by
        refine setIntegral_mono_on (hint.mono_set Set.Ioc_subset_Ioi_self)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun r hr ↦ ?_
        have hcos : 1 / 2 ≤ Real.cos (α * Real.pi) := by
          rw [← Real.cos_pi_div_three]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hα.1.le Real.pi_pos.le)
            (by linarith [Real.pi_pos]) (by nlinarith [hα.2, Real.pi_pos])
        have hrα_ge : r ≤ r ^ α := (Real.rpow_one r).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 hα_Ioo.2.le)
        have hrα_le : r ^ α ≤ 1 := Real.rpow_le_one hr.1.le hr.2 hα.1.le
        have hsin := sin_pi_pos' hα_Ioo
        have hden : 1 / 4 ≤ (-r + 1 * 1 * r ^ α * Real.cos (α * Real.pi) + 1) ^ 2 +
            (1 * 1 * r ^ α * Real.sin (α * Real.pi)) ^ 2 := by
          have : 1 / 2 ≤ -r + 1 * 1 * r ^ α * Real.cos (α * Real.pi) + 1 := by
            have := mul_le_mul_of_nonneg_right hcos (Real.rpow_nonneg hr.1.le α); nlinarith
          have := sq_le_sq' (by linarith) this
          nlinarith [sq_nonneg (1 * 1 * r ^ α * Real.sin (α * Real.pi))]
        have hnum : (1 / Real.pi) * (1 * r ^ α * Real.sin (α * Real.pi)) ≤ α := by
          have hsl := Real.sin_le (mul_nonneg hα.1.le Real.pi_pos.le)
          calc _ ≤ (1 / Real.pi) * (1 * (α * Real.pi)) := mul_le_mul_of_nonneg_left
                (by simpa using mul_le_mul hrα_le hsl hsin.le zero_le_one) (by positivity)
            _ = α := by field_simp [Real.pi_ne_zero]
        have hspec : spectralDensity 1 α 1 r ≤ 4 * α := by
          rw [spectralDensity_def]
          have hnum_nn : 0 ≤ (1 / Real.pi) * (1 * r ^ α * Real.sin (α * Real.pi)) := by
            have := Real.rpow_nonneg hr.1.le α; positivity
          calc _ ≤ α / (1 / 4) := (div_le_div_of_nonneg_left hnum_nn (by positivity) hden).trans
                (div_le_div_of_nonneg_right hnum (by positivity))
            _ = 4 * α := by ring
        exact (mul_le_of_le_one_left (spectralDensity_nonneg one_pos hα_Ioo one_pos hr.1.le)
          (Real.exp_le_one_iff.mpr (by nlinarith [hr.1]))).trans hspec
    _ = 4 * α := by simp [Real.volume_real_Ioc_of_le zero_le_one]

/-- Upper bound near $\alpha = 1$: for $\alpha \in [2 / 3, 1)$ and $t_0 > 0$,
$B_\alpha(1, t_0) \le 16 \pi (1 - \alpha) + e^{-t_0 / 4}$ at $\gamma = 1$. -/
theorem propagator_one_one_le_near_one {α t₀ : ℝ} (hα : α ∈ Set.Ico (2 / 3) 1) (ht₀ : 0 < t₀) :
    propagator 1 α 1 t₀ ≤ 16 * Real.pi * (1 - α) + Real.exp (-t₀ / 4) := by
  have hα_Ioo : α ∈ Set.Ioo 0 1 := ⟨(by norm_num : (0 : ℝ) < 2 / 3).trans_le hα.1, hα.2⟩
  have hint := integrableOn_exp_neg_mul_spectralDensity one_pos hα_Ioo one_pos ht₀.le
  have hq : (0 : ℝ) ≤ 1 / 4 := by norm_num
  rw [propagator_def, ← Set.Ioc_union_Ioi_eq_Ioi hq,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hq))]
  refine add_le_add ?_ (by simpa only [show -(1 / 4 : ℝ) * t₀ = -t₀ / 4 by ring] using
    integral_exp_neg_mul_spectralDensity_Ioi_le one_pos hα_Ioo one_pos ht₀ hq)
  calc (∫ r in Set.Ioc (0 : ℝ) (1 / 4), Real.exp (-r * t₀) * spectralDensity 1 α 1 r)
      ≤ ∫ _ in Set.Ioc (0 : ℝ) (1 / 4), (16 * (1 - α)) := by
        refine setIntegral_mono_on (hint.mono_set Set.Ioc_subset_Ioi_self)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun r hr ↦ ?_
        have hrα_le : r ^ α ≤ 1 / 2 := by
          calc r ^ α ≤ (1 / 4 : ℝ) ^ α := Real.rpow_le_rpow hr.1.le hr.2 hα_Ioo.1.le
            _ ≤ (1 / 4 : ℝ) ^ (2 / 3 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) hα.1
            _ = ((1 / 2 : ℝ) ^ (2 : ℝ)) ^ (2 / 3 : ℝ) := by norm_num
            _ = (1 / 2 : ℝ) ^ (4 / 3 : ℝ) := by rw [← Real.rpow_mul (by positivity)]; norm_num
            _ ≤ (1 / 2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) (by norm_num)
            _ = 1 / 2 := Real.rpow_one _
        have hden : 1 / 16 ≤ (-r + 1 * 1 * r ^ α * Real.cos (α * Real.pi) + 1) ^ 2 +
            (1 * 1 * r ^ α * Real.sin (α * Real.pi)) ^ 2 := by
          have hrα_nn := Real.rpow_nonneg hr.1.le α
          have hcos := Real.neg_one_le_cos (α * Real.pi)
          have hshift : 1 / 4 ≤ -r + 1 * 1 * r ^ α * Real.cos (α * Real.pi) + 1 := by
            nlinarith [hr.2]
          have := sq_le_sq' (by linarith) hshift
          nlinarith [sq_nonneg (1 * 1 * r ^ α * Real.sin (α * Real.pi))]
        have hsin := sin_pi_pos' hα_Ioo
        have hsl : Real.sin (α * Real.pi) ≤ (1 - α) * Real.pi := by
          rw [show Real.sin (α * Real.pi) = Real.sin ((1 - α) * Real.pi) by
            rw [show (1 - α) * Real.pi = Real.pi - α * Real.pi by ring, Real.sin_pi_sub]]
          exact Real.sin_le (mul_nonneg (sub_nonneg.mpr hα.2.le) Real.pi_pos.le)
        have hnum : (1 / Real.pi) * (1 * r ^ α * Real.sin (α * Real.pi)) ≤ 1 - α := by
          calc _ ≤ (1 / Real.pi) * (1 * ((1 - α) * Real.pi)) := mul_le_mul_of_nonneg_left
                (by simpa using mul_le_mul (hrα_le.trans (by norm_num)) hsl hsin.le zero_le_one)
                (by positivity)
            _ = 1 - α := by field_simp [Real.pi_ne_zero]
        have hspec : spectralDensity 1 α 1 r ≤ 16 * (1 - α) := by
          rw [spectralDensity_def]
          have hnum_nn : 0 ≤ (1 / Real.pi) * (1 * r ^ α * Real.sin (α * Real.pi)) := by
            have := Real.rpow_nonneg hr.1.le α; positivity
          calc _ ≤ (1 - α) / (1 / 16) := (div_le_div_of_nonneg_left hnum_nn
                (by positivity) hden).trans (div_le_div_of_nonneg_right hnum (by positivity))
            _ = 16 * (1 - α) := by ring
        exact (mul_le_of_le_one_left (spectralDensity_nonneg one_pos hα_Ioo one_pos hr.1.le)
          (Real.exp_le_one_iff.mpr (by nlinarith [hr.1]))).trans hspec
    _ = 4 * (1 - α) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hq]; ring
    _ ≤ 16 * Real.pi * (1 - α) := by nlinarith [sub_pos.mpr hα.2, Real.pi_gt_three]

/-- Large-time lower bound at $\alpha = 1 / 2$: for $t_0 \ge 100$,
$\frac{1}{100} t_0^{-3 / 2} < B_{1 / 2}(1, t_0)$ at $\gamma = 1$. -/
theorem propagator_one_half_one_gt {t₀ : ℝ} (ht₀ : 100 ≤ t₀) :
    (1 / 100) * t₀ ^ (-(3 / 2 : ℝ)) < propagator 1 (1 / 2) 1 t₀ := by
  have ht₀_pos : 0 < t₀ := by linarith
  have hα_Ioo : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hc_val : cutoffConst 1 (1 / 2) 1 = 1 / 64 := by
    rw [cutoffConst_def]; split_ifs with hlt
    · norm_num at hlt
    · rw [show (1 / 4 : ℝ) * (1 + 1 / (1 : ℝ))⁻¹ = 1 / 8 by norm_num,
        show (1 : ℝ) / (1 / 2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have hc_cut := isCutoffConst_cutoffConst (γ := 1) (α₀ := 1 / 2) (α := 1 / 2) (lam₁ := 1)
    one_pos one_pos (by norm_num) le_rfl
  have hexp_neg_one : 8 / 27 ≤ Real.exp (-1) := by
    have h1 : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by
      linarith [Real.add_one_le_exp (-1 / 3 : ℝ)]
    have hcube := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2 / 3) h1 3
    rw [← Real.exp_nat_mul] at hcube; norm_num at hcube ⊢; exact hcube
  have hint_res := integrableOn_exp_neg_mul_rescaledDensity one_pos hα_Ioo one_pos ht₀_pos
  have hsub : Set.Ioc (1 / 4 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) :=
    fun _ hξ ↦ (by norm_num : (0 : ℝ) < 1 / 4).trans hξ.1
  have hint_ge : (1 / 90) * t₀⁻¹ ≤
      ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * rescaledDensity 1 (1 / 2) 1 t₀ ξ := by
    calc (1 / 90) * t₀⁻¹
        = ∫ _ in Set.Ioc (1 / 4 : ℝ) 1, ((8 / 27) * ((1 / 20) * t₀⁻¹)) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]; ring
      _ ≤ ∫ ξ in Set.Ioc (1 / 4 : ℝ) 1, Real.exp (-ξ) * rescaledDensity 1 (1 / 2) 1 t₀ ξ := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            (hint_res.mono_set hsub) measurableSet_Ioc fun ξ hξ ↦ ?_
          have hξ_pos : 0 < ξ := (by norm_num : (0 : ℝ) < 1 / 4).trans hξ.1
          have hξ_cut : ξ ≤ cutoffConst 1 (1 / 2) 1 * t₀ := by rw [hc_val]; linarith [hξ.2]
          have hd_ge := rescaledDensity_ge one_pos hα_Ioo one_pos le_rfl ht₀_pos hc_cut
            hξ_pos.le hξ_cut
          have hsin_half : Real.sin ((1 / 2 : ℝ) * Real.pi) = 1 := by
            rw [show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two]
          have hsqrt_ge : (1 / 2 : ℝ) ≤ ξ ^ (1 / 2 : ℝ) := calc
            (1 / 2 : ℝ) = ((1 / 2 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
                  rw [← Real.rpow_mul (by positivity)]; norm_num
              _ = (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
              _ ≤ ξ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hξ.1.le (by positivity)
          have hpi_fac : 1 / 10 ≤ (4 * 1 * Real.sin ((1 / 2 : ℝ) * Real.pi)) / (10 * Real.pi) := by
            rw [hsin_half, mul_one, mul_one, le_div_iff₀ (by positivity)]
            linarith [Real.pi_lt_four]
          have hd_ge' : (1 / 20) * t₀⁻¹ ≤ rescaledDensity 1 (1 / 2) 1 t₀ ξ := by
            have h1 : (1 / 2) * t₀⁻¹ ≤ ξ ^ (1 / 2 : ℝ) / (1 * t₀ ^ (2 * (1 / 2 : ℝ))) := by
              rw [show t₀ ^ (2 * (1 / 2 : ℝ)) = t₀ by norm_num, one_mul, div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_right hsqrt_ge (inv_nonneg.mpr ht₀_pos.le)
            calc (1 / 20) * t₀⁻¹ = (1 / 10) * ((1 / 2) * t₀⁻¹) := by ring
              _ ≤ _ := (mul_le_mul hpi_fac h1 (by positivity) (by positivity)).trans hd_ge
          exact mul_le_mul (hexp_neg_one.trans (Real.exp_le_exp.mpr (by linarith [hξ.2]))) hd_ge'
            (by positivity) (Real.exp_pos _).le
      _ ≤ ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * rescaledDensity 1 (1 / 2) 1 t₀ ξ := by
          refine setIntegral_mono_set hint_res ?_ (Eventually.of_forall hsub)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
          exact mul_nonneg (Real.exp_pos _).le
            (rescaledDensity_nonneg one_pos hα_Ioo one_pos ht₀_pos hξ.le)
  rw [propagator_eq_rpow_mul_integral one_pos hα_Ioo one_pos ht₀_pos]
  have hrpow_comb : t₀ ^ ((1 / 2 : ℝ) - 1) * t₀⁻¹ = t₀ ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht₀_pos]; norm_num
  have hrpow_32_pos := Real.rpow_pos_of_pos ht₀_pos (-(3 / 2 : ℝ))
  calc (1 / 100) * t₀ ^ (-(3 / 2 : ℝ)) < (1 / 90) * t₀ ^ (-(3 / 2 : ℝ)) := by linarith
    _ = t₀ ^ ((1 / 2 : ℝ) - 1) * ((1 / 90) * t₀⁻¹) := by rw [← hrpow_comb]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hint_ge (Real.rpow_pos_of_pos ht₀_pos _).le

end Papers.arxiv_2303_10669
