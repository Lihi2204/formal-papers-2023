module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaywan Chung, Yong-Jung Kim, Min-Gi Lee,
   "Random walk with heterogeneous sojourn time", arXiv:2302.06275 (v1),
   https://arxiv.org/abs/2302.06275, DOI: https://doi.org/10.1007/s10884-025-10409-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06275.HalfLineBVP
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boundary, Initial, and Interface Flux Limits for Half-Line BVPs

Boundary conditions, initial conditions, explicit spatial derivatives, interface flux-matching
Abel integral equation, and Dirac-delta box approximation for the half-line initial-boundary value
problems (`\eqref{w+}`, `\eqref{w-}`) in Section 5.1 of Jaywan Chung, Yong-Jung Kim, and
Min-Gi Lee, *Random walk with heterogeneous sojourn time*
(`SojournTime_arxiv.tex`, lines 663–729). Proved under standard
Lean axioms.
-/

public noncomputable section

open MeasureTheory Set Filter Topology TauCeti.Real

namespace Papers.arxiv_2302_06275

/-! ### Private Auxiliary Infrastructure -/

private def halfLineHeatSol (c : ℝ) (φ g g' : ℝ → ℝ) (t z : ℝ) : ℝ :=
  (∫ ξ in Ioi (0 : ℝ), φ ξ * (heatKernel1D c t (z - ξ) - heatKernel1D c t (z + ξ))) +
    (∫ η in (0 : ℝ)..t, g' η * erfcKernel1D c (t - η) z) + g 0 * erfcKernel1D c t z

private theorem halfLineSolPos_eq_halfLineHeatSol {f g g' : ℝ → ℝ} {t y : ℝ} :
    halfLineSolPos f g g' t y =
      halfLineHeatSol (1 / 2) (fun ξ ↦ (1 / 2) * f ξ) g g' t y := by
  rw [halfLineSolPos_def, halfLineHeatSol, ← MeasureTheory.integral_const_mul]
  have h1 : 4 * (1 / 2 : ℝ) * t = 2 * t := by ring
  have h3 : ∀ η, 4 * (1 / 2 : ℝ) * (t - η) = 2 * (t - η) := fun η ↦ by ring
  simp only [erfcKernel1D_def, h1, h3]
  refine congrArg (fun I : ℝ ↦ I + _ + _) (setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_)
  rw [heatKernel1D_def, heatKernel1D_def, h1, show 4 * Real.pi * (1 / 2 : ℝ) * t = 2 * Real.pi * t
    by ring, show -((y - ξ) ^ 2) = -((ξ - y) ^ 2) by ring,
    show -((y + ξ) ^ 2) = -((ξ + y) ^ 2) by ring]; ring

private theorem halfLineSolNeg_eq_halfLineHeatSol {f g g' : ℝ → ℝ} {t y : ℝ} :
    halfLineSolNeg f g g' t y = halfLineHeatSol 1 (fun ξ ↦ f (-ξ)) g g' t (-y) := by
  rw [halfLineSolNeg_def, halfLineHeatSol]
  have hsq : ∀ u : ℝ, Real.sqrt (4 * 1 * u) = 2 * Real.sqrt u := fun u ↦ by
    rw [show 4 * 1 * u = 2 ^ 2 * u by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hsq0 : Real.sqrt (4 * Real.pi * 1 * t) = 2 * Real.sqrt (Real.pi * t) := by
    rw [show 4 * Real.pi * 1 * t = 2 ^ 2 * (Real.pi * t) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  simp only [erfcKernel1D_def, hsq]
  refine congrArg (fun I : ℝ ↦ I + _ + _) ?_
  rw [← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
  rw [heatKernel1D_def, heatKernel1D_def, hsq0, show 4 * (1 : ℝ) * t = 4 * t by ring,
    show -((-y - ξ) ^ 2) = -((ξ + y) ^ 2) by ring,
    show -((-y + ξ) ^ 2) = -((ξ - y) ^ 2) by ring]; ring

private theorem exists_pos_support_bound {φ : ℝ → ℝ} (hφ_supp : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ ∀ ξ : ℝ, R < ξ → φ ξ = 0 := by
  obtain ⟨R₀, hR₀⟩ := hφ_supp.isCompact.bddAbove
  refine ⟨max 1 (R₀ + 1), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun ξ hξ ↦ ?_⟩
  by_contra hne; linarith [hR₀ (subset_tsupport φ hne), le_max_right (1 : ℝ) (R₀ + 1)]

private theorem setIntegral_Ioi_eq_Ioc_of_zero_gt {φ : ℝ → ℝ} {R : ℝ}
    (hR : ∀ ξ : ℝ, R < ξ → φ ξ = 0) (K : ℝ → ℝ) :
    (∫ ξ in Ioi (0 : ℝ), φ ξ * K ξ) = ∫ ξ in Ioc (0 : ℝ) R, φ ξ * K ξ := by
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    fun ξ ⟨hξ0, hξR⟩ ↦ ?_
  rw [mem_Ioc, not_and_or] at hξR
  rw [hR ξ (hξR.elim (fun h ↦ absurd (mem_Ioi.mp hξ0) h) lt_of_not_ge), zero_mul]

private theorem exists_global_bound_of_compactSupport {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : ℝ, |φ ξ| ≤ M := by
  obtain ⟨M, hM⟩ := hφ_supp.isCompact.exists_bound_of_continuousOn hφ_cont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun ξ ↦ ?_⟩
  by_cases hmem : ξ ∈ tsupport φ
  · exact (Real.norm_eq_abs (φ ξ) ▸ hM ξ hmem).trans (le_max_left _ _)
  · simp [show φ ξ = 0 by by_contra hne; exact hmem (subset_tsupport φ hne)]

private theorem exp_neg_sq_div_le_one {x a : ℝ} (ha : 0 < a) : Real.exp (-(x ^ 2) / a) ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) ha.le)

private theorem heatKernel1D_nonneg {c t r : ℝ} : 0 ≤ heatKernel1D c t r := by
  rw [heatKernel1D_def]; positivity

private theorem heatKernel1D_le_inv_sqrt {c t r : ℝ} (hc : 0 < c) (ht : 0 < t) :
    heatKernel1D c t r ≤ 1 / Real.sqrt (4 * Real.pi * c * t) := by
  rw [heatKernel1D_def]
  simpa using mul_le_mul_of_nonneg_left
    (exp_neg_sq_div_le_one (x := r) (a := 4 * c * t) (by positivity))
    (by positivity : 0 ≤ 1 / Real.sqrt (4 * Real.pi * c * t))

private theorem measurable_erfcKernel1D_sub {c t z : ℝ} :
    Measurable (fun η ↦ erfcKernel1D c (t - η) z) := by
  simp only [erfcKernel1D_def]
  exact continuous_erfc.measurable.comp (measurable_const.div (Real.continuous_sqrt.measurable.comp
    (measurable_const.mul (measurable_const.sub measurable_id))))

private theorem norm_erfcKernel1D_le_two {c s z : ℝ} : ‖erfcKernel1D c s z‖ ≤ 2 := by
  rw [Real.norm_eq_abs, erfcKernel1D_def, abs_of_pos (erfc_pos _)]; exact (erfc_lt_two _).le

private theorem integrableOn_inv_sqrt_sub {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun η ↦ 1 / Real.sqrt (t - η)) (Ioc (0 : ℝ) t) volume := by
  have hcomp : IntervalIntegrable (fun η : ℝ ↦ (t - η) ^ (-(1 / 2 : ℝ))) volume 0 t := by
    simpa [sub_self, sub_zero] using
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (by norm_num)).comp_sub_left
        t).symm
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp hcomp).congr_fun
    (fun η hη ↦ ?_) measurableSet_Ioc
  dsimp only
  by_cases hηt : η = t
  · subst hηt; simp
  · rw [Real.rpow_neg (sub_pos.mpr (lt_of_le_of_ne hη.2 hηt)).le, ← Real.sqrt_eq_rpow, one_div]

private theorem ae_mem_Ioo_of_Ioc {t : ℝ} :
    ∀ᵐ η ∂(volume.restrict (Ioc (0 : ℝ) t)), η ∈ Ioo (0 : ℝ) t := by
  have hne : ∀ᵐ η ∂(volume.restrict (Ioc (0 : ℝ) t)), η ≠ t := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_iff.mpr (by simp : volume {η : ℝ | ¬η ≠ t} = 0)] with η hη _ using hη
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with η hη hne'
  exact ⟨hη.1, lt_of_le_of_ne hη.2 hne'⟩

private theorem tendsto_erfcKernel1D_zero {c s : ℝ} :
    Tendsto (fun z ↦ erfcKernel1D c s z) (𝓝[>] 0) (𝓝 1) := by
  have harg : Tendsto (fun z : ℝ ↦ z / Real.sqrt (4 * c * s)) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_div] using (((continuous_id (X := ℝ)).div_const _).tendsto 0).mono_left
      nhdsWithin_le_nhds
  simp only [erfcKernel1D_def]; rw [← erfc_zero]; exact (continuous_erfc.tendsto 0).comp harg

/-! ### Section 1: Dirichlet Boundary Conditions (`y → 0⁺` and `y → 0⁻`) -/

private theorem tendsto_halfLineHeatSol_boundary {c : ℝ} {φ g g' : ℝ → ℝ} (hc : 0 < c)
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) {t : ℝ} (ht : 0 < t)
    (hg_deriv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt g (g' s) s) (hg'_cont : Continuous g') :
    Tendsto (fun z ↦ halfLineHeatSol c φ g g' t z) (𝓝[>] 0) (𝓝 (g t)) := by
  obtain ⟨R, _, hR⟩ := exists_pos_support_bound hφ_supp
  obtain ⟨Mφ, hMφ_nn, hMφ⟩ := exists_global_bound_of_compactSupport hφ_cont hφ_supp
  have hterm1 : Tendsto (fun z ↦
      ∫ ξ in Ioi (0 : ℝ), φ ξ * (heatKernel1D c t (z - ξ) - heatKernel1D c t (z + ξ)))
      (𝓝[>] 0) (𝓝 0) := by
    simp_rw [setIntegral_Ioi_eq_Ioc_of_zero_gt hR]
    simpa using tendsto_integral_filter_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
      (fun _ ↦ Mφ * (2 / Real.sqrt (4 * Real.pi * c * t)))
      (Filter.Eventually.of_forall fun z ↦
        (by simp only [heatKernel1D_def]; fun_prop : Continuous _).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z ↦ Filter.Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hk1 := heatKernel1D_le_inv_sqrt (r := z - ξ) hc ht
        have hk2 := heatKernel1D_le_inv_sqrt (r := z + ξ) hc ht
        have h2 : 2 / Real.sqrt (4 * Real.pi * c * t) =
            1 / Real.sqrt (4 * Real.pi * c * t) + 1 / Real.sqrt (4 * Real.pi * c * t) := by ring
        refine mul_le_mul (hMφ ξ) ?_ (abs_nonneg _) hMφ_nn
        rw [abs_le, h2]
        exact ⟨by linarith [heatKernel1D_nonneg (c := c) (t := t) (r := z - ξ)],
          by linarith [heatKernel1D_nonneg (c := c) (t := t) (r := z + ξ)]⟩)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (Filter.Eventually.of_forall fun ξ ↦ by
        have hcont : Continuous (fun z ↦
            φ ξ * (heatKernel1D c t (z - ξ) - heatKernel1D c t (z + ξ))) := by
          simp only [heatKernel1D_def]; fun_prop
        have htend := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        have h0 : φ ξ * (heatKernel1D c t (0 - ξ) - heatKernel1D c t (0 + ξ)) = 0 := by
          simp only [heatKernel1D_def, zero_sub, zero_add, neg_sq, sub_self, mul_zero]
        rwa [h0] at htend)
  have hterm2 : Tendsto (fun z ↦ ∫ η in (0 : ℝ)..t, g' η * erfcKernel1D c (t - η) z)
      (𝓝[>] 0) (𝓝 (g t - g 0)) := by
    have hftc : (∫ η in Ioc (0 : ℝ) t, g' η) = g t - g 0 := by
      rw [← intervalIntegral.integral_of_le ht.le]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hg_deriv s (by rwa [uIcc_of_le ht.le] at hs))
        (hg'_cont.intervalIntegrable 0 t)
    rw [← hftc]; simp_rw [intervalIntegral.integral_of_le ht.le]
    refine tendsto_integral_filter_of_dominated_convergence (fun η ↦ ‖g' η‖ * 2)
      (Filter.Eventually.of_forall fun z ↦
        (hg'_cont.measurable.mul measurable_erfcKernel1D_sub).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z ↦ Filter.Eventually.of_forall fun η ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left norm_erfcKernel1D_le_two (norm_nonneg _))
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
        (hg'_cont.intervalIntegrable 0 t)).norm.mul_const 2) ?_
    filter_upwards [ae_mem_Ioo_of_Ioc (t := t)] with η _
    simpa using (tendsto_erfcKernel1D_zero (c := c) (s := t - η)).const_mul (g' η)
  have hterm3 : Tendsto (fun z ↦ g 0 * erfcKernel1D c t z) (𝓝[>] 0) (𝓝 (g 0)) := by
    simpa using (tendsto_erfcKernel1D_zero (c := c) (s := t)).const_mul (g 0)
  simpa [halfLineHeatSol] using (hterm1.add hterm2).add hterm3

/-- Dirichlet boundary condition as `y → 0⁺` for the positive half-line solution `\eqref{w+}`. -/
theorem tendsto_halfLineSolPos_boundary {f g g' : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) {t : ℝ} (ht : 0 < t)
    (hg_deriv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt g (g' s) s) (hg'_cont : Continuous g') :
    Tendsto (fun y ↦ halfLineSolPos f g g' t y) (𝓝[>] 0) (𝓝 (g t)) := by
  simp_rw [halfLineSolPos_eq_halfLineHeatSol]
  exact tendsto_halfLineHeatSol_boundary (by norm_num) (continuous_const.mul hf_cont)
    (hf_supp.comp_left (mul_zero _)) ht hg_deriv hg'_cont

/-- Dirichlet boundary condition as `y → 0⁻` for the negative half-line solution `\eqref{w-}`. -/
theorem tendsto_halfLineSolNeg_boundary {f g g' : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) {t : ℝ} (ht : 0 < t)
    (hg_deriv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt g (g' s) s) (hg'_cont : Continuous g') :
    Tendsto (fun y ↦ halfLineSolNeg f g g' t y) (𝓝[<] 0) (𝓝 (g t)) := by
  have hφ_cont : Continuous (fun ξ ↦ f (-ξ)) := hf_cont.comp continuous_neg
  have hφ_supp : HasCompactSupport (fun ξ ↦ f (-ξ)) := by
    simpa [Function.comp_def] using hf_supp.comp_homeomorph (Homeomorph.neg ℝ)
  have hneg : Tendsto (fun y : ℝ ↦ -y) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((continuous_neg (G := ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds,
       Filter.Eventually.mono self_mem_nhdsWithin fun _ hy ↦ neg_pos.mpr hy⟩
  simpa [Function.comp_def, ← halfLineSolNeg_eq_halfLineHeatSol] using
    (tendsto_halfLineHeatSol_boundary zero_lt_one hφ_cont hφ_supp ht hg_deriv hg'_cont).comp hneg

/-! ### Section 2: Initial Conditions (`t → 0⁺`) -/

private theorem tendsto_heatKernel1D_zero_of_pos {c z : ℝ} (hc : 0 < c) (hz : 0 < z) :
    Tendsto (fun t ↦ heatKernel1D c t z) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by
    simpa using ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul
      (2 * Real.sqrt (c / Real.pi) / z ^ 2))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  rw [Real.norm_eq_abs, abs_of_nonneg heatKernel1D_nonneg, heatKernel1D_def]
  have hexp : Real.exp (-z ^ 2 / (4 * c * t)) ≤ 4 * c * t / z ^ 2 := by
    calc Real.exp (-z ^ 2 / (4 * c * t)) = (Real.exp (z ^ 2 / (4 * c * t)))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
      _ ≤ (z ^ 2 / (4 * c * t))⁻¹ := inv_anti₀ (by positivity)
          (by linarith [Real.add_one_le_exp (z ^ 2 / (4 * c * t))])
      _ = 4 * c * t / z ^ 2 := by field_simp [hc.ne', ht0.ne', hz.ne']
  calc (1 / Real.sqrt (4 * Real.pi * c * t)) * Real.exp (-z ^ 2 / (4 * c * t))
      ≤ (1 / Real.sqrt (4 * Real.pi * c * t)) * (4 * c * t / z ^ 2) := by gcongr
    _ = (2 * Real.sqrt (c / Real.pi) / z ^ 2) * Real.sqrt t := by
      rw [show 4 * Real.pi * c * t = ((2 ^ 2 * Real.pi) * c) * t by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), Real.sqrt_div hc.le]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hc).ne',
        (Real.sqrt_pos.mpr ht0).ne', hz.ne']
      nlinarith [Real.sq_sqrt hc.le, Real.sq_sqrt ht0.le]

private theorem tendsto_halfLineHeatSol_initial {c : ℝ} {φ g g' : ℝ → ℝ} (hc : 0 < c)
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) (hg'_cont : Continuous g')
    {z : ℝ} (hz : 0 < z) :
    Tendsto (fun t ↦ halfLineHeatSol c φ g g' t z) (𝓝[>] 0) (𝓝 (φ z)) := by
  obtain ⟨R, hR_pos, hR⟩ := exists_pos_support_bound hφ_supp
  obtain ⟨Mφ, hMφ_nn, hMφ⟩ := exists_global_bound_of_compactSupport hφ_cont hφ_supp
  have hdirect : Tendsto (fun t ↦ ∫ ξ in Ioi (0 : ℝ), φ ξ * heatKernel1D c t (z - ξ))
      (𝓝[>] 0) (𝓝 (φ z)) := by
    have hsub_eq : ∀ t > (0 : ℝ),
        (∫ ξ in Ioi (0 : ℝ), φ ξ * heatKernel1D c t (z - ξ)) = (1 / Real.sqrt Real.pi) *
          ∫ u : ℝ, (Ioi (0 : ℝ)).indicator φ (Real.sqrt (4 * c * t) * u + z) *
            Real.exp (-u ^ 2) := fun t ht ↦ by
      let σ : ℝ := Real.sqrt (4 * c * t)
      have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
      rw [← integral_indicator measurableSet_Ioi]
      let F : ℝ → ℝ := fun ξ ↦ (Ioi (0 : ℝ)).indicator φ ξ * heatKernel1D c t (z - ξ)
      have hind : (fun ξ ↦ (Ioi (0 : ℝ)).indicator (fun ξ ↦ φ ξ * heatKernel1D c t (z - ξ)) ξ) =
          F := funext fun ξ ↦ by
        dsimp only [F]
        by_cases h : ξ ∈ Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
      have hmul := MeasureTheory.Measure.integral_comp_mul_left (fun ξ ↦ F (ξ + z)) σ
      rw [abs_of_pos (inv_pos.mpr hσ_pos), smul_eq_mul] at hmul
      have h1 : (∫ ξ : ℝ, F ξ) = σ * ∫ u : ℝ, F (σ * u + z) := by
        rw [← MeasureTheory.integral_add_right_eq_self F z,
          show (∫ u : ℝ, F (σ * u + z)) = σ⁻¹ * ∫ ξ : ℝ, F (ξ + z) from hmul]
        field_simp [hσ_pos.ne']
      rw [hind, h1, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only [F]; rw [heatKernel1D_def]
      have hsq : Real.sqrt (4 * Real.pi * c * t) = Real.sqrt Real.pi * σ := by
        dsimp [σ]; rw [show 4 * Real.pi * c * t = Real.pi * (4 * c * t) by ring,
          Real.sqrt_mul Real.pi_pos.le]
      have hexp : -((z - (σ * u + z)) ^ 2) / (4 * c * t) = -u ^ 2 := by
        rw [show -((z - (σ * u + z)) ^ 2) = -(σ ^ 2 * u ^ 2) by ring,
          Real.sq_sqrt (by positivity : 0 ≤ 4 * c * t)]; field_simp [hc.ne', ht.ne']
      have hmul_c : σ * (1 / (Real.sqrt Real.pi * σ)) = 1 / Real.sqrt Real.pi := by
        field_simp [hσ_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
      rw [hsq, hexp]
      calc σ * ((Ioi (0 : ℝ)).indicator φ (σ * u + z) *
              (1 / (Real.sqrt Real.pi * σ) * Real.exp (-u ^ 2)))
          = (σ * (1 / (Real.sqrt Real.pi * σ))) *
              ((Ioi (0 : ℝ)).indicator φ (σ * u + z) * Real.exp (-u ^ 2)) := by ring
        _ = 1 / Real.sqrt Real.pi *
              ((Ioi (0 : ℝ)).indicator φ (σ * u + z) * Real.exp (-u ^ 2)) := by rw [hmul_c]
    have hlim_int : Tendsto (fun t ↦
        ∫ u : ℝ, (Ioi (0 : ℝ)).indicator φ (Real.sqrt (4 * c * t) * u + z) * Real.exp (-u ^ 2))
        (𝓝[>] 0) (𝓝 (∫ u : ℝ, φ z * Real.exp (-u ^ 2))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ Mφ * Real.exp (-u ^ 2))
        (Filter.Eventually.of_forall fun t ↦
          (((hφ_cont.measurable.indicator measurableSet_Ioi).comp
            ((measurable_const.mul measurable_id).add measurable_const)).mul
            (Real.continuous_exp.measurable.comp
              (measurable_id.pow_const 2).neg)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t ↦ Filter.Eventually.of_forall fun u ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          by_cases h : Real.sqrt (4 * c * t) * u + z ∈ Ioi (0 : ℝ) <;>
            simp [indicator, h, hMφ, hMφ_nn])
        (by simpa using (integrable_exp_neg_mul_sq zero_lt_one).const_mul Mφ)
        (Filter.Eventually.of_forall fun u ↦ by
          have harg : Tendsto (fun t : ℝ ↦ Real.sqrt (4 * c * t) * u + z) (𝓝[>] 0) (𝓝 z) := by
            simpa using ((by fun_prop : Continuous fun t : ℝ ↦
              Real.sqrt (4 * c * t) * u + z).tendsto 0).mono_left nhdsWithin_le_nhds
          refine (((hφ_cont.tendsto z).comp harg).congr' ?_).mul_const (Real.exp (-u ^ 2))
          exact Filter.Eventually.mono (harg (Ioi_mem_nhds hz)) fun _ ht ↦
            (Set.indicator_of_mem (mem_preimage.mp ht) φ).symm)
    have hval : (1 / Real.sqrt Real.pi) * (∫ u : ℝ, φ z * Real.exp (-u ^ 2)) = φ z := by
      rw [integral_const_mul, show (∫ u : ℝ, Real.exp (-u ^ 2)) = Real.sqrt Real.pi by
        simpa using integral_gaussian (1 : ℝ)]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
    rw [← hval]
    exact (hlim_int.const_mul (1 / Real.sqrt Real.pi)).congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun t ht ↦ (hsub_eq t ht).symm)
  have hrefl : Tendsto (fun t ↦ ∫ ξ in Ioi (0 : ℝ), φ ξ * heatKernel1D c t (z + ξ))
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa using (tendsto_heatKernel1D_zero_of_pos hc hz).const_mul (R * Mφ))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    rw [setIntegral_Ioi_eq_Ioc_of_zero_gt hR]
    calc ‖∫ ξ in Ioc (0 : ℝ) R, φ ξ * heatKernel1D c t (z + ξ)‖
        ≤ ∫ ξ in Ioc (0 : ℝ) R, ‖φ ξ * heatKernel1D c t (z + ξ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ξ in Ioc (0 : ℝ) R, Mφ * heatKernel1D c t z := by
        refine setIntegral_mono_on
          (((by simp only [heatKernel1D_def]; fun_prop :
            Continuous _).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun ξ hξ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg heatKernel1D_nonneg]
        exact mul_le_mul (hMφ ξ) (by
          rw [heatKernel1D_def, heatKernel1D_def]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (div_le_div_of_nonneg_right (by nlinarith [hξ.1]) (by positivity))) (by positivity))
          heatKernel1D_nonneg hMφ_nn
      _ = (R * Mφ) * heatKernel1D c t z := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hR_pos.le, sub_zero]; ring
  have hterm1 : Tendsto (fun t ↦
      ∫ ξ in Ioi (0 : ℝ), φ ξ * (heatKernel1D c t (z - ξ) - heatKernel1D c t (z + ξ)))
      (𝓝[>] 0) (𝓝 (φ z)) := by
    have hsub : Tendsto (fun t ↦ (∫ ξ in Ioi (0 : ℝ), φ ξ * heatKernel1D c t (z - ξ)) -
        (∫ ξ in Ioi (0 : ℝ), φ ξ * heatKernel1D c t (z + ξ))) (𝓝[>] 0) (𝓝 (φ z)) := by
      simpa using hdirect.sub hrefl
    refine hsub.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun t _ ↦ ?_)
    dsimp only
    rw [setIntegral_Ioi_eq_Ioc_of_zero_gt hR, setIntegral_Ioi_eq_Ioc_of_zero_gt hR,
      setIntegral_Ioi_eq_Ioc_of_zero_gt hR, ← integral_sub
        (((by simp only [heatKernel1D_def]; fun_prop :
          Continuous _).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
        (((by simp only [heatKernel1D_def]; fun_prop :
          Continuous _).integrableOn_Icc).mono_set Ioc_subset_Icc_self)]
    exact setIntegral_congr_fun measurableSet_Ioc fun ξ _ ↦ by ring
  have hterm2 : Tendsto (fun t ↦ ∫ η in (0 : ℝ)..t, g' η * erfcKernel1D c (t - η) z)
      (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg'_cont.continuousOn (s := Icc (0 : ℝ) 1))
    let B : ℝ := max Mg 0 * 2
    refine squeeze_zero_norm' ?_ (by
      simpa using ((continuous_id.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul B)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hbound : ∀ η ∈ uIoc (0 : ℝ) t, ‖g' η * erfcKernel1D c (t - η) z‖ ≤ B := fun η hη ↦ by
      rw [uIoc_of_le ht.1.le] at hη; rw [norm_mul]
      exact mul_le_mul ((hMg η ⟨hη.1.le, hη.2.trans ht.2.le⟩).trans (le_max_left _ _))
        norm_erfcKernel1D_le_two (norm_nonneg _) (le_max_right _ _)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rwa [sub_zero, abs_of_pos ht.1] at hle
  have hterm3 : Tendsto (fun t ↦ g 0 * erfcKernel1D c t z) (𝓝[>] 0) (𝓝 0) := by
    have hsqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (4 * c * t)) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using ((by fun_prop : Continuous fun t : ℝ ↦ Real.sqrt (4 * c * t)).tendsto 0
            ).mono_left nhdsWithin_le_nhds,
         Filter.Eventually.mono self_mem_nhdsWithin fun t ht ↦ by
           have ht0 : 0 < t := ht; exact Real.sqrt_pos.mpr (by positivity)⟩
    have hdiv : Tendsto (fun t : ℝ ↦ z / Real.sqrt (4 * c * t)) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp hsqrt).const_mul_atTop hz
    simpa [erfcKernel1D_def] using (tendsto_erfc_atTop.comp hdiv).const_mul (g 0)
  simpa [halfLineHeatSol] using (hterm1.add hterm2).add hterm3

/-- Initial condition as `t → 0⁺` for the positive half-line solution `\eqref{w+}`. -/
theorem tendsto_halfLineSolPos_initial {f g g' : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) (hg'_cont : Continuous g') {y : ℝ} (hy : 0 < y) :
    Tendsto (fun t ↦ halfLineSolPos f g g' t y) (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * f y)) := by
  simp_rw [halfLineSolPos_eq_halfLineHeatSol]
  exact tendsto_halfLineHeatSol_initial (by norm_num) (continuous_const.mul hf_cont)
    (hf_supp.comp_left (mul_zero _)) hg'_cont hy

/-- Initial condition as `t → 0⁺` for the negative half-line solution `\eqref{w-}`. -/
theorem tendsto_halfLineSolNeg_initial {f g g' : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) (hg'_cont : Continuous g') {y : ℝ} (hy : y < 0) :
    Tendsto (fun t ↦ halfLineSolNeg f g g' t y) (𝓝[>] 0) (𝓝 (f y)) := by
  simp_rw [halfLineSolNeg_eq_halfLineHeatSol]
  have hφ_cont : Continuous (fun ξ ↦ f (-ξ)) := hf_cont.comp continuous_neg
  have hφ_supp : HasCompactSupport (fun ξ ↦ f (-ξ)) := by
    simpa [Function.comp_def] using hf_supp.comp_homeomorph (Homeomorph.neg ℝ)
  simpa using tendsto_halfLineHeatSol_initial zero_lt_one hφ_cont hφ_supp hg'_cont (neg_pos.mpr hy)

/-! ### Section 3: Explicit Spatial Derivatives & Interface Flux Matching -/

private theorem hasDerivAt_halfLineHeatSol_space {c : ℝ} {φ g g' : ℝ → ℝ} (hc : 0 < c)
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) (hg'_cont : Continuous g')
    {t z : ℝ} (ht : 0 < t) (hz : 0 < z) :
    HasDerivAt (fun w ↦ halfLineHeatSol c φ g g' t w)
      ((∫ ξ in Ioi (0 : ℝ),
          φ ξ * (heatKernel1D c t (z - ξ) * ((ξ - z) / (2 * c * t)) +
            heatKernel1D c t (z + ξ) * ((ξ + z) / (2 * c * t)))) +
        (∫ η in (0 : ℝ)..t, g' η * erfcKernel1D_dz c (t - η) z) +
        g 0 * erfcKernel1D_dz c t z) z := by
  obtain ⟨R, _, hR⟩ := exists_pos_support_bound hφ_supp
  have hterm1 : HasDerivAt
      (fun w ↦ ∫ ξ in Ioi (0 : ℝ), φ ξ * (heatKernel1D c t (w - ξ) - heatKernel1D c t (w + ξ)))
      (∫ ξ in Ioi (0 : ℝ),
        φ ξ * (heatKernel1D c t (z - ξ) * ((ξ - z) / (2 * c * t)) +
          heatKernel1D c t (z + ξ) * ((ξ + z) / (2 * c * t)))) z := by
    simp_rw [setIntegral_Ioi_eq_Ioc_of_zero_gt hR]
    let F' : ℝ → ℝ → ℝ := fun w ξ ↦
      φ ξ * (heatKernel1D c t (w - ξ) * ((ξ - w) / (2 * c * t)) +
        heatKernel1D c t (w + ξ) * ((ξ + w) / (2 * c * t)))
    have hF'_cont : Continuous (fun p : ℝ × ℝ ↦ F' p.1 p.2) := by
      dsimp [F']; simp only [heatKernel1D_def]; fun_prop
    obtain ⟨M, hM⟩ := ((isCompact_closedBall z (z / 2)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := R))).exists_bound_of_continuousOn hF'_cont.continuousOn
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z (half_pos hz))
      (F' := F') (bound := fun _ ↦ max M 0)
      (Filter.Eventually.of_forall fun w ↦
        (by simp only [heatKernel1D_def]; fun_prop : Continuous _).aestronglyMeasurable)
      (((by simp only [heatKernel1D_def]; fun_prop :
        Continuous _).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun ξ hξ w hw ↦
        (hM (w, ξ) ⟨Metric.ball_subset_closedBall hw, Ioc_subset_Icc_self hξ⟩).trans
          (le_max_left _ _))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      ((ae_restrict_mem measurableSet_Ioc).mono fun ξ _ w _ ↦
        ((((hasDerivAt_heatKernel1D_space hc ht).comp w ((hasDerivAt_id w).sub_const ξ)).sub
          ((hasDerivAt_heatKernel1D_space hc ht).comp w
            ((hasDerivAt_id w).add_const ξ))).const_mul (φ ξ)).congr_deriv
          (by dsimp [F']; ring))).2
  have hterm2 : HasDerivAt (fun w ↦ ∫ η in (0 : ℝ)..t, g' η * erfcKernel1D c (t - η) w)
      (∫ η in (0 : ℝ)..t, g' η * erfcKernel1D_dz c (t - η) z) z := by
    simp_rw [intervalIntegral.integral_of_le ht.le]
    obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg'_cont.continuousOn (s := Icc (0 : ℝ) t))
    let C : ℝ := max Mg 0 / Real.sqrt (Real.pi * c)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z (half_pos hz))
      (F' := fun w η ↦ g' η * erfcKernel1D_dz c (t - η) w)
      (bound := fun η ↦ C * (1 / Real.sqrt (t - η)))
      (Filter.Eventually.of_forall fun w ↦
        (hg'_cont.measurable.mul measurable_erfcKernel1D_sub).aestronglyMeasurable)
      ((Integrable.bdd_mul
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp (hg'_cont.intervalIntegrable 0 t))
        measurable_erfcKernel1D_sub.aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦ norm_erfcKernel1D_le_two)).congr
        (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _))
      (by simp only [erfcKernel1D_dz_def]
          exact (hg'_cont.measurable.mul ((measurable_const.div
            (Real.continuous_sqrt.measurable.comp (measurable_const.mul
              (measurable_const.sub measurable_id)))).mul (Real.continuous_exp.measurable.comp
              (measurable_const.div (measurable_const.mul
                (measurable_const.sub measurable_id)))))).aestronglyMeasurable)
      ((ae_mem_Ioo_of_Ioc (t := t)).mono fun η hη w _ ↦ by
        have hsub : 0 < t - η := sub_pos.mpr hη.2
        rw [norm_mul, erfcKernel1D_dz_def, Real.norm_eq_abs (-1 / _ * _), abs_mul, abs_div,
          abs_neg, abs_one, abs_of_pos (Real.exp_pos _),
            abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
        have hexp := exp_neg_sq_div_le_one (x := w) (a := 4 * c * (t - η)) (by positivity)
        calc ‖g' η‖ * (1 / Real.sqrt (Real.pi * c * (t - η)) *
                Real.exp (-w ^ 2 / (4 * c * (t - η))))
            ≤ max Mg 0 * (1 / Real.sqrt (Real.pi * c * (t - η)) * 1) :=
              mul_le_mul ((hMg η ⟨hη.1.le, hη.2.le⟩).trans (le_max_left _ _))
                (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity) (le_max_right _ _)
          _ = C * (1 / Real.sqrt (t - η)) := by
              dsimp [C]; rw [Real.sqrt_mul (by positivity) (t - η)]; ring)
      ((integrableOn_inv_sqrt_sub ht).const_mul C)
      ((ae_mem_Ioo_of_Ioc (t := t)).mono fun η hη _ _ ↦
        (hasDerivAt_erfcKernel1D_space hc (sub_pos.mpr hη.2)).const_mul (g' η))).2
  exact (hterm1.add hterm2).add ((hasDerivAt_erfcKernel1D_space hc ht).const_mul (g 0))

/-- Explicit spatial derivative `w_y(t, y)` of the positive half-line solution `\eqref{w+}`
for `t > 0` and `y > 0` (`SojournTime_arxiv.tex`, lines 696–697). -/
theorem hasDerivAt_halfLineSolPos_space {f g g' : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) (hg'_cont : Continuous g') {t y : ℝ}
    (ht : 0 < t) (hy : 0 < y) :
    HasDerivAt (halfLineSolPos f g g' t)
      ((1 / (2 * t * Real.sqrt (2 * Real.pi * t))) *
          (∫ ξ in Ioi (0 : ℝ),
            f ξ * ((ξ - y) * Real.exp (-((ξ - y) ^ 2) / (2 * t)) +
              (ξ + y) * Real.exp (-((ξ + y) ^ 2) / (2 * t)))) -
        Real.sqrt (2 / Real.pi) *
          (∫ η in (0 : ℝ)..t,
            g' η * (Real.exp (-(y ^ 2) / (2 * (t - η))) / Real.sqrt (t - η))) -
        Real.sqrt (2 / (Real.pi * t)) * g 0 * Real.exp (-(y ^ 2) / (2 * t))) y := by
  rw [show halfLineSolPos f g g' t =
      fun w ↦ halfLineHeatSol (1 / 2) (fun ξ ↦ (1 / 2) * f ξ) g g' t w from
    funext fun _ ↦ halfLineSolPos_eq_halfLineHeatSol]
  refine (hasDerivAt_halfLineHeatSol_space (c := 1 / 2) (φ := fun ξ ↦ (1 / 2) * f ξ) (g := g)
    (z := y) (by norm_num) (continuous_const.mul hf_cont) (hf_supp.comp_left (mul_zero _))
    hg'_cont ht hy).congr_deriv ?_
  have hI1 : (∫ ξ in Ioi (0 : ℝ), ((1 / 2 : ℝ) * f ξ) *
        (heatKernel1D (1 / 2) t (y - ξ) * ((ξ - y) / (2 * (1 / 2) * t)) +
          heatKernel1D (1 / 2) t (y + ξ) * ((ξ + y) / (2 * (1 / 2) * t)))) =
      (1 / (2 * t * Real.sqrt (2 * Real.pi * t))) * ∫ ξ in Ioi (0 : ℝ),
        f ξ * ((ξ - y) * Real.exp (-((ξ - y) ^ 2) / (2 * t)) +
          (ξ + y) * Real.exp (-((ξ + y) ^ 2) / (2 * t))) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
    simp only [heatKernel1D_def]
    rw [show 4 * (1 / 2 : ℝ) * t = 2 * t by ring,
      show 4 * Real.pi * (1 / 2 : ℝ) * t = 2 * Real.pi * t by ring,
      show 2 * (1 / 2 : ℝ) * t = t by ring, show -((y - ξ) ^ 2) = -((ξ - y) ^ 2) by ring,
      show -((y + ξ) ^ 2) = -((ξ + y) ^ 2) by ring]; ring
  have hI2 : (∫ η in (0 : ℝ)..t, g' η * erfcKernel1D_dz (1 / 2) (t - η) y) =
      -Real.sqrt (2 / Real.pi) * ∫ η in (0 : ℝ)..t,
        g' η * (Real.exp (-(y ^ 2) / (2 * (t - η))) / Real.sqrt (t - η)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simp : volume {η : ℝ | ¬η ≠ t} = 0)] with η hηt hηmem
    rw [uIoc_of_le ht.le] at hηmem
    have hsub : 0 < t - η := sub_pos.mpr (lt_of_le_of_ne hηmem.2 hηt)
    rw [erfcKernel1D_dz_def, show 4 * (1 / 2 : ℝ) * (t - η) = 2 * (t - η) by ring,
      show Real.pi * (1 / 2 : ℝ) * (t - η) = (Real.pi / 2) * (t - η) by ring,
      Real.sqrt_mul (by positivity),
      show Real.sqrt (2 / Real.pi) = (Real.sqrt (Real.pi / 2))⁻¹ by rw [← Real.sqrt_inv, inv_div]]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < Real.pi / 2)).ne',
      (Real.sqrt_pos.mpr hsub).ne']
  have hI3 : g 0 * erfcKernel1D_dz (1 / 2) t y =
      -(Real.sqrt (2 / (Real.pi * t)) * g 0 * Real.exp (-(y ^ 2) / (2 * t))) := by
    rw [erfcKernel1D_dz_def, show 4 * (1 / 2 : ℝ) * t = 2 * t by ring,
      show Real.sqrt (2 / (Real.pi * t)) = (Real.sqrt (Real.pi * (1 / 2) * t))⁻¹ by
        rw [← Real.sqrt_inv]; congr 1; field_simp [Real.pi_pos.ne', ht.ne']]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < Real.pi * (1 / 2) * t)).ne']
  rw [hI1, hI2, hI3]; ring

/-- Explicit spatial derivative `w_y(t, y)` of the negative half-line solution `\eqref{w-}`
for `t > 0` and `y < 0` (`SojournTime_arxiv.tex`, lines 701–702). -/
theorem hasDerivAt_halfLineSolNeg_space {f g g' : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) (hg'_cont : Continuous g') {t y : ℝ}
    (ht : 0 < t) (hy : y < 0) :
    HasDerivAt (halfLineSolNeg f g g' t)
      ((-1 / (4 * t * Real.sqrt (Real.pi * t))) *
          (∫ ξ in Ioi (0 : ℝ),
            f (-ξ) * ((ξ - y) * Real.exp (-((ξ - y) ^ 2) / (4 * t)) +
              (ξ + y) * Real.exp (-((ξ + y) ^ 2) / (4 * t)))) +
        (1 / Real.sqrt Real.pi) *
          (∫ η in (0 : ℝ)..t,
            g' η * (Real.exp (-(y ^ 2) / (4 * (t - η))) / Real.sqrt (t - η))) +
        (1 / Real.sqrt (Real.pi * t)) * g 0 * Real.exp (-(y ^ 2) / (4 * t))) y := by
  rw [show halfLineSolNeg f g g' t =
      (fun w ↦ halfLineHeatSol 1 (fun ξ ↦ f (-ξ)) g g' t w) ∘ Neg.neg from
    funext fun _ ↦ halfLineSolNeg_eq_halfLineHeatSol]
  have hφ_cont : Continuous (fun ξ ↦ f (-ξ)) := hf_cont.comp continuous_neg
  have hφ_supp : HasCompactSupport (fun ξ ↦ f (-ξ)) := by
    simpa [Function.comp_def] using hf_supp.comp_homeomorph (Homeomorph.neg ℝ)
  refine ((hasDerivAt_halfLineHeatSol_space (c := 1) (g := g) (z := -y) zero_lt_one
    hφ_cont hφ_supp hg'_cont ht (neg_pos.mpr hy)).comp y (hasDerivAt_neg y)).congr_deriv ?_
  have hI1 : -(∫ ξ in Ioi (0 : ℝ), f (-ξ) *
        (heatKernel1D 1 t (-y - ξ) * ((ξ - -y) / (2 * 1 * t)) +
          heatKernel1D 1 t (-y + ξ) * ((ξ + -y) / (2 * 1 * t)))) =
      (-1 / (4 * t * Real.sqrt (Real.pi * t))) * ∫ ξ in Ioi (0 : ℝ),
        f (-ξ) * ((ξ - y) * Real.exp (-((ξ - y) ^ 2) / (4 * t)) +
          (ξ + y) * Real.exp (-((ξ + y) ^ 2) / (4 * t))) := by
    rw [← integral_neg, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
    simp only [heatKernel1D_def]
    rw [show 4 * Real.pi * 1 * t = 2 ^ 2 * (Real.pi * t) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num), show 4 * (1 : ℝ) * t = 4 * t by ring,
      show -((-y - ξ) ^ 2) = -((ξ + y) ^ 2) by ring,
      show -((-y + ξ) ^ 2) = -((ξ - y) ^ 2) by ring]; ring
  have hI2 : -(∫ η in (0 : ℝ)..t, g' η * erfcKernel1D_dz 1 (t - η) (-y)) =
      (1 / Real.sqrt Real.pi) * ∫ η in (0 : ℝ)..t,
        g' η * (Real.exp (-(y ^ 2) / (4 * (t - η))) / Real.sqrt (t - η)) := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simp : volume {η : ℝ | ¬η ≠ t} = 0)] with η _ _
    rw [erfcKernel1D_dz_def, show Real.pi * (1 : ℝ) * (t - η) = Real.pi * (t - η) by ring,
      Real.sqrt_mul Real.pi_pos.le, show 4 * (1 : ℝ) * (t - η) = 4 * (t - η) by ring,
      show -((-y) ^ 2) = -(y ^ 2) by ring]; ring
  have hI3 : -(g 0 * erfcKernel1D_dz 1 t (-y)) =
      (1 / Real.sqrt (Real.pi * t)) * g 0 * Real.exp (-(y ^ 2) / (4 * t)) := by
    rw [erfcKernel1D_dz_def, show Real.pi * (1 : ℝ) * t = Real.pi * t by ring,
      show 4 * (1 : ℝ) * t = 4 * t by ring, show -((-y) ^ 2) = -(y ^ 2) by ring]; ring
  rw [mul_neg_one, neg_add, neg_add, hI1, hI2, hI3]

private theorem tendsto_duhamel_deriv_zero {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {g' : ℝ → ℝ} (hg'_cont : Continuous g') :
    Tendsto (fun y ↦ ∫ η in (0 : ℝ)..t,
        g' η * (Real.exp (-(y ^ 2) / (a * (t - η))) / Real.sqrt (t - η)))
      (𝓝 0) (𝓝 (∫ η in (0 : ℝ)..t, g' η / Real.sqrt (t - η))) := by
  simp_rw [intervalIntegral.integral_of_le ht.le]
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg'_cont.continuousOn (s := Icc (0 : ℝ) t))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun η ↦ max Mg 0 * (1 / Real.sqrt (t - η)))
    (Filter.Eventually.of_forall fun y ↦ (hg'_cont.measurable.mul
      ((Real.continuous_exp.measurable.comp (measurable_const.div
        (measurable_const.mul (measurable_const.sub measurable_id)))).div
      (Real.continuous_sqrt.measurable.comp
        (measurable_const.sub measurable_id)))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ (ae_mem_Ioo_of_Ioc (t := t)).mono fun η hη ↦ by
      have hsub : 0 < t - η := sub_pos.mpr hη.2
      rw [norm_mul, Real.norm_eq_abs (Real.exp _ / _), abs_div, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.sqrt_pos.mpr hsub)]
      exact mul_le_mul ((hMg η ⟨hη.1.le, hη.2.le⟩).trans (le_max_left _ _))
        (div_le_div_of_nonneg_right
          (exp_neg_sq_div_le_one (x := y) (a := a * (t - η)) (by positivity)) (Real.sqrt_nonneg _))
        (by positivity) (le_max_right _ _))
    ((integrableOn_inv_sqrt_sub ht).const_mul (max Mg 0))
    ((ae_mem_Ioo_of_Ioc (t := t)).mono fun η _ ↦ by
      simpa [div_eq_mul_inv] using (by fun_prop : Continuous fun y ↦
        g' η * (Real.exp (-(y ^ 2) / (a * (t - η))) / Real.sqrt (t - η))).tendsto 0)

private theorem tendsto_heat_deriv_zero {a t : ℝ} {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Tendsto (fun y ↦ ∫ ξ in Ioi (0 : ℝ),
        φ ξ * ((ξ - y) * Real.exp (-((ξ - y) ^ 2) / (a * t)) +
          (ξ + y) * Real.exp (-((ξ + y) ^ 2) / (a * t))))
      (𝓝 0) (𝓝 (2 * ∫ ξ in Ioi (0 : ℝ), φ ξ * ξ * Real.exp (-(ξ ^ 2) / (a * t)))) := by
  obtain ⟨R, _, hR⟩ := exists_pos_support_bound hφ_supp
  simp_rw [setIntegral_Ioi_eq_Ioc_of_zero_gt hR]
  rw [show 2 * (∫ ξ in Ioi (0 : ℝ), φ ξ * ξ * Real.exp (-(ξ ^ 2) / (a * t))) =
      ∫ ξ in Ioc (0 : ℝ) R, 2 * (φ ξ * ξ * Real.exp (-(ξ ^ 2) / (a * t))) by
    rw [← MeasureTheory.integral_const_mul,
      show (fun ξ ↦ 2 * (φ ξ * ξ * Real.exp (-(ξ ^ 2) / (a * t)))) =
        fun ξ ↦ φ ξ * (2 * ξ * Real.exp (-(ξ ^ 2) / (a * t))) by ext ξ; ring,
      setIntegral_Ioi_eq_Ioc_of_zero_gt hR]]
  let G : ℝ → ℝ → ℝ := fun y ξ ↦
    φ ξ * ((ξ - y) * Real.exp (-((ξ - y) ^ 2) / (a * t)) +
      (ξ + y) * Real.exp (-((ξ + y) ^ 2) / (a * t)))
  have hG_cont : Continuous (fun p : ℝ × ℝ ↦ G p.1 p.2) := by dsimp [G]; fun_prop
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := R))).exists_bound_of_continuousOn hG_cont.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max M 0)
    (Filter.Eventually.of_forall fun y ↦
      (hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.mono (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one) fun y hy ↦
      (ae_restrict_mem measurableSet_Ioc).mono fun ξ hξ ↦
        (hM (y, ξ) ⟨hy, Ioc_subset_Icc_self hξ⟩).trans (le_max_left _ _))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (Filter.Eventually.of_forall fun ξ ↦ by
      have h0 : G 0 ξ = 2 * (φ ξ * ξ * Real.exp (-(ξ ^ 2) / (a * t))) := by dsimp [G]; ring
      rw [← h0]; exact (hG_cont.comp (continuous_id.prodMk continuous_const)).tendsto 0)

/-- Right-hand interface limit `y → 0⁺` of the spatial derivative `∂_y w_+(t, y)`. -/
theorem tendsto_deriv_halfLineSolPos_zero {f g g' : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) (hg'_cont : Continuous g') {t : ℝ} (ht : 0 < t) :
    Tendsto (fun y ↦ deriv (halfLineSolPos f g g' t) y) (𝓝[>] 0)
      (𝓝 ((1 / (t * Real.sqrt (2 * Real.pi * t))) *
            (∫ ξ in Ioi (0 : ℝ), f ξ * ξ * Real.exp (-(ξ ^ 2) / (2 * t))) -
          Real.sqrt (2 / Real.pi) * (∫ η in (0 : ℝ)..t, g' η / Real.sqrt (t - η)) -
          Real.sqrt (2 / (Real.pi * t)) * g 0)) := by
  have h1 := ((tendsto_heat_deriv_zero (a := 2) (t := t) hf_cont hf_supp).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul (1 / (2 * t * Real.sqrt (2 * Real.pi * t)))
  rw [show (1 / (2 * t * Real.sqrt (2 * Real.pi * t))) *
      (2 * ∫ ξ in Ioi (0 : ℝ), f ξ * ξ * Real.exp (-(ξ ^ 2) / (2 * t))) =
      (1 / (t * Real.sqrt (2 * Real.pi * t))) *
        (∫ ξ in Ioi (0 : ℝ), f ξ * ξ * Real.exp (-(ξ ^ 2) / (2 * t))) by ring] at h1
  have h2 := ((tendsto_duhamel_deriv_zero (a := 2) (by norm_num) ht hg'_cont).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul (Real.sqrt (2 / Real.pi))
  have h3 : Tendsto (fun y ↦ Real.sqrt (2 / (Real.pi * t)) * g 0 * Real.exp (-(y ^ 2) / (2 * t)))
      (𝓝[>] 0) (𝓝 (Real.sqrt (2 / (Real.pi * t)) * g 0)) := by
    simpa using ((by fun_prop : Continuous fun y ↦
      Real.sqrt (2 / (Real.pi * t)) * g 0 * Real.exp (-(y ^ 2) / (2 * t))).tendsto 0).mono_left
      nhdsWithin_le_nhds
  exact ((h1.sub h2).sub h3).congr' (Filter.Eventually.mono self_mem_nhdsWithin fun y hy ↦
    (hasDerivAt_halfLineSolPos_space hf_cont hf_supp hg'_cont ht hy).deriv.symm)

/-- Left-hand interface limit `y → 0⁻` of the spatial derivative `∂_y w_-(t, y)`. -/
theorem tendsto_deriv_halfLineSolNeg_zero {f g g' : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) (hg'_cont : Continuous g') {t : ℝ} (ht : 0 < t) :
    Tendsto (fun y ↦ deriv (halfLineSolNeg f g g' t) y) (𝓝[<] 0)
      (𝓝 ((-1 / (2 * t * Real.sqrt (Real.pi * t))) *
            (∫ ξ in Ioi (0 : ℝ), f (-ξ) * ξ * Real.exp (-(ξ ^ 2) / (4 * t))) +
          (1 / Real.sqrt Real.pi) * (∫ η in (0 : ℝ)..t, g' η / Real.sqrt (t - η)) +
          (1 / Real.sqrt (Real.pi * t)) * g 0)) := by
  have hφ_cont : Continuous (fun ξ ↦ f (-ξ)) := hf_cont.comp continuous_neg
  have hφ_supp : HasCompactSupport (fun ξ ↦ f (-ξ)) := by
    simpa [Function.comp_def] using hf_supp.comp_homeomorph (Homeomorph.neg ℝ)
  have h1 := ((tendsto_heat_deriv_zero (a := 4) (t := t) hφ_cont hφ_supp).mono_left
    (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))).const_mul (-1 / (4 * t * Real.sqrt (Real.pi * t)))
  rw [show (-1 / (4 * t * Real.sqrt (Real.pi * t))) *
      (2 * ∫ ξ in Ioi (0 : ℝ), f (-ξ) * ξ * Real.exp (-(ξ ^ 2) / (4 * t))) =
      (-1 / (2 * t * Real.sqrt (Real.pi * t))) *
        (∫ ξ in Ioi (0 : ℝ), f (-ξ) * ξ * Real.exp (-(ξ ^ 2) / (4 * t))) by ring] at h1
  have h2 := ((tendsto_duhamel_deriv_zero (a := 4) (by norm_num) ht hg'_cont).mono_left
    (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))).const_mul (1 / Real.sqrt Real.pi)
  have h3 : Tendsto (fun y ↦ (1 / Real.sqrt (Real.pi * t)) * g 0 * Real.exp (-(y ^ 2) / (4 * t)))
      (𝓝[<] 0) (𝓝 ((1 / Real.sqrt (Real.pi * t)) * g 0)) := by
    simpa using ((by fun_prop : Continuous fun y ↦
      (1 / Real.sqrt (Real.pi * t)) * g 0 * Real.exp (-(y ^ 2) / (4 * t))).tendsto 0).mono_left
      nhdsWithin_le_nhds
  exact ((h1.add h2).add h3).congr' (Filter.Eventually.mono self_mem_nhdsWithin fun y hy ↦
    (hasDerivAt_halfLineSolNeg_space hf_cont hf_supp hg'_cont ht hy).deriv.symm)

/-- Matching the right and left spatial derivatives at the interface `y = 0` is equivalent to
the Abel integral equation (`SojournTime_arxiv.tex`, lines 708–709). -/
theorem interface_flux_matching_iff {f g g' : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) (hg'_cont : Continuous g')
    {t : ℝ} (ht : 0 < t) {Lpos Lneg : ℝ}
    (hpos : Tendsto (fun y ↦ deriv (halfLineSolPos f g g' t) y) (𝓝[>] 0) (𝓝 Lpos))
    (hneg : Tendsto (fun y ↦ deriv (halfLineSolNeg f g g' t) y) (𝓝[<] 0) (𝓝 Lneg)) :
    Lpos = Lneg ↔
      (1 / (t * Real.sqrt (2 * t))) *
          (∫ ξ in Ioi (0 : ℝ), f ξ * ξ * Real.exp (-(ξ ^ 2) / (2 * t))) +
        (1 / (2 * t * Real.sqrt t)) *
          (∫ ξ in Ioi (0 : ℝ), f (-ξ) * ξ * Real.exp (-(ξ ^ 2) / (4 * t))) =
      (Real.sqrt 2 + 1) * (∫ η in (0 : ℝ)..t, g' η / Real.sqrt (t - η)) +
        (Real.sqrt 2 + 1) * (g 0 / Real.sqrt t) := by
  rw [tendsto_nhds_unique hpos (tendsto_deriv_halfLineSolPos_zero hf_cont hf_supp hg'_cont ht),
    tendsto_nhds_unique hneg (tendsto_deriv_halfLineSolNeg_zero hf_cont hf_supp hg'_cont ht),
    show Real.sqrt (2 * Real.pi * t) = Real.sqrt Real.pi * Real.sqrt (2 * t) by
      rw [show 2 * Real.pi * t = Real.pi * (2 * t) by ring, Real.sqrt_mul Real.pi_pos.le],
    show Real.sqrt (Real.pi * t) = Real.sqrt Real.pi * Real.sqrt t from
      Real.sqrt_mul Real.pi_pos.le t,
    show Real.sqrt (2 / Real.pi) = Real.sqrt 2 / Real.sqrt Real.pi from
      Real.sqrt_div (by norm_num) Real.pi,
    show Real.sqrt (2 / (Real.pi * t)) = Real.sqrt 2 / (Real.sqrt Real.pi * Real.sqrt t) by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_mul Real.pi_pos.le]]
  have hπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hs2t : Real.sqrt (2 * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  constructor
  · intro h; have hmul := congrArg (fun x ↦ Real.sqrt Real.pi * x) h
    field_simp [hπ, ht.ne', hst, hs2t] at hmul ⊢; linarith
  · intro h; field_simp [hπ, ht.ne', hst, hs2t] at h ⊢; linarith

/-! ### Dirac-Delta Box Approximation (lines 711–728) -/

/-- Box approximation `(n / 2) χ_{[-1/n, 1/n]}` to the Dirac delta distribution. -/
def diracBoxApprox (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)) then (n : ℝ) / 2 else 0

/-- Definitional unfolding lemma for `diracBoxApprox`. -/
theorem diracBoxApprox_def (n : ℕ) (x : ℝ) :
    diracBoxApprox n x =
      if x ∈ Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)) then (n : ℝ) / 2 else 0 := by
  unfold diracBoxApprox; rfl

private theorem integral_diracBoxApprox_exp {n : ℕ} (hn : 0 < n) {a t : ℝ} (ha : 0 < a)
    (ht : 0 < t) :
    (∫ ξ in Ioi (0 : ℝ), diracBoxApprox n ξ * ξ * Real.exp (-(ξ ^ 2) / (a * t))) =
      ((n : ℝ) * a * t / 4) * (1 - Real.exp (-(1 / (a * (n : ℝ) ^ 2 * t)))) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1n : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hsupp : ∀ ξ : ℝ, 1 / (n : ℝ) < ξ → diracBoxApprox n ξ = 0 := fun ξ hξ ↦ by
    rw [diracBoxApprox_def]; split_ifs with h
    · linarith [h.2]
    · rfl
  have heq : (∫ ξ in Ioi (0 : ℝ), diracBoxApprox n ξ * ξ * Real.exp (-(ξ ^ 2) / (a * t))) =
      ∫ ξ in Ioc (0 : ℝ) (1 / (n : ℝ)), ((n : ℝ) / 2) * (ξ * Real.exp (-(ξ ^ 2) / (a * t))) := by
    rw [show (fun ξ ↦ diracBoxApprox n ξ * ξ * Real.exp (-(ξ ^ 2) / (a * t))) =
        fun ξ ↦ diracBoxApprox n ξ * (ξ * Real.exp (-(ξ ^ 2) / (a * t))) by ext ξ; ring,
      setIntegral_Ioi_eq_Ioc_of_zero_gt hsupp]
    refine setIntegral_congr_fun measurableSet_Ioc fun ξ hξ ↦ ?_
    have hmem : ξ ∈ Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)) := ⟨by linarith [hξ.1], hξ.2⟩
    rw [diracBoxApprox_def, ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
  rw [heq, MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le h1n.le]
  let F : ℝ → ℝ := fun ξ ↦ -(a * t / 2) * Real.exp (-(ξ ^ 2) / (a * t))
  have hderiv : ∀ ξ ∈ uIcc (0 : ℝ) (1 / (n : ℝ)),
      HasDerivAt F (ξ * Real.exp (-(ξ ^ 2) / (a * t))) ξ := fun ξ _ ↦ by
    have harg : HasDerivAt (fun u ↦ -(u ^ 2) / (a * t)) (-(2 * ξ) / (a * t)) ξ :=
      ((hasDerivAt_pow 2 ξ).neg.div_const (a * t)).congr_deriv (by ring)
    exact (((Real.hasDerivAt_exp _).comp ξ harg).const_mul (-(a * t / 2))).congr_deriv
      (by field_simp [ha.ne', ht.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun ξ ↦ ξ * Real.exp (-(ξ ^ 2) / (a * t))).intervalIntegrable _ _)]
  dsimp [F]
  rw [show -((1 / (n : ℝ)) ^ 2) / (a * t) = -(1 / (a * (n : ℝ) ^ 2 * t)) by
    field_simp [hnR.ne', ha.ne', ht.ne']]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one]; ring

/-- Explicit evaluation of the left-hand side of the Abel integral equation for `diracBoxApprox`
(`SojournTime_arxiv.tex`, lines 712–713). -/
theorem integral_diracBoxApprox_lhs {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    (1 / (t * Real.sqrt (2 * t))) *
        (∫ ξ in Ioi (0 : ℝ), diracBoxApprox n ξ * ξ * Real.exp (-(ξ ^ 2) / (2 * t))) +
      (1 / (2 * t * Real.sqrt t)) *
        (∫ ξ in Ioi (0 : ℝ), diracBoxApprox n (-ξ) * ξ * Real.exp (-(ξ ^ 2) / (4 * t))) =
      ((n : ℝ) / (2 * Real.sqrt (2 * t))) * (1 - Real.exp (-(1 / (2 * (n : ℝ) ^ 2 * t)))) +
        ((n : ℝ) / (2 * Real.sqrt t)) * (1 - Real.exp (-(1 / (4 * (n : ℝ) ^ 2 * t)))) := by
  have heven : ∀ ξ : ℝ, diracBoxApprox n (-ξ) = diracBoxApprox n ξ := fun ξ ↦ by
    simp only [diracBoxApprox_def]
    have hiff : -ξ ∈ Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)) ↔
        ξ ∈ Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)) := by
      simp only [mem_Icc]; constructor <;> intro h <;> exact ⟨by linarith, by linarith⟩
    rw [if_congr hiff rfl rfl]
  simp_rw [heven]
  rw [integral_diracBoxApprox_exp hn (by norm_num : (0 : ℝ) < 2) ht,
    integral_diracBoxApprox_exp hn (by norm_num : (0 : ℝ) < 4) ht]
  field_simp [ht.ne', (Real.sqrt_pos.mpr ht).ne',
    (Real.sqrt_pos.mpr (by positivity : 0 < 2 * t)).ne']; ring

/-- Approximate interface boundary value `g_n(t)` obtained by inverse Laplace transform for the
box sequence `diracBoxApprox n` (`SojournTime_arxiv.tex`, line 726). -/
def interfaceBoundaryApprox (n : ℕ) (t : ℝ) : ℝ :=
  ((n : ℝ) / 2) * (Real.sqrt 2 - 1) *
    ((1 / Real.sqrt 2) * erf (Real.sqrt 2 / (2 * (n : ℝ) * Real.sqrt t)) +
      erf (1 / (2 * (n : ℝ) * Real.sqrt t)))

/-- Definitional unfolding lemma for `interfaceBoundaryApprox`. -/
theorem interfaceBoundaryApprox_def (n : ℕ) (t : ℝ) :
    interfaceBoundaryApprox n t =
      ((n : ℝ) / 2) * (Real.sqrt 2 - 1) *
        ((1 / Real.sqrt 2) * erf (Real.sqrt 2 / (2 * (n : ℝ) * Real.sqrt t)) +
          erf (1 / (2 * (n : ℝ) * Real.sqrt t))) := by
  unfold interfaceBoundaryApprox; rfl

private theorem tendsto_nat_mul_erf_div {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * erf (a / (n : ℝ))) atTop
      (𝓝 (a * (2 / Real.sqrt Real.pi))) := by
  have hd : HasDerivAt erf (2 / Real.sqrt Real.pi) 0 := by simpa using hasDerivAt_erf (0 : ℝ)
  have hslope : Tendsto (fun h : ℝ ↦ erf h / h) (𝓝[≠] 0) (𝓝 (2 / Real.sqrt Real.pi)) := by
    simpa [smul_eq_mul, erf_zero, div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hd
  have harg : Tendsto (fun n : ℕ ↦ a / (n : ℝ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
      (eventually_ge_atTop 1).mono fun _ hn ↦ (div_pos ha (Nat.cast_pos.mpr hn)).ne'⟩
  refine ((hslope.comp harg).const_mul a).congr'
    ((eventually_ge_atTop 1).mono fun n hn ↦ by
      simp only [Function.comp_def]; field_simp [ha.ne', (Nat.cast_pos.mpr hn).ne'])

/-- Limit as `n → ∞` of `interfaceBoundaryApprox n t` yielding the Green's function interface
value `(√2 - 1) / √(π t)` (`SojournTime_arxiv.tex`, line 728). -/
theorem tendsto_interfaceBoundaryApprox {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ interfaceBoundaryApprox n t) atTop
      (𝓝 ((Real.sqrt 2 - 1) / Real.sqrt (Real.pi * t))) := by
  have hsum := (((tendsto_nat_mul_erf_div (a := Real.sqrt 2 / (2 * Real.sqrt t))
    (by positivity)).const_mul (1 / Real.sqrt 2)).add
    (tendsto_nat_mul_erf_div (a := 1 / (2 * Real.sqrt t)) (by positivity))).const_mul
    ((Real.sqrt 2 - 1) / 2)
  rw [show ((Real.sqrt 2 - 1) / 2) *
      ((1 / Real.sqrt 2) * (Real.sqrt 2 / (2 * Real.sqrt t) * (2 / Real.sqrt Real.pi)) +
        1 / (2 * Real.sqrt t) * (2 / Real.sqrt Real.pi)) =
      (Real.sqrt 2 - 1) / Real.sqrt (Real.pi * t) by
    rw [Real.sqrt_mul Real.pi_pos.le]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
      (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr ht).ne']; ring] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [interfaceBoundaryApprox_def,
    show Real.sqrt 2 / (2 * Real.sqrt t) / (n : ℝ) =
      Real.sqrt 2 / (2 * (n : ℝ) * Real.sqrt t) by ring,
    show 1 / (2 * Real.sqrt t) / (n : ℝ) = 1 / (2 * (n : ℝ) * Real.sqrt t) by ring]; ring

/-! ### Section 4: Non-Vacuity Witness for Half-Line BVPs -/

/-- Non-vacuity witness showing that the PDE, Dirichlet boundary conditions, and initial
conditions for both half-line problems `\eqref{w+}` and `\eqref{w-}` are simultaneously
satisfied by a nontrivial compactly supported smooth bump `f` and affine boundary data `g`. -/
theorem exists_nondegenerate_halfLineBVP :
    ∃ (f g g' : ℝ → ℝ),
      Continuous f ∧ HasCompactSupport f ∧ f 1 ≠ 0 ∧ f (-1) ≠ 0 ∧
      (∀ s, HasDerivAt g (g' s) s) ∧ Continuous g' ∧ g 1 ≠ g 0 ∧
      (∀ t > 0, ∀ y > 0,
        deriv (fun s ↦ halfLineSolPos f g g' s y) t =
          (1 / 2) * deriv (deriv (halfLineSolPos f g g' t)) y) ∧
      (∀ t > 0, ∀ y < 0,
        deriv (fun s ↦ halfLineSolNeg f g g' s y) t =
          deriv (deriv (halfLineSolNeg f g g' t)) y) ∧
      (∀ t > 0, Tendsto (fun y ↦ halfLineSolPos f g g' t y) (𝓝[>] 0) (𝓝 (g t))) ∧
      (∀ t > 0, Tendsto (fun y ↦ halfLineSolNeg f g g' t y) (𝓝[<] 0) (𝓝 (g t))) ∧
      (∀ y > 0, Tendsto (fun t ↦ halfLineSolPos f g g' t y) (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * f y))) ∧
      (∀ y < 0, Tendsto (fun t ↦ halfLineSolNeg f g g' t y) (𝓝[>] 0) (𝓝 (f y))) := by
  let b : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  have hb1 : b 1 = 1 := b.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos zero_lt_one]; norm_num)
  have hbm1 : b (-1) = 1 := b.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_neg, abs_of_pos zero_lt_one]; norm_num)
  have hg_deriv : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ x + 1) 1 s := fun s ↦ by
    simpa using (hasDerivAt_id s).add_const (1 : ℝ)
  let hc := b.continuous; let hs := b.hasCompactSupport
  refine ⟨b, fun s ↦ s + 1, fun _ ↦ 1, hc, hs,
    by rw [hb1]; exact one_ne_zero, by rw [hbm1]; exact one_ne_zero, hg_deriv, continuous_const,
    by norm_num,
    fun _ ht _ hy ↦ halfLineSolPos_deriv_pde hc hs continuous_const ht hy,
    fun _ ht _ hy ↦ halfLineSolNeg_deriv_pde hc hs continuous_const ht hy,
    fun _ ht ↦ tendsto_halfLineSolPos_boundary hc hs ht (fun s _ ↦ hg_deriv s) continuous_const,
    fun _ ht ↦ tendsto_halfLineSolNeg_boundary hc hs ht (fun s _ ↦ hg_deriv s) continuous_const,
    fun _ hy ↦ tendsto_halfLineSolPos_initial hc hs continuous_const hy,
    fun _ hy ↦ tendsto_halfLineSolNeg_initial hc hs continuous_const hy⟩

end Papers.arxiv_2302_06275
