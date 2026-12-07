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

public import Papers.arxiv_2303_12522.Positivity
public import Papers.arxiv_2303_12522.UniquenessEstimates
public import Papers.arxiv_2303_12522.UniquenessHelpers
public import Papers.arxiv_2303_12522.WeakExistence

import PaperLib.Analysis.PDE.NeumannEvolution.Parabolic
import PaperLib.Analysis.Sobolev.IntervalEmbedding
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Uniqueness, Positivity of Arbitrary Solutions, and Main Theorem (`arXiv:2303.12522`)

This module proves Section 5 uniqueness via Gronwall's inequality (`unique_weak_solution_1d`),
derives `T`-independent Remark 4.5 `L^\infty` exponential bounds for arbitrary solutions
(`weak_solution_linfty_bounds_uniform`), completes Theorem 4.6 for
arbitrary `IsWeakSolution1D` solutions by combining `exists_positive_weak_solution_1d` with
Section 5 uniqueness, and assembles Theorem 1.3 of Bies and Cieślak
(`arXiv:2303.12522`).

## Main declarations

* `Papers.«arxiv-2303.12522».unique_weak_solution_1d`: Section 5 Theorem 5.1 (uniqueness of any
  two `IsWeakSolution1D` solutions sharing initial data `(u₀, v₀, θ₀)`).
* `Papers.«arxiv-2303.12522».weak_solution_linfty_bounds_uniform`: Remark 4.5 (`T`-independent
  `L^\infty` exponential bounds for arbitrary `IsWeakSolution1D` solutions).
* `Papers.«arxiv-2303.12522».weak_solution_temperature_positivity`: Theorem 4.6,
  establishing uniform strict positivity `θ(t, x) ≥ θ_hat > 0` on
  `[0, T] × [a, b]` for every `IsWeakSolution1D` solution.
* `Papers.«arxiv-2303.12522».main_theorem_1d`: Theorem 1.3, combining
  global existence, strict positivity of temperature, and uniqueness.

## Source correspondence

* `main.tex`:
  * Section 1, Theorem 1.3: `main_theorem_1d`.
  * Section 4.2, Remark 4.5: `weak_solution_linfty_bounds_uniform`.
  * Section 4.3, Theorem 4.6: `weak_solution_temperature_positivity`.
  * Section 5, Theorem 5.1 (Eqs. (40)–(42)): `unique_weak_solution_1d`.

-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private lemma isFiniteMeasure_Ioo_uq (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  isFiniteMeasure_restrict.2 (by simp)

private lemma intervalIntegral_eq_setIntegral_Ioo_uq {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in a..b, f x = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma ae_zero_of_bochner_primitive_eq {a b T : ℝ} (hT : 0 < T)
    {f₁ f₂ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo 0 T)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo 0 T)))
    {g₀ : Lp ℝ 2 (volume.restrict (Ioo a b))}
    {g₁ g₂ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hg₁ : ∀ t ∈ Icc 0 T, g₁ t = g₀ + ∫ s in (0 : ℝ)..t, f₁ s)
    (hg₂ : ∀ t ∈ Icc 0 T, g₂ t = g₀ + ∫ s in (0 : ℝ)..t, f₂ s)
    (heq : ∀ t ∈ Icc 0 T, g₁ t = g₂ t) :
    f₁ =ᵐ[volume.restrict (Ioo 0 T)] f₂ := by
  have hdiff_mem : MemLp (fun s ↦ f₁ s - f₂ s) 2 (volume.restrict (Ioo 0 T)) := hf₁.sub hf₂
  have hint : IntervalIntegrable (fun s ↦ f₁ s - f₂ s) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr (hdiff_mem.integrable one_le_two)
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hint] with t ht ht_mem
  have hd1 := ht (by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self ht_mem) 0
    (by rw [uIcc_of_le hT.le]; exact left_mem_Icc.mpr hT.le)
  have hd0 : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, (f₁ s - f₂ s)) 0 t :=
    (hasDerivAt_const t (0 : Lp ℝ 2 (volume.restrict (Ioo a b)))).congr_of_eventuallyEq <|
      Eventually.mono (Ioo_mem_nhds ht_mem.1 ht_mem.2) fun r hr ↦ by
        have hrIcc : r ∈ Icc 0 T := Ioo_subset_Icc_self hr
        have hi1 : IntervalIntegrable f₁ volume 0 r :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hrIcc.1).mpr
            ((hf₁.integrable one_le_two).mono_measure
              (Measure.restrict_mono (Ioo_subset_Ioo_right hrIcc.2) le_rfl))
        have hi2 : IntervalIntegrable f₂ volume 0 r :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hrIcc.1).mpr
            ((hf₂.integrable one_le_two).mono_measure
              (Measure.restrict_mono (Ioo_subset_Ioo_right hrIcc.2) le_rfl))
        have hv1 := hg₁ r hrIcc
        have hv2 := hg₂ r hrIcc
        rw [heq r hrIcc] at hv1
        dsimp only
        rw [intervalIntegral.integral_sub hi1 hi2]
        exact sub_eq_zero.mpr (add_left_cancel (hv1.symm.trans hv2))
  exact sub_eq_zero.mp (hd1.unique hd0)

private lemma half_sum_three_sq_eq_zero_uq {x y z : ℝ}
    (h : (1 / 2 : ℝ) * (x ^ 2 + y ^ 2 + z ^ 2) = 0) : x = 0 ∧ z = 0 := by
  have hsum : x ^ 2 + y ^ 2 + z ^ 2 = 0 := by linarith
  have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have hz : z ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  exact ⟨sq_eq_zero_iff.mp hx, sq_eq_zero_iff.mp hz⟩

/-- **Section 5, Theorem 5.1:** Uniqueness of weak/strong solutions in the sense of Definition 1.2
(`IsWeakSolution1D`). Any two solutions on `[0, T]` with the same initial data `(u₀, v₀, θ₀)`
coincide everywhere on `[0, T]` for `(u, u_t, θ)` and almost everywhere on `(0, T)` for
`(u_{tt}, θ_t)`. -/
theorem unique_weak_solution_1d {a b T μ : ℝ} (hab : a < b) (hT : 0 < T)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u₁ u₂ : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {u_t₁ u_t₂ : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u_tt₁ u_tt₂ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {θ₁ θ₂ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_t₁ θ_t₂ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (h₁ : IsWeakSolution1D a b T μ hab u₀ v₀ θ₀ u₁ u_t₁ u_tt₁ θ₁ θ_t₁)
    (h₂ : IsWeakSolution1D a b T μ hab u₀ v₀ θ₀ u₂ u_t₂ u_tt₂ θ₂ θ_t₂) :
    (∀ t ∈ Icc 0 T, u₁ t = u₂ t ∧ u_t₁ t = u_t₂ t ∧ θ₁ t = θ₂ t) ∧
      u_tt₁ =ᵐ[volume.restrict (Ioo 0 T)] u_tt₂ ∧
      θ_t₁ =ᵐ[volume.restrict (Ioo 0 T)] θ_t₂ := by
  have := isFiniteMeasure_Ioo_uq a b
  have := isFiniteMeasure_Ioo_uq 0 T
  obtain ⟨C₁₁, C₂₁, hC11, hC21, hlinf₁⟩ := weak_solution_linfty_bounds hab hT h₁
  obtain ⟨C₁₂, C₂₂, hC12, hC22, hlinf₂⟩ := weak_solution_linfty_bounds hab hT h₂
  obtain ⟨C_2, hC2_nn, hsob₂⟩ := weak_solution_uniform_sobolev_bounds hab hT h₂
  have hmom_id := momentum_diff_energy_identity hab hT h₁ h₂
  have hent_ae := entropy_diff_tested_ae hab h₁ h₂
  rcases h₁ with ⟨_, _, hut₁_lp, hutt₁_lp, hθ₁_lp, hθt₁_lp,
    hu₁_ftc, hut₁_ftc, hθ₁_ftc, _, _, _, hu₁_cont, _, hut₁_cont, _, hθ₁_cont, _⟩
  rcases h₂ with ⟨_, _, hut₂_lp, hutt₂_lp, hθ₂_lp, hθt₂_lp,
    hu₂_ftc, hut₂_ftc, hθ₂_ftc, _, _, _, hu₂_cont, _, hut₂_cont, _, hθ₂_cont, _⟩
  let M_ut1 : ℝ := C₁₁ * Real.exp (C₂₁ * T)
  let M_θ2 : ℝ := C₁₂ * Real.exp (C₂₂ * T)
  let u : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 := fun t ↦ u₁ t - u₂ t
  let u_t : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := fun t ↦ u_t₁ t - u_t₂ t
  let θ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := fun t ↦ θ₁ t - θ₂ t
  let θ_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun t ↦ θ_t₁ t - θ_t₂ t
  let E : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) *
    (‖W1p.value (u_t t).1‖ ^ 2 + ‖W1p.gradient (Wkp.firstOrder 1 (u t))‖ ^ 2 +
      ‖W1p.value (θ t)‖ ^ 2)
  have hE_nn : ∀ t, 0 ≤ E t := fun t ↦ by dsimp only [E]; positivity
  have hE_cont : ContinuousOn E (Icc 0 T) := by
    have hut_c : ContinuousOn (fun t ↦ W1p.value (u_t t).1) (Icc 0 T) := by
      refine (hut₁_cont.sub hut₂_cont).congr fun t _ ↦ ?_
      dsimp only [Pi.sub_apply, u_t]
      rw [AddSubgroupClass.coe_sub, ← W1p.valueL_apply, map_sub, W1p.valueL_apply,
        W1p.valueL_apply]
    have hu_c : ContinuousOn (fun t ↦ W1p.gradient (Wkp.firstOrder 1 (u t))) (Icc 0 T) := by
      have hfo_c : ContinuousOn (fun t ↦ Wkp.firstOrder 1 (u t)) (Icc 0 T) := by
        refine (hu₁_cont.sub hu₂_cont).congr fun t _ ↦ ?_
        dsimp only [Pi.sub_apply, u]
        rw [← Wkp.firstOrderL_apply, map_sub, Wkp.firstOrderL_apply, Wkp.firstOrderL_apply]
      exact ((W1p.gradientL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
        (p := 2)).continuous.comp_continuousOn hfo_c).congr fun t _ ↦ (W1p.gradientL_apply _).symm
    have hθ_c : ContinuousOn (fun t ↦ W1p.value (θ t)) (Icc 0 T) := by
      refine (hθ₁_cont.sub hθ₂_cont).congr fun t _ ↦ ?_
      dsimp only [Pi.sub_apply, θ]
      rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
    exact continuousOn_const.mul ((hut_c.norm.pow 2).add (hu_c.norm.pow 2) |>.add
      (hθ_c.norm.pow 2))
  let K : ℝ := 2 * max (8 * μ ^ 2 * M_ut1 ^ 2 + 1 / 8)
    (2 * μ ^ 2 + 2 * (μ * sobolevIntervalConst (b - a) * C_2) ^ 2 + 2 * μ ^ 2 * M_θ2 ^ 2)
  have hK_nn : 0 ≤ K := by positivity
  have hθ_ftc : ∀ t ∈ Icc 0 T,
      W1p.value (θ t) = (0 : Lp ℝ 2 (volume.restrict (Ioo a b))) + ∫ s in (0 : ℝ)..t, θ_t s := by
    intro t ht
    have hi1 : IntervalIntegrable θ_t₁ volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
        ((hθt₁_lp.integrable one_le_two).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
    have hi2 : IntervalIntegrable θ_t₂ volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
        ((hθt₂_lp.integrable one_le_two).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
    have hv_sub : W1p.value (θ t) = W1p.value (θ₁ t) - W1p.value (θ₂ t) := by
      dsimp only [θ]; rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
    rw [zero_add, hv_sub, hθ₁_ftc t ht, hθ₂_ftc t ht,
      add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi2]
  have hθ_mem : MemLp θ_t 2 (volume.restrict (Ioo 0 T)) := hθt₁_lp.sub hθt₂_lp
  have hθ_en : ∀ t ∈ Icc 0 T, (1 / 2 : ℝ) * ‖W1p.value (θ t)‖ ^ 2 =
      ∫ s in (0 : ℝ)..t, ⟪θ_t s, W1p.value (θ s)⟫_ℝ := fun t ht ↦ by
    have hn := half_norm_sq_bochner_primitive_eq hT.le 0 hθ_mem ht
    rw [← hθ_ftc t ht, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] at hn
    have heq : ∫ s in (0 : ℝ)..t, ⟪θ_t s, (0 : Lp ℝ 2 (volume.restrict (Ioo a b))) +
        ∫ r in (0 : ℝ)..s, θ_t r⟫_ℝ = ∫ s in (0 : ℝ)..t, ⟪θ_t s, W1p.value (θ s)⟫_ℝ := by
      refine intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le ht.1] at hs
      rw [hθ_ftc s ⟨hs.1.le, hs.2.trans ht.2⟩]
    rwa [heq] at hn
  have hθ_val_mem : MemLp (fun s ↦ W1p.value (θ s)) 2 (volume.restrict (Ioo 0 T)) :=
    ((W1p.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2)).comp_memLp'
      ((hθ₁_lp.sub hθ₂_lp).mono_exponent le_top)).ae_eq
      (.of_forall fun _ ↦ W1p.valueL_apply _)
  have hut_val_mem : MemLp (fun s ↦ W1p.value (u_t s).1) 2 (volume.restrict (Ioo 0 T)) := by
    let subL : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ]
        W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
      (w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2).subtypeL
    exact ((W1p.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
      (p := 2)).comp subL |>.comp_memLp' ((hut₁_lp.sub hut₂_lp).mono_exponent le_top)).ae_eq
      (.of_forall fun s ↦ by
        dsimp only [u_t, Function.comp_apply, Pi.sub_apply]
        rw [ContinuousLinearMap.comp_apply, W1p.valueL_apply]; rfl)
  have hθ_grad_mem : MemLp (fun s ↦ W1p.gradient (θ s)) 2 (volume.restrict (Ioo 0 T)) :=
    ((W1p.gradientL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
      (p := 2)).comp_memLp' ((hθ₁_lp.sub hθ₂_lp).mono_exponent le_top)).ae_eq
      (.of_forall fun _ ↦ W1p.gradientL_apply _)
  let g_ext : ℝ → ℝ := fun s ↦ E (projIcc 0 T hT.le s)
  have hg_cont : Continuous g_ext :=
    hE_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (projIcc 0 T hT.le s).2
  let Z : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g_ext s
  have hZ_cont : ContinuousOn Z (Icc 0 T) :=
    (intervalIntegral.continuous_primitive
      (fun a b ↦ hg_cont.intervalIntegrable a b) 0).continuousOn
  have hZ_der : ∀ t ∈ Ico 0 T, HasDerivWithinAt Z (g_ext t) (Ici t) t := fun t _ ↦
    (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt).hasDerivWithinAt
  have hE_int_le : ∀ t ∈ Icc 0 T, E t ≤ K * Z t := fun t ht ↦ by
    have hZ_eq : Z t = ∫ s in Ioo 0 t, E s := by
      dsimp only [Z]
      rw [intervalIntegral_eq_setIntegral_Ioo_uq ht.1]
      refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
      dsimp only [g_ext]
      rw [projIcc_of_mem hT.le ⟨hs.1.le, hs.2.le.trans ht.2⟩]
    let f_lhs : ℝ → ℝ := fun s ↦ μ * ⟪W1p.gradient (θ s), W1p.value (u_t s).1⟫_ℝ
    let f_rhs : ℝ → ℝ := fun s ↦ ⟪θ_t s, W1p.value (θ s)⟫_ℝ
    have hi_flhs : Integrable f_lhs (volume.restrict (Ioo 0 t)) :=
      (((hθ_grad_mem.integrable_inner hut_val_mem).const_mul μ).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
    have hi_frhs : Integrable f_rhs (volume.restrict (Ioo 0 t)) :=
      ((hθ_mem.integrable_inner hθ_val_mem).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
    have hE_eq : E t = ∫ s in Ioo 0 t, (f_lhs s + f_rhs s) := by
      rw [integral_add hi_flhs hi_frhs, ← intervalIntegral_eq_setIntegral_Ioo_uq ht.1,
        ← intervalIntegral_eq_setIntegral_Ioo_uq ht.1]
      dsimp only [E, f_lhs, f_rhs]
      linarith [hmom_id t ht, hθ_en t ht]
    have hi_KE : Integrable (fun s ↦ K * E s) (volume.restrict (Ioo 0 t)) :=
      ((hE_cont.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self).const_mul K
    rw [hE_eq, hZ_eq, ← MeasureTheory.integral_const_mul]
    refine integral_mono_ae (hi_flhs.add hi_frhs) hi_KE ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hent_ae] with s hs_oo hs_ent
    have hs : s ∈ Icc 0 T := ⟨hs_oo.1.le, hs_oo.2.le.trans ht.2⟩
    have hut1_linf : ∀ x : Icc a b, |W1p.intervalRepresentativeL hab (u_t₁ s).1 x| ≤ M_ut1 :=
      fun x ↦ (hlinf₁ s hs x).2.1.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hC21)) hC11)
    have hθ2_linf : ∀ x : Icc a b, |W1p.intervalRepresentativeL hab (θ₂ s) x| ≤ M_θ2 :=
      fun x ↦ (hlinf₂ s hs x).2.2.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hC22)) hC12)
    have hbd_s := energy_deriv_bound_at hab hC2_nn (θ₂ s) (θ s) (u_t₁ s) (u_t s)
      rfl hs_ent hut1_linf hθ2_linf ((W1p.norm_gradient_le _).trans (hsob₂ s hs).2.2)
    have hK_a : 8 * μ ^ 2 * M_ut1 ^ 2 + 1 / 8 ≤ (1 / 2 : ℝ) * K := by
      dsimp only [K]; linarith [le_max_left (8 * μ ^ 2 * M_ut1 ^ 2 + 1 / 8)
        (2 * μ ^ 2 + 2 * (μ * sobolevIntervalConst (b - a) * C_2) ^ 2 + 2 * μ ^ 2 * M_θ2 ^ 2)]
    have hK_b : 2 * μ ^ 2 + 2 * (μ * sobolevIntervalConst (b - a) * C_2) ^ 2 +
        2 * μ ^ 2 * M_θ2 ^ 2 ≤ (1 / 2 : ℝ) * K := by
      dsimp only [K]; linarith [le_max_right (8 * μ ^ 2 * M_ut1 ^ 2 + 1 / 8)
        (2 * μ ^ 2 + 2 * (μ * sobolevIntervalConst (b - a) * C_2) ^ 2 + 2 * μ ^ 2 * M_θ2 ^ 2)]
    calc f_lhs s + f_rhs s
        ≤ (8 * μ ^ 2 * M_ut1 ^ 2 + 1 / 8) * ‖W1p.value (θ s)‖ ^ 2 +
            (2 * μ ^ 2 + 2 * (μ * sobolevIntervalConst (b - a) * C_2) ^ 2 +
              2 * μ ^ 2 * M_θ2 ^ 2) * ‖W1p.value (u_t s).1‖ ^ 2 := hbd_s
      _ ≤ ((1 / 2 : ℝ) * K) * ‖W1p.value (θ s)‖ ^ 2 +
            ((1 / 2 : ℝ) * K) * ‖W1p.value (u_t s).1‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hK_a (sq_nonneg _))
            (mul_le_mul_of_nonneg_right hK_b (sq_nonneg _))
      _ ≤ K * E s := by
          dsimp only [E]
          linarith [mul_nonneg hK_nn (sq_nonneg ‖W1p.gradient (Wkp.firstOrder 1 (u s))‖)]
  have hZ_zero : ∀ t ∈ Icc 0 T, Z t = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hZ_cont hZ_der
      (by simp [Z]) fun t ht ↦ by
      have htIcc : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
      have hg_eq : g_ext t = E t := by dsimp only [g_ext]; rw [projIcc_of_mem hT.le htIcc]
      have hZ_nn : 0 ≤ Z t := by
        dsimp only [Z]
        rw [intervalIntegral_eq_setIntegral_Ioo_uq ht.1]
        exact integral_nonneg fun s ↦ hE_nn _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg_eq ▸ hE_nn t),
        abs_of_nonneg hZ_nn, hg_eq]
      exact hE_int_le t htIcc
  have hE_zero : ∀ t ∈ Icc 0 T, E t = 0 := fun t ht ↦ by
    have hle := hE_int_le t ht
    rw [hZ_zero t ht, mul_zero] at hle
    exact le_antisymm hle (hE_nn t)
  have hall : ∀ t ∈ Icc 0 T, u₁ t = u₂ t ∧ u_t₁ t = u_t₂ t ∧ θ₁ t = θ₂ t := by
    have hut_θ : ∀ t ∈ Icc 0 T, u_t₁ t = u_t₂ t ∧ θ₁ t = θ₂ t := fun t ht ↦ by
      have hEt := hE_zero t ht
      dsimp only [E] at hEt
      obtain ⟨h_ut_n, h_θ_n⟩ := half_sum_three_sq_eq_zero_uq hEt
      have hut_val : W1p.value (u_t t).1 = 0 := norm_eq_zero.mp h_ut_n
      have hθ_val : W1p.value (θ t) = 0 := norm_eq_zero.mp h_θ_n
      constructor
      · refine Subtype.ext (W1p.ext_value ?_)
        have hsub : W1p.value (u_t₁ t).1 - W1p.value (u_t₂ t).1 = 0 := by
          rw [← W1p.valueL_apply, ← W1p.valueL_apply, ← map_sub, W1p.valueL_apply]
          exact hut_val
        exact sub_eq_zero.mp hsub
      · have hsub : W1p.value (θ₁ t) - W1p.value (θ₂ t) = 0 := by
          rw [← W1p.valueL_apply, ← W1p.valueL_apply, ← map_sub, W1p.valueL_apply]
          exact hθ_val
        exact W1p.ext_value (sub_eq_zero.mp hsub)
    intro t ht
    refine ⟨?_, (hut_θ t ht).1, (hut_θ t ht).2⟩
    apply Wkp.ext_lowerOrder 1
    rw [← Wkp.firstOrder_one, ← Wkp.firstOrder_one, hu₁_ftc t ht, hu₂_ftc t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    rw [(hut_θ s ⟨hs.1, hs.2.trans ht.2⟩).1]
  refine ⟨hall, ?_, ?_⟩
  · exact ae_zero_of_bochner_primitive_eq hT
      (hutt₁_lp.mono_exponent le_top) (hutt₂_lp.mono_exponent le_top)
      hut₁_ftc hut₂_ftc fun t ht ↦ by rw [(hall t ht).2.1]
  · exact ae_zero_of_bochner_primitive_eq hT hθt₁_lp hθt₂_lp
      hθ₁_ftc hθ₂_ftc fun t ht ↦ by rw [(hall t ht).2.2]

/-- **Remark 4.5 (`T`-independent exponential `L^\infty` bounds for arbitrary solutions):**
For fixed regular positive initial data `(u₀, v₀, θ₀)`, there exist constants `C₁, C₂ ≥ 0`
independent of `T > 0` such that every `IsWeakSolution1D` solution `(u, u_t, u_tt, θ, θ_t)` on
`[0, T]` satisfies
`‖u(t, ·)‖_{L^\infty}, ‖u_t(t, ·)‖_{L^\infty}, ‖θ(t, ·)‖_{L^\infty} ≤ C₁ exp(C₂ t)`
for all `t ∈ [0, T]` and `x ∈ [a, b]`. -/
theorem weak_solution_linfty_bounds_uniform {a b μ : ℝ} (hab : a < b)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hdata : IsInitialDataRegular1D a b hab u₀ θ₀) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {T : ℝ}, 0 < T →
        ∀ {u : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
          {u_t : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
          {u_tt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
          {θ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
          {θ_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))},
          IsWeakSolution1D a b T μ hab u₀ v₀ θ₀ u u_t u_tt θ θ_t →
          ∀ t ∈ Icc 0 T, ∀ x : Icc a b,
            |W1p.intervalRepresentativeL hab (Wkp.firstOrder 1 (u t)) x| ≤ C₁ * Real.exp (C₂ * t) ∧
            |W1p.intervalRepresentativeL hab (u_t t).1 x| ≤ C₁ * Real.exp (C₂ * t) ∧
            |W1p.intervalRepresentativeL hab (θ t) x| ≤ C₁ * Real.exp (C₂ * t) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbd⟩ :=
    exists_weak_solution_linfty_bounds_uniform (v₀ := v₀) (μ := μ) hab hdata
  refine ⟨C₁, C₂, hC₁, hC₂, fun {T} hT {u u_t u_tt θ θ_t} hsol t ht x ↦ ?_⟩
  obtain ⟨u', u_t', u_tt', θ', θ_t', hsol', hbd'⟩ := hbd hT
  have huniq := (unique_weak_solution_1d hab hT hsol hsol').1 t ht
  rw [huniq.1, huniq.2.1, huniq.2.2]
  exact hbd' t ht x

/-- **Section 4.3, Theorem 4.6:** Every `IsWeakSolution1D` solution has
uniformly strictly positive temperature `θ(t, x) ≥ θ_hat > 0` for all `(t, x) ∈ [0, T] × [a, b]`,
obtained by uniqueness against the positive solution from `exists_positive_weak_solution_1d`. -/
theorem weak_solution_temperature_positivity {a b T μ : ℝ} (hab : a < b) (hT : 0 < T)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u_tt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {θ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hsol : IsWeakSolution1D a b T μ hab u₀ v₀ θ₀ u u_t u_tt θ θ_t) :
    ∃ θ_hat : ℝ, 0 < θ_hat ∧
      ∀ t ∈ Icc 0 T, ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab (θ t) x := by
  obtain ⟨u', u_t', u_tt', θ', θ_t', θ_hat, hsol', hθ_pos, hpos⟩ :=
    exists_positive_weak_solution_1d (μ := μ) hab hT hsol.1
  have huniq := (unique_weak_solution_1d hab hT hsol hsol').1
  refine ⟨θ_hat, hθ_pos, fun t ht x ↦ ?_⟩
  rw [(huniq t ht).2.2]
  exact hpos t ht x

/-- **Main Theorem (Theorem 1.3):** For any `a < b`, `T > 0`, `μ : ℝ`,
and regular strictly positive initial data `(u₀, v₀, θ₀)`, there exists a unique global-in-time
solution `(u, u_t, u_tt, θ, θ_t)` in the sense of Definition 1.2 (`IsWeakSolution1D`) with
uniformly strictly positive temperature `θ(t, x) ≥ θ_hat > 0` on `[0, T] × [a, b]`. -/
theorem main_theorem_1d {a b T μ : ℝ} (hab : a < b) (hT : 0 < T)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hdata : IsInitialDataRegular1D a b hab u₀ θ₀) :
    ∃ (u : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
      (u_t : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (u_tt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
      (θ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (θ_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
      (θ_hat : ℝ),
      IsWeakSolution1D a b T μ hab u₀ v₀ θ₀ u u_t u_tt θ θ_t ∧
      0 < θ_hat ∧
      (∀ t ∈ Icc 0 T, ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab (θ t) x) ∧
      (∀ u' u_t' u_tt' θ' θ_t',
        IsWeakSolution1D a b T μ hab u₀ v₀ θ₀ u' u_t' u_tt' θ' θ_t' →
        (∀ t ∈ Icc 0 T, u' t = u t ∧ u_t' t = u_t t ∧ θ' t = θ t) ∧
        u_tt' =ᵐ[volume.restrict (Ioo 0 T)] u_tt ∧
        θ_t' =ᵐ[volume.restrict (Ioo 0 T)] θ_t) := by
  obtain ⟨u, u_t, u_tt, θ, θ_t, θ_hat, hsol, hθ_pos, hpos⟩ :=
    exists_positive_weak_solution_1d (μ := μ) hab hT hdata
  exact ⟨u, u_t, u_tt, θ, θ_t, θ_hat, hsol, hθ_pos, hpos, fun _ _ _ _ _ hsol' ↦
    unique_weak_solution_1d hab hT hsol' hsol⟩

end Papers.arxiv_2303_12522
