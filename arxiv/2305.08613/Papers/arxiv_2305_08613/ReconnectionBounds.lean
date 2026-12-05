module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Iakunin, Luis Vega, "Reconnection of
   infinitely thin antiparallel vortices and coherent structures", arXiv:2305.08613,
   https://arxiv.org/abs/2305.08613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.PfaffExtension
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2305_08613.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.BetaEuler
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reconnection Inclination and Maximal Separation Bounds

This module formalizes Paragraph 5 of Section 4 of Iakunin and Vega (`arXiv:2305.08613v2`) under
standard Lean axioms:

1. **Exact hypergeometric antiderivative**: closed-form evaluation of
   `∫ w in 0..u, (w² + r_c²)^{ε / 2}` via `Real.ordinaryHypergeometricPfaff` across all real `u`.
2. **General and power-law reconnection inclination bounds**: lower bounds on
   `sup_{s ∈ (s₀, s₁)} |T₁(s)| / ‖T(s)‖` in terms of `Real.ordinaryHypergeometricPfaff`, Gauss's
   `ordinaryHypergeometric` series when `|x₁| < r_c`, and the `r_c = 0` power-law regime.
3. **Crow half-wavelength inclination and separation bounds**: sharp threshold
   `0 < s ≤ π b / √ε` for lower bound
   `√ε / ((1 + ε) π) ≤ sup_{q ∈ (0, s)} |T₁(q)| / ‖T(q)‖` and upper bound
   `x₁(s) ≤ b ((1 + ε) π / √ε)^{1 / (1 + ε)}`, together with a smooth three-dimensional helical
   filament curve jointly witnessing all hypotheses, plus compiling counterexamples for strictly
   unstable Crow half-wavelengths `s > π b / √ε`.

## Main declarations

* `integral_rpow_add_sq_eq_ordinaryHypergeometricPfaff`
* `general_inclination_integral_le_sSup`, `general_inclination_hypergeometric_le_integral`,
  `general_inclination_lower_bound`, `general_inclination_lower_bound_ordinaryHypergeometric`
* `simplified_inclination_lower_bound`
* `crow_halfWavelength_inclination_lower_bound`, `crow_halfWavelength_separation_upper_bound`
* `errata_crow_halfWavelength_bounds_counterexample`
* `reconnectionWitnessCurve`, `reconnectionBounds_smooth_witness`

## Source correspondence

* `analysis.tex` (`arXiv:2305.08613v2`), lines 178–211:
  `\label{eq:general_estimation}`, `\label{eq:simplified_estimation}`,
  `\label{eq:final_estimate}`, line 210.

## Formalization notes

* `analysis.tex` (`arXiv:2305.08613v2`), lines 196–211 (`\label{eq:final_estimate}` and line 210):
  substituting `s = λ / 2` from Crow's instability condition `\eqref{eq:crow_waves}`
  (`λ > 2π b / √ε` at `r_c = 0`, i.e., `s > π b / √ε`) reverses the monotonicity needed to deduce
  `√ε / ((1 + ε) π) ≤ sup_{(0, s)} |T₁| / ‖T‖` and `x₁(s) ≤ b ((1 + ε) π / √ε)^{1/(1 + ε)}` from
  `\eqref{eq:simplified_estimation}`. Both inequalities hold for `0 < s ≤ π b / √ε` and fail for
  strictly unstable Crow half-wavelengths `s > π b / √ε`, as witnessed on smooth curves at
  `ε = b = 1` in `errata_crow_halfWavelength_bounds_counterexample`.
-/

public section

namespace Papers.arxiv_2305_08613

section PrivateHelpers

private lemma abs_coord_div_norm_le_one (v : EuclideanSpace ℝ (Fin 3)) : |v 0| / ‖v‖ ≤ 1 := by
  by_cases hv : ‖v‖ = 0
  · simp [hv]
  · have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    rw [div_le_one hpos, ← Real.sqrt_sq (abs_nonneg (v 0)), ← Real.sqrt_sq hpos.le]
    exact Real.sqrt_le_sqrt
      (by rw [sq_abs, norm_sq_vec3]; nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)])

private lemma monotoneOn_firstCoord {s : ℝ} {X : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hX : ContDiffOn ℝ 1 X (Set.Icc 0 s)) (hmono : ∀ q ∈ Set.Ioo 0 s, 0 ≤ deriv X q 0) :
    MonotoneOn (fun q ↦ X q 0) (Set.Icc 0 s) := by
  have hx₁_cd : ContDiffOn ℝ 1 (fun q ↦ X q 0) (Set.Icc 0 s) := (contDiffOn_euclidean.mp hX) 0
  have hd_ioo : ∀ q ∈ Set.Ioo 0 s, HasDerivAt (fun u ↦ X u 0) (deriv X q 0) q := fun q hq ↦
    hasDerivAt_vec3_apply (((hX q (Set.Ioo_subset_Icc_self hq)).contDiffAt
      (Icc_mem_nhds hq.1 hq.2)).differentiableAt one_ne_zero).hasDerivAt 0
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s) hx₁_cd.continuousOn
    (fun q hq ↦ ?_) (fun q hq ↦ ?_)
  · rw [interior_Icc] at hq; exact (hd_ioo q hq).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hq; rw [(hd_ioo q hq).deriv]; exact hmono q hq

end PrivateHelpers

/-! ### Reconnection Inclination and Separation Bounds -/

section ReconnectionBounds

private lemma hasDerivAt_ordinaryHypergeometricPfaff_antideriv (ε : ℝ) {r_c : ℝ}
    (hr : 0 < r_c) (u : ℝ) :
    HasDerivAt (fun w : ℝ ↦
        r_c ^ ε * w *
          Real.ordinaryHypergeometricPfaff (1 / 2) (-ε / 2) (3 / 2) (-w ^ 2 / r_c ^ 2))
      ((u ^ 2 + r_c ^ 2) ^ (ε / 2)) u := by
  let z : ℝ := -u ^ 2 / r_c ^ 2
  have hz_np : z ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg u)) (sq_nonneg r_c)
  have hz : z < 1 / 2 := lt_of_le_of_lt hz_np (by norm_num)
  have hc32 : ∀ n : ℕ, (3 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hc52 : ∀ n : ℕ, (5 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hd_arg : HasDerivAt (fun w : ℝ ↦ -w ^ 2 / r_c ^ 2) (-2 * u / r_c ^ 2) u :=
    ((((hasDerivAt_id u).pow 2).neg).div_const (r_c ^ 2)).congr_deriv
      (by dsimp only [id]; push_cast; ring)
  have hpf0 := Real.hasDerivAt_ordinaryHypergeometricPfaff (1 / 2) (-ε / 2) hc32 hz
  have hd_pf : HasDerivAt (fun w ↦
      Real.ordinaryHypergeometricPfaff (1 / 2) (-ε / 2) (3 / 2) (-w ^ 2 / r_c ^ 2))
      (1 / 2 * (-ε / 2) / (3 / 2) *
        Real.ordinaryHypergeometricPfaff (1 / 2 + 1) (-ε / 2 + 1) (3 / 2 + 1) z *
        (-2 * u / r_c ^ 2)) u := by
    exact HasDerivAt.comp u hpf0 hd_arg
  refine (((hasDerivAt_id u).const_mul (r_c ^ ε)).mul hd_pf).congr_deriv ?_
  have h1z_pos : 0 < 1 - z := by linarith
  have hw_abs : |z / (z - 1)| < 1 := by
    have hdn : z - 1 < 0 := by linarith
    rw [abs_of_nonneg (div_nonneg_of_nonpos hz_np hdn.le), div_lt_iff_of_neg hdn]; linarith
  let P₁ := ordinaryHypergeometric (-ε / 2) 1 (3 / 2) (z / (z - 1))
  let P₂ := ordinaryHypergeometric (-ε / 2 + 1) 1 (3 / 2 + 1) (z / (z - 1))
  have hp1 : Real.ordinaryHypergeometricPfaff (1 / 2) (-ε / 2) (3 / 2) z =
      (1 - z) ^ (ε / 2) * P₁ := by
    rw [Real.ordinaryHypergeometricPfaff_symm (1 / 2) (-ε / 2) hc32 hz,
      Real.ordinaryHypergeometricPfaff_def]; congr 1 <;> [congr 1; congr 2] <;> ring
  have hpow2 : (1 - z) ^ (-(-ε / 2 + 1)) = (1 - z) ^ (ε / 2) / (1 - z) := by
    rw [show -(-ε / 2 + 1) = ε / 2 - 1 by ring, Real.rpow_sub h1z_pos, Real.rpow_one]
  have hp2 : Real.ordinaryHypergeometricPfaff (1 / 2 + 1) (-ε / 2 + 1) (3 / 2 + 1) z =
      (1 - z) ^ (ε / 2) / (1 - z) * P₂ := by
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num,
      Real.ordinaryHypergeometricPfaff_symm (3 / 2) (-ε / 2 + 1) hc52 hz,
      Real.ordinaryHypergeometricPfaff_def, hpow2]; congr 1; dsimp only [P₂]; congr 1 <;> norm_num
  have hF_diff : P₁ - (-ε / 2 * (z / (z - 1)) / (3 / 2)) * P₂ = 1 := by
    dsimp only [P₁, P₂]
    linarith [Real.ordinaryHypergeometric_one_right_sub_one (-ε / 2)
      (by norm_num : (3 / 2 : ℝ) ≠ 0) hw_abs]
  have hz_alg : r_c ^ ε * 1 * ((1 - z) ^ (ε / 2) * P₁) +
      r_c ^ ε * u * (1 / 2 * (-ε / 2) / (3 / 2) * ((1 - z) ^ (ε / 2) / (1 - z) * P₂) *
        (-2 * u / r_c ^ 2)) =
      r_c ^ ε * (1 - z) ^ (ε / 2) * (P₁ - (-ε / 2 * (z / (z - 1)) / (3 / 2)) * P₂) := by
    have hzn1 : z - 1 ≠ 0 := by linarith
    have hm : r_c ^ ε * u * (1 / 2 * (-ε / 2) / (3 / 2) * ((1 - z) ^ (ε / 2) / (1 - z) * P₂) *
        (-2 * u / r_c ^ 2)) = r_c ^ ε * (1 / 2 * (-ε / 2) / (3 / 2) *
        ((1 - z) ^ (ε / 2) / (1 - z) * P₂) * (2 * z)) := by dsimp only [z]; ring
    rw [hm]; field_simp [h1z_pos.ne', hzn1]; ring
  have h1z_eq : 1 - z = (u ^ 2 + r_c ^ 2) / r_c ^ 2 := by dsimp only [z]; field_simp [hr.ne']; ring
  have hrc2 : (r_c ^ 2) ^ (ε / 2) = r_c ^ ε := by
    rw [← Real.rpow_natCast r_c 2, ← Real.rpow_mul hr.le]; congr 1; push_cast; ring
  dsimp only [id]
  change r_c ^ ε * 1 * Real.ordinaryHypergeometricPfaff (1 / 2) (-ε / 2) (3 / 2) z +
    r_c ^ ε * u * (1 / 2 * (-ε / 2) / (3 / 2) *
      Real.ordinaryHypergeometricPfaff (1 / 2 + 1) (-ε / 2 + 1) (3 / 2 + 1) z *
      (-2 * u / r_c ^ 2)) = _
  rw [hp1, hp2, hz_alg, hF_diff, mul_one, h1z_eq, Real.div_rpow (by positivity) (sq_nonneg r_c),
    hrc2, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hr ε).ne']

/-- **Exact hypergeometric antiderivative** of `(w² + r_c²)^{ε / 2}` for all `ε : ℝ`, `0 < r_c`,
and `u : ℝ`. -/
theorem integral_rpow_add_sq_eq_ordinaryHypergeometricPfaff (ε : ℝ) {r_c : ℝ}
    (hr : 0 < r_c) (u : ℝ) :
    ∫ w in (0 : ℝ)..u, (w ^ 2 + r_c ^ 2) ^ (ε / 2) =
      r_c ^ ε * u * Real.ordinaryHypergeometricPfaff (1 / 2) (-ε / 2) (3 / 2)
        (-u ^ 2 / r_c ^ 2) := by
  have hc : Continuous (fun w : ℝ ↦ (w ^ 2 + r_c ^ 2) ^ (ε / 2)) :=
    ((continuous_id.pow 2).add continuous_const).rpow_const fun _ ↦
      Or.inl (by dsimp only [Pi.add_apply, Pi.pow_apply, id]; positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun w _ ↦ hasDerivAt_ordinaryHypergeometricPfaff_antideriv ε hr w)
    (hc.intervalIntegrable 0 u)]
  simp

private lemma integrableOn_inclinationRatio {s₀ s₁ ε r_c : ℝ}
    {X : ℝ → EuclideanSpace ℝ (Fin 3)} {L₀ : ℝ → ℝ}
    (hs : s₀ < s₁) (hX : ContDiffOn ℝ 1 X (Set.Icc s₀ s₁))
    (hL_pos : ∀ s ∈ Set.Ioo s₀ s₁, 0 < L₀ s) (hr : 0 < r_c)
    (hmod : ∀ s ∈ Set.Ioo s₀ s₁, ‖deriv X s‖ = L₀ s * (X s 0 ^ 2 + r_c ^ 2) ^ (-ε / 2)) :
    MeasureTheory.IntegrableOn (fun s ↦ |deriv X s 0| / ‖deriv X s‖) (Set.Icc s₀ s₁) := by
  have hD : ContinuousOn (deriv X) (Set.Ioo s₀ s₁) :=
    (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) 1).continuous.comp_continuousOn
      (hX.fderivWithin (uniqueDiffOn_Icc hs) (m := 0) (by norm_num)).continuousOn).mono
      Set.Ioo_subset_Icc_self).congr
      fun s hs_m ↦ (derivWithin_of_mem_nhds (Icc_mem_nhds hs_m.1 hs_m.2)).symm
  have hc : ContinuousOn (fun s ↦ |deriv X s 0| / ‖deriv X s‖) (Set.Ioo s₀ s₁) :=
    (((PiLp.continuous_apply 2 _ 0).comp_continuousOn hD).abs).div hD.norm fun s hs_m ↦ by
      rw [hmod s hs_m]
      exact mul_ne_zero (hL_pos s hs_m).ne' (Real.rpow_pos_of_pos (by positivity) _).ne'
  refine MeasureTheory.IntegrableOn.congr_set_ae
    ⟨hc.aestronglyMeasurable measurableSet_Ioo,
      MeasureTheory.HasFiniteIntegral.restrict_of_bounded (C := 1) (by simp) ?_⟩
    MeasureTheory.Ioo_ae_eq_Icc.symm
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with s _
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (norm_nonneg _))]
  exact abs_coord_div_norm_le_one (deriv X s)

/-- First inequality of the general reconnection inclination estimate: the average of
`|T₁| / ‖T‖` over `[s₀, s₁]` is bounded above by its supremum on `(s₀, s₁)`. -/
theorem general_inclination_integral_le_sSup {s₀ s₁ ε r_c : ℝ}
    {X : ℝ → EuclideanSpace ℝ (Fin 3)} {L₀ : ℝ → ℝ}
    (hs : s₀ < s₁) (hX : ContDiffOn ℝ 1 X (Set.Icc s₀ s₁))
    (hL_pos : ∀ s ∈ Set.Ioo s₀ s₁, 0 < L₀ s) (hr : 0 < r_c)
    (hmod : ∀ s ∈ Set.Ioo s₀ s₁, ‖deriv X s‖ = L₀ s * (X s 0 ^ 2 + r_c ^ 2) ^ (-ε / 2)) :
    (s₁ - s₀)⁻¹ * ∫ s in s₀..s₁, |deriv X s 0| / ‖deriv X s‖ ≤
      sSup ((fun s ↦ |deriv X s 0| / ‖deriv X s‖) '' Set.Ioo s₀ s₁) := by
  let f : ℝ → ℝ := fun s ↦ |deriv X s 0| / ‖deriv X s‖
  let M : ℝ := sSup (f '' Set.Ioo s₀ s₁)
  have hbdd : BddAbove (f '' Set.Ioo s₀ s₁) :=
    ⟨1, by rintro _ ⟨s, _, rfl⟩; exact abs_coord_div_norm_le_one (deriv X s)⟩
  have hae : ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.Icc s₀ s₁ → f s ≤ M := by
    filter_upwards [MeasureTheory.Ioo_ae_eq_Icc] with s hs_iff hs_icc
    exact le_csSup hbdd ⟨s, hs_iff.mpr hs_icc, rfl⟩
  have hint_le := intervalIntegral.integral_mono_ae_restrict hs.le
    ((Set.uIcc_of_le hs.le ▸
      integrableOn_inclinationRatio hs hX hL_pos hr hmod).intervalIntegrable)
    (intervalIntegrable_const (c := M)) ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr hae)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hpos : 0 < s₁ - s₀ := sub_pos.mpr hs
  exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hpos.le)).trans_eq
    (inv_mul_cancel_left₀ hpos.ne' M)

/-- Second inequality of the general reconnection inclination estimate: the hypergeometric
antiderivative difference bounds the average of `|T₁| / ‖T‖` from below. -/
theorem general_inclination_hypergeometric_le_integral {s₀ s₁ ε r_c : ℝ}
    {X : ℝ → EuclideanSpace ℝ (Fin 3)} {L₀ : ℝ → ℝ}
    (hs : s₀ < s₁) (hX : ContDiffOn ℝ 1 X (Set.Icc s₀ s₁))
    (hL_cont : ContinuousOn L₀ (Set.Icc s₀ s₁))
    (hL_pos : ∀ s ∈ Set.Ioo s₀ s₁, 0 < L₀ s) (hr : 0 < r_c)
    (hmono : ∀ s ∈ Set.Ioo s₀ s₁, 0 ≤ deriv X s 0)
    (hmod : ∀ s ∈ Set.Ioo s₀ s₁, ‖deriv X s‖ = L₀ s * (X s 0 ^ 2 + r_c ^ 2) ^ (-ε / 2)) :
    (r_c ^ ε * X s₁ 0 *
          Real.ordinaryHypergeometricPfaff (1 / 2) (-ε / 2) (3 / 2) (-X s₁ 0 ^ 2 / r_c ^ 2) -
        r_c ^ ε * X s₀ 0 *
          Real.ordinaryHypergeometricPfaff (1 / 2) (-ε / 2) (3 / 2) (-X s₀ 0 ^ 2 / r_c ^ 2)) /
        ((s₁ - s₀) * sSup ((fun s ↦ |L₀ s|) '' Set.Ioo s₀ s₁)) ≤
      (s₁ - s₀)⁻¹ * ∫ s in s₀..s₁, |deriv X s 0| / ‖deriv X s‖ := by
  let ML : ℝ := sSup ((fun s ↦ |L₀ s|) '' Set.Ioo s₀ s₁)
  have hbdd_L : BddAbove ((fun s ↦ |L₀ s|) '' Set.Ioo s₀ s₁) :=
    (isCompact_Icc.bddAbove_image hL_cont.norm).mono (Set.image_mono Set.Ioo_subset_Icc_self)
  have hmid : (s₀ + s₁) / 2 ∈ Set.Ioo s₀ s₁ := ⟨by linarith, by linarith⟩
  have hML_pos : 0 < ML := lt_of_lt_of_le (hL_pos _ hmid)
    ((le_abs_self _).trans (le_csSup hbdd_L ⟨_, hmid, rfl⟩))
  let F : ℝ → ℝ := fun u ↦
    r_c ^ ε * u * Real.ordinaryHypergeometricPfaff (1 / 2) (-ε / 2) (3 / 2) (-u ^ 2 / r_c ^ 2)
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun u ↦
    (hasDerivAt_ordinaryHypergeometricPfaff_antideriv ε hr u).continuousAt
  have hg_cont : ContinuousOn (fun s ↦ F (X s 0) / ML) (Set.Icc s₀ s₁) :=
    (hF_cont.comp_continuousOn ((contDiffOn_euclidean.mp hX) 0).continuousOn).div_const ML
  have hsub := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hs.le hg_cont
    (g' := fun s ↦ deriv X s 0 * (X s 0 ^ 2 + r_c ^ 2) ^ (ε / 2) / ML)
    (fun s hs_m ↦ by
      have hdX : DifferentiableAt ℝ X s :=
        ((hX s (Set.Ioo_subset_Icc_self hs_m)).contDiffAt
          (Icc_mem_nhds hs_m.1 hs_m.2)).differentiableAt one_ne_zero
      have hdF : HasDerivAt F ((X s 0 ^ 2 + r_c ^ 2) ^ (ε / 2)) (X s 0) :=
        hasDerivAt_ordinaryHypergeometricPfaff_antideriv ε hr (X s 0)
      have hcomp : HasDerivAt (fun q ↦ F (X q 0))
          (deriv X s 0 * (X s 0 ^ 2 + r_c ^ 2) ^ (ε / 2)) s := by
        exact (HasDerivAt.comp s hdF (hasDerivAt_vec3_apply hdX.hasDerivAt 0)).congr_deriv
          (mul_comm _ _)
      exact (hcomp.div_const ML).hasDerivWithinAt)
    (integrableOn_inclinationRatio hs hX hL_pos hr hmod)
    (fun s hs_m ↦ by
      have hLs_pos : 0 < L₀ s := hL_pos s hs_m
      have hrp : 0 < (X s 0 ^ 2 + r_c ^ 2) ^ (ε / 2) := Real.rpow_pos_of_pos (by positivity) _
      rw [abs_of_nonneg (hmono s hs_m), hmod s hs_m, show -ε / 2 = -(ε / 2) by ring,
        Real.rpow_neg (by positivity), show deriv X s 0 / (L₀ s * ((X s 0 ^ 2 + r_c ^ 2) ^
          (ε / 2))⁻¹) = (deriv X s 0 * (X s 0 ^ 2 + r_c ^ 2) ^ (ε / 2)) / L₀ s by
          field_simp [hLs_pos.ne', hrp.ne']]
      exact div_le_div_of_nonneg_left (mul_nonneg (hmono s hs_m) hrp.le) hLs_pos
        ((le_abs_self _).trans (le_csSup hbdd_L ⟨s, hs_m, rfl⟩)))
  rw [← sub_div] at hsub
  have hpos : 0 < s₁ - s₀ := sub_pos.mpr hs
  calc
    (F (X s₁ 0) - F (X s₀ 0)) / ((s₁ - s₀) * ML)
      = (s₁ - s₀)⁻¹ * ((F (X s₁ 0) - F (X s₀ 0)) / ML) := by field_simp [hpos.ne', hML_pos.ne']
    _ ≤ (s₁ - s₀)⁻¹ * ∫ s in s₀..s₁, |deriv X s 0| / ‖deriv X s‖ :=
      mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hpos.le)

/-- **General hypergeometric inclination lower bound** on `(s₀, s₁)` before reconnection. -/
theorem general_inclination_lower_bound {s₀ s₁ ε r_c : ℝ}
    {X : ℝ → EuclideanSpace ℝ (Fin 3)} {L₀ : ℝ → ℝ}
    (hs : s₀ < s₁) (hX : ContDiffOn ℝ 1 X (Set.Icc s₀ s₁))
    (hL_cont : ContinuousOn L₀ (Set.Icc s₀ s₁))
    (hL_pos : ∀ s ∈ Set.Ioo s₀ s₁, 0 < L₀ s) (hr : 0 < r_c)
    (hmono : ∀ s ∈ Set.Ioo s₀ s₁, 0 ≤ deriv X s 0)
    (hmod : ∀ s ∈ Set.Ioo s₀ s₁, ‖deriv X s‖ = L₀ s * (X s 0 ^ 2 + r_c ^ 2) ^ (-ε / 2)) :
    (r_c ^ ε * X s₁ 0 *
          Real.ordinaryHypergeometricPfaff (1 / 2) (-ε / 2) (3 / 2) (-X s₁ 0 ^ 2 / r_c ^ 2) -
        r_c ^ ε * X s₀ 0 *
          Real.ordinaryHypergeometricPfaff (1 / 2) (-ε / 2) (3 / 2) (-X s₀ 0 ^ 2 / r_c ^ 2)) /
        ((s₁ - s₀) * sSup ((fun s ↦ |L₀ s|) '' Set.Ioo s₀ s₁)) ≤
      sSup ((fun s ↦ |deriv X s 0| / ‖deriv X s‖) '' Set.Ioo s₀ s₁) :=
  (general_inclination_hypergeometric_le_integral hs hX hL_cont hL_pos hr hmono hmod).trans
    (general_inclination_integral_le_sSup hs hX hL_pos hr hmod)

/-- Specialization of `general_inclination_lower_bound` to Gauss's `ordinaryHypergeometric`
series when `|X s₀ 0| < r_c` and `|X s₁ 0| < r_c`. -/
theorem general_inclination_lower_bound_ordinaryHypergeometric {s₀ s₁ ε r_c : ℝ}
    {X : ℝ → EuclideanSpace ℝ (Fin 3)} {L₀ : ℝ → ℝ}
    (hs : s₀ < s₁) (hX : ContDiffOn ℝ 1 X (Set.Icc s₀ s₁))
    (hL_cont : ContinuousOn L₀ (Set.Icc s₀ s₁))
    (hL_pos : ∀ s ∈ Set.Ioo s₀ s₁, 0 < L₀ s) (hr : 0 < r_c)
    (hmono : ∀ s ∈ Set.Ioo s₀ s₁, 0 ≤ deriv X s 0)
    (hmod : ∀ s ∈ Set.Ioo s₀ s₁, ‖deriv X s‖ = L₀ s * (X s 0 ^ 2 + r_c ^ 2) ^ (-ε / 2))
    (hs₀ : |X s₀ 0| < r_c) (hs₁ : |X s₁ 0| < r_c) :
    (r_c ^ ε * X s₁ 0 *
          ordinaryHypergeometric (1 / 2) (-ε / 2) (3 / 2) (-X s₁ 0 ^ 2 / r_c ^ 2) -
        r_c ^ ε * X s₀ 0 *
          ordinaryHypergeometric (1 / 2) (-ε / 2) (3 / 2) (-X s₀ 0 ^ 2 / r_c ^ 2)) /
        ((s₁ - s₀) * sSup ((fun s ↦ |L₀ s|) '' Set.Ioo s₀ s₁)) ≤
      sSup ((fun s ↦ |deriv X s 0| / ‖deriv X s‖) '' Set.Ioo s₀ s₁) := by
  have hc32 : ∀ n : ℕ, (3 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have h_eq : ∀ u : ℝ, |u| < r_c →
      Real.ordinaryHypergeometricPfaff (1 / 2) (-ε / 2) (3 / 2) (-u ^ 2 / r_c ^ 2) =
        ordinaryHypergeometric (1 / 2) (-ε / 2) (3 / 2) (-u ^ 2 / r_c ^ 2) := fun u hu ↦ by
    have hsq : u ^ 2 < r_c ^ 2 := by
      rw [← sq_abs u, ← sq_abs r_c, abs_of_pos hr]
      exact pow_lt_pow_left₀ hu (abs_nonneg u) two_ne_zero
    have hnp : -u ^ 2 / r_c ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg u)) (sq_nonneg r_c)
    exact Real.ordinaryHypergeometricPfaff_eq_of_Ioo (1 / 2) (-ε / 2) hc32
      (by rw [lt_div_iff₀ (sq_pos_of_pos hr)]; linarith) (lt_of_le_of_lt hnp (by norm_num))
  rw [← h_eq (X s₁ 0) hs₁, ← h_eq (X s₀ 0) hs₀]
  exact general_inclination_lower_bound hs hX hL_cont hL_pos hr hmono hmod

/-- **Simplified `r_c = 0` power-law inclination bound** on `[0, s]`. -/
theorem simplified_inclination_lower_bound {s ε : ℝ}
    {X : ℝ → EuclideanSpace ℝ (Fin 3)} {L₀ : ℝ → ℝ}
    (hs : 0 < s) (hε : -1 < ε) (hX : ContDiffOn ℝ 1 X (Set.Icc 0 s))
    (hL_cont : ContinuousOn L₀ (Set.Icc 0 s)) (hL_pos : ∀ q ∈ Set.Ioo 0 s, 0 < L₀ q)
    (hX0 : X 0 0 = 0) (hmono : ∀ q ∈ Set.Ioo 0 s, 0 ≤ deriv X q 0)
    (hmod : ∀ q ∈ Set.Ioo 0 s, ‖deriv X q‖ = L₀ q * X q 0 ^ (-ε)) :
    X s 0 ^ (1 + ε) / (s * (1 + ε) * sSup ((fun q ↦ |L₀ q|) '' Set.Ioo 0 s)) ≤
      sSup ((fun q ↦ |deriv X q 0| / ‖deriv X q‖) '' Set.Ioo 0 s) := by
  let x₁ : ℝ → ℝ := fun q ↦ X q 0
  let ML : ℝ := sSup ((fun q ↦ |L₀ q|) '' Set.Ioo 0 s)
  let MT : ℝ := sSup ((fun q ↦ |deriv X q 0| / ‖deriv X q‖) '' Set.Ioo 0 s)
  have h1ε : 0 < 1 + ε := by linarith
  have hbdd_L : BddAbove ((fun q ↦ |L₀ q|) '' Set.Ioo 0 s) :=
    (isCompact_Icc.bddAbove_image hL_cont.norm).mono (Set.image_mono Set.Ioo_subset_Icc_self)
  have hbdd_T : BddAbove ((fun q ↦ |deriv X q 0| / ‖deriv X q‖) '' Set.Ioo 0 s) :=
    ⟨1, by rintro _ ⟨q, _, rfl⟩; exact abs_coord_div_norm_le_one (deriv X q)⟩
  have hmid : s / 2 ∈ Set.Ioo 0 s := ⟨by linarith, by linarith⟩
  have hML_pos : 0 < ML := lt_of_lt_of_le (hL_pos _ hmid)
    ((le_abs_self _).trans (le_csSup hbdd_L ⟨s / 2, hmid, rfl⟩))
  have hMT_nn : 0 ≤ MT := (div_nonneg (abs_nonneg _) (norm_nonneg _)).trans
    (le_csSup hbdd_T ⟨s / 2, hmid, rfl⟩)
  have hx₁_cd : ContDiffOn ℝ 1 x₁ (Set.Icc 0 s) := (contDiffOn_euclidean.mp hX) 0
  have hx₁_hd : ∀ q ∈ Set.Ioo 0 s, HasDerivAt x₁ (deriv X q 0) q := fun q hq ↦
    hasDerivAt_vec3_apply (((hX q (Set.Ioo_subset_Icc_self hq)).contDiffAt
      (Icc_mem_nhds hq.1 hq.2)).differentiableAt one_ne_zero).hasDerivAt 0
  have hx₁_nn : ∀ q ∈ Set.Icc 0 s, 0 ≤ x₁ q := fun q hq ↦
    hX0 ▸ monotoneOn_firstCoord hX hmono ⟨le_rfl, hs.le⟩ hq hq.1
  have hpt0 : ∀ c ∈ Set.Ioo 0 s, x₁ c = 0 → deriv X c 0 = 0 := fun c hc h0 ↦
    IsLocalMin.hasDerivAt_eq_zero
      (by filter_upwards [Icc_mem_nhds hc.1 hc.2] with q hq; rw [h0]; exact hx₁_nn q hq)
      (hx₁_hd c hc)
  have hpt_pos : ∀ c ∈ Set.Ioo 0 s, 0 < x₁ c → deriv X c 0 * x₁ c ^ ε ≤ ML * MT := by
    intro c hc hxc; have hLc := hL_pos c hc
    have h1 : deriv X c 0 * x₁ c ^ ε = L₀ c * (|deriv X c 0| / ‖deriv X c‖) := by
      rw [abs_of_nonneg (hmono c hc), hmod c hc, Real.rpow_neg hxc.le]
      field_simp [hLc.ne', (Real.rpow_pos_of_pos hxc ε).ne']
    exact h1 ▸ mul_le_mul ((le_abs_self _).trans (le_csSup hbdd_L ⟨c, hc, rfl⟩))
      (le_csSup hbdd_T ⟨c, hc, rfl⟩) (div_nonneg (abs_nonneg _) (norm_nonneg _)) hML_pos.le
  have hmain : x₁ s ^ (1 + ε) / (1 + ε) ≤ s * (ML * MT) := by
    by_cases hε0 : 0 ≤ ε
    · let g : ℝ → ℝ := fun q ↦ x₁ q ^ (1 + ε) / (1 + ε)
      have hg_c : ContinuousOn g (Set.Icc 0 s) :=
        (hx₁_cd.continuousOn.rpow_const fun _ _ ↦ Or.inr h1ε.le).div_const _
      have hg_d : ∀ q ∈ Set.Ioo 0 s, HasDerivAt g (deriv X q 0 * x₁ q ^ ε) q := fun q hq ↦ by
        refine (((hx₁_hd q hq).rpow_const (p := 1 + ε)
          (Or.inr (by linarith))).div_const _).congr_deriv ?_
        rw [show 1 + ε - 1 = ε by ring]; field_simp [h1ε.ne']
      obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope g _ hs hg_c hg_d
      have hbd : deriv X c 0 * x₁ c ^ ε ≤ ML * MT := by
        rcases (hx₁_nn c (Set.Ioo_subset_Icc_self hc)).eq_or_lt with h0 | hp
        · rw [hpt0 c hc h0.symm, zero_mul]; exact mul_nonneg hML_pos.le hMT_nn
        · exact hpt_pos c hc hp
      rw [hsl, sub_zero, div_le_iff₀ hs] at hbd; dsimp only [g, x₁] at hbd
      rwa [hX0, Real.zero_rpow h1ε.ne', zero_div, sub_zero, mul_comm] at hbd
    · push Not at hε0
      have hδ_bd : ∀ δ ∈ Set.Ioi (0 : ℝ),
          ((x₁ s + δ) ^ (1 + ε) - δ ^ (1 + ε)) / (1 + ε) ≤ s * (ML * MT) := by
        intro δ (hδ : 0 < δ)
        let g : ℝ → ℝ := fun q ↦ (x₁ q + δ) ^ (1 + ε) / (1 + ε)
        have hpos : ∀ q ∈ Set.Icc 0 s, 0 < x₁ q + δ := fun q hq ↦ by linarith [hx₁_nn q hq]
        have hg_c : ContinuousOn g (Set.Icc 0 s) :=
          ((hx₁_cd.continuousOn.add continuousOn_const).rpow_const fun q hq ↦
            Or.inl (hpos q hq).ne').div_const _
        have hg_d : ∀ q ∈ Set.Ioo 0 s, HasDerivAt g (deriv X q 0 * (x₁ q + δ) ^ ε) q :=
          fun q hq ↦ by
            refine ((((hx₁_hd q hq).add_const δ).rpow_const (p := 1 + ε)
              (Or.inl (hpos q (Set.Ioo_subset_Icc_self hq)).ne')).div_const _).congr_deriv ?_
            rw [show 1 + ε - 1 = ε by ring]; field_simp [h1ε.ne']
        obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope g _ hs hg_c hg_d
        have hbd : deriv X c 0 * (x₁ c + δ) ^ ε ≤ ML * MT := by
          rcases (hx₁_nn c (Set.Ioo_subset_Icc_self hc)).eq_or_lt with h0 | hp
          · rw [hpt0 c hc h0.symm, zero_mul]; exact mul_nonneg hML_pos.le hMT_nn
          · exact (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hp (by linarith) hε0.le) (hmono c hc)).trans
              (hpt_pos c hc hp)
        rw [hsl, sub_zero, div_le_iff₀ hs] at hbd; dsimp only [g, x₁] at hbd
        rwa [hX0, zero_add, ← sub_div, mul_comm] at hbd
      have ht1 : Filter.Tendsto (fun δ : ℝ ↦ (x₁ s + δ) ^ (1 + ε))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((x₁ s + 0) ^ (1 + ε))) :=
        (((Real.continuous_rpow_const h1ε.le).comp
          (continuous_const.add continuous_id)).tendsto 0).mono_left nhdsWithin_le_nhds
      have ht2 : Filter.Tendsto (fun δ : ℝ ↦ δ ^ (1 + ε))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) ^ (1 + ε))) :=
        ((Real.continuous_rpow_const h1ε.le).tendsto 0).mono_left nhdsWithin_le_nhds
      have ht := (ht1.sub ht2).div_const (1 + ε)
      rw [add_zero, Real.zero_rpow h1ε.ne', sub_zero] at ht
      exact le_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin hδ_bd)
  rw [div_le_iff₀ (by positivity : 0 < s * (1 + ε) * ML)]
  have hlim' := mul_le_mul_of_nonneg_right hmain h1ε.le
  rw [div_mul_cancel₀ _ h1ε.ne'] at hlim'; linarith

/-- **Crow half-wavelength inclination lower bound** (sharp range `0 < s ≤ π b / √ε`):
for `0 < ε`, `0 < b`, `0 < s ≤ π b / √ε`, `sup_{(0, s)} |L₀| = b^ε`, and `b ≤ x₁(s)`,
`√ε / ((1 + ε) π) ≤ sup_{q ∈ (0, s)} |T₁(q)| / ‖T(q)‖`. -/
theorem crow_halfWavelength_inclination_lower_bound {s ε b : ℝ}
    {X : ℝ → EuclideanSpace ℝ (Fin 3)} {L₀ : ℝ → ℝ}
    (hε : 0 < ε) (hb : 0 < b) (hs_pos : 0 < s) (hs_le : s ≤ Real.pi * b / Real.sqrt ε)
    (hX : ContDiffOn ℝ 1 X (Set.Icc 0 s)) (hL_cont : ContinuousOn L₀ (Set.Icc 0 s))
    (hL_pos : ∀ q ∈ Set.Ioo 0 s, 0 < L₀ q)
    (hL_sup : sSup ((fun q ↦ |L₀ q|) '' Set.Ioo 0 s) = b ^ ε)
    (hX0 : X 0 0 = 0) (hmono : ∀ q ∈ Set.Ioo 0 s, 0 ≤ deriv X q 0)
    (hmod : ∀ q ∈ Set.Ioo 0 s, ‖deriv X q‖ = L₀ q * X q 0 ^ (-ε)) (hb_le : b ≤ X s 0) :
    Real.sqrt ε / ((1 + ε) * Real.pi) ≤
      sSup ((fun q ↦ |deriv X q 0| / ‖deriv X q‖) '' Set.Ioo 0 s) := by
  have hsqrt : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hs0_pos : 0 < Real.pi * b / Real.sqrt ε := by positivity
  have hsimp := hL_sup ▸ simplified_inclination_lower_bound hs_pos (by linarith) hX hL_cont hL_pos
    hX0 hmono hmod
  have hbp : b ^ (1 + ε) = b * b ^ ε := by rw [add_comm, Real.rpow_add hb, Real.rpow_one]; ring
  have heq : Real.sqrt ε / ((1 + ε) * Real.pi) =
      b ^ (1 + ε) / ((Real.pi * b / Real.sqrt ε) * (1 + ε) * b ^ ε) := by
    rw [hbp]
    field_simp [hb.ne', (Real.rpow_pos_of_pos hb ε).ne', hsqrt.ne', Real.pi_ne_zero,
      (by linarith : 1 + ε ≠ 0)]
  have hden_le : s * (1 + ε) * b ^ ε ≤ (Real.pi * b / Real.sqrt ε) * (1 + ε) * b ^ ε :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hs_le (by linarith)) (Real.rpow_nonneg hb.le _)
  have hfrac_le :
      b ^ (1 + ε) / ((Real.pi * b / Real.sqrt ε) * (1 + ε) * b ^ ε) ≤
        b ^ (1 + ε) / (s * (1 + ε) * b ^ ε) :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg hb.le _) (by positivity) hden_le
  exact (heq ▸ hfrac_le).trans
    ((div_le_div_of_nonneg_right (Real.rpow_le_rpow hb.le hb_le (by linarith))
      (by positivity)).trans hsimp)

/-- **Maximal vortex separation upper bound** (sharp range `0 < s ≤ π b / √ε`):
`x₁(s) ≤ b ((1 + ε) π / √ε)^{1 / (1 + ε)}`. -/
theorem crow_halfWavelength_separation_upper_bound {s ε b : ℝ}
    {X : ℝ → EuclideanSpace ℝ (Fin 3)} {L₀ : ℝ → ℝ}
    (hε : 0 < ε) (hb : 0 < b) (hs_pos : 0 < s) (hs_le : s ≤ Real.pi * b / Real.sqrt ε)
    (hX : ContDiffOn ℝ 1 X (Set.Icc 0 s)) (hL_cont : ContinuousOn L₀ (Set.Icc 0 s))
    (hL_pos : ∀ q ∈ Set.Ioo 0 s, 0 < L₀ q)
    (hL_sup : sSup ((fun q ↦ |L₀ q|) '' Set.Ioo 0 s) = b ^ ε)
    (hX0 : X 0 0 = 0) (hmono : ∀ q ∈ Set.Ioo 0 s, 0 ≤ deriv X q 0)
    (hmod : ∀ q ∈ Set.Ioo 0 s, ‖deriv X q‖ = L₀ q * X q 0 ^ (-ε)) :
    X s 0 ≤ b * ((1 + ε) * Real.pi / Real.sqrt ε) ^ (1 / (1 + ε)) := by
  have hsqrt : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have h1ε : 0 < 1 + ε := by linarith
  have hsimp := hL_sup ▸ simplified_inclination_lower_bound hs_pos (by linarith) hX hL_cont hL_pos
    hX0 hmono hmod
  have hsup_le : sSup ((fun q ↦ |deriv X q 0| / ‖deriv X q‖) '' Set.Ioo 0 s) ≤ 1 :=
    csSup_le ⟨_, ⟨s / 2, ⟨by linarith, by linarith⟩, rfl⟩⟩
      (by rintro _ ⟨q, _, rfl⟩; exact abs_coord_div_norm_le_one (deriv X q))
  have hpow_le : X s 0 ^ (1 + ε) ≤ b ^ (1 + ε) * ((1 + ε) * Real.pi / Real.sqrt ε) := by
    have h1 := (div_le_one (by positivity : 0 < s * (1 + ε) * b ^ ε)).mp (hsimp.trans hsup_le)
    have hbp : b ^ (1 + ε) = b * b ^ ε := by rw [add_comm, Real.rpow_add hb, Real.rpow_one]; ring
    have hs_mul : s * (1 + ε) * b ^ ε ≤ (Real.pi * b / Real.sqrt ε) * (1 + ε) * b ^ ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs_le h1ε.le)
        (Real.rpow_nonneg hb.le _)
    have hrhs : (Real.pi * b / Real.sqrt ε) * (1 + ε) * b ^ ε =
        b ^ (1 + ε) * ((1 + ε) * Real.pi / Real.sqrt ε) := by
      rw [hbp]; field_simp [hsqrt.ne']
    exact h1.trans (hrhs ▸ hs_mul)
  have hxs_nn : 0 ≤ X s 0 :=
    hX0 ▸ monotoneOn_firstCoord hX hmono ⟨le_rfl, hs_pos.le⟩ ⟨hs_pos.le, le_rfl⟩ hs_pos.le
  have hrpow :=
    Real.rpow_le_rpow (Real.rpow_nonneg hxs_nn _) hpow_le (div_nonneg zero_le_one h1ε.le)
  rwa [← Real.rpow_mul hxs_nn, mul_one_div_cancel h1ε.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg hb.le _) (by positivity), ← Real.rpow_mul hb.le,
    mul_one_div_cancel h1ε.ne', Real.rpow_one] at hrpow

/-- **Source-errata counterexample (`analysis.tex`, lines 196–211)**: for the strictly unstable
Crow half-wavelength regime `s > π b / √ε` (`λ > 2π b / √ε` from `\eqref{eq:crow_waves}` at
`r_c = 0`, `ε = 1`, `b = 1`):
1. At `s = 8 > π`, the smooth unit-speed line `X₁(q) = (q / 8, 0, (√63 / 8) q)` with
   `L₀(q) = q / 8` satisfies all hypotheses (`ContDiffOn ℝ 1`, `0 < L₀`, `sup_{(0, 8)} |L₀| = 1`,
   `X₁(0)₁ = 0`, `0 ≤ X₁'₁`, `‖X₁'‖ = L₀ X₁₁⁻¹`, `1 ≤ X₁(8)₁`) yet has
   `sup_{(0, 8)} |T₁| / ‖T‖ = 1 / 8 < 1 / (2π)`, violating `\eqref{eq:final_estimate}`.
2. At `s = 100 > π`, the smooth constant-speed line `X₂(q) = (q / 10, 0, 0)` with
   `L₀(q) = q / 100` satisfies all hypotheses (`sup_{(0, 100)} |L₀| = 1`, `‖X₂'‖ = L₀ X₂₁⁻¹`) yet
   reaches `X₂(100)₁ = 10 > √(2π)`, violating `analysis.tex:210`. -/
theorem errata_crow_halfWavelength_bounds_counterexample :
    let X₁ : ℝ → EuclideanSpace ℝ (Fin 3) := fun q ↦ vec3Mk (q / 8) 0 (Real.sqrt 63 / 8 * q)
    let L₁ : ℝ → ℝ := fun q ↦ q / 8
    let X₂ : ℝ → EuclideanSpace ℝ (Fin 3) := fun q ↦ vec3Mk (q / 10) 0 0
    let L₂ : ℝ → ℝ := fun q ↦ q / 100
    (Real.pi * 1 / Real.sqrt 1 < 8 ∧
      ContDiffOn ℝ 1 X₁ (Set.Icc 0 8) ∧ ContinuousOn L₁ (Set.Icc 0 8) ∧
      (∀ q ∈ Set.Ioo (0 : ℝ) 8, 0 < L₁ q) ∧
      sSup ((fun q ↦ |L₁ q|) '' Set.Ioo (0 : ℝ) 8) = (1 : ℝ) ^ (1 : ℝ) ∧
      X₁ 0 0 = 0 ∧ (∀ q ∈ Set.Ioo (0 : ℝ) 8, 0 ≤ deriv X₁ q 0) ∧
      (∀ q ∈ Set.Ioo (0 : ℝ) 8, ‖deriv X₁ q‖ = L₁ q * X₁ q 0 ^ (-(1 : ℝ))) ∧
      (1 : ℝ) ≤ X₁ 8 0 ∧
      sSup ((fun q ↦ |deriv X₁ q 0| / ‖deriv X₁ q‖) '' Set.Ioo (0 : ℝ) 8) <
        Real.sqrt 1 / ((1 + 1) * Real.pi)) ∧
    (Real.pi * 1 / Real.sqrt 1 < 100 ∧
      ContDiffOn ℝ 1 X₂ (Set.Icc 0 100) ∧ ContinuousOn L₂ (Set.Icc 0 100) ∧
      (∀ q ∈ Set.Ioo (0 : ℝ) 100, 0 < L₂ q) ∧
      sSup ((fun q ↦ |L₂ q|) '' Set.Ioo (0 : ℝ) 100) = (1 : ℝ) ^ (1 : ℝ) ∧
      X₂ 0 0 = 0 ∧ (∀ q ∈ Set.Ioo (0 : ℝ) 100, 0 ≤ deriv X₂ q 0) ∧
      (∀ q ∈ Set.Ioo (0 : ℝ) 100, ‖deriv X₂ q‖ = L₂ q * X₂ q 0 ^ (-(1 : ℝ))) ∧
      (1 : ℝ) * ((1 + 1) * Real.pi / Real.sqrt 1) ^ (1 / (1 + (1 : ℝ))) < X₂ 100 0) := by
  intro X₁ L₁ X₂ L₂
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hderiv₁ : ∀ q : ℝ, deriv X₁ q = vec3Mk (1 / 8) 0 (Real.sqrt 63 / 8) := fun q ↦ by
    have hd0 : HasDerivAt (fun u : ℝ ↦ u / 8) (1 / 8) q :=
      ((hasDerivAt_id q).div_const 8).congr_deriv (by simp)
    have hd2 : HasDerivAt (fun u : ℝ ↦ Real.sqrt 63 / 8 * u) (Real.sqrt 63 / 8) q :=
      ((hasDerivAt_id q).const_mul (Real.sqrt 63 / 8)).congr_deriv (mul_one _)
    exact (hasDerivAt_vec3Mk hd0 (hasDerivAt_const q 0) hd2).deriv
  have hnorm₁ : ∀ q : ℝ, ‖deriv X₁ q‖ = 1 := fun q ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [hderiv₁ q, norm_sq_vec3]; simp only [vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]
    linear_combination (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 63)) / 64
  have hcd₁ : ContDiffOn ℝ 1 X₁ (Set.Icc 0 8) := by
    refine (contDiff_euclidean.mpr fun i ↦ ?_).contDiffOn.of_le le_top
    fin_cases i
    · simpa [X₁] using contDiff_id.div_const (8 : ℝ)
    · simpa [X₁] using contDiff_const (c := (0 : ℝ))
    · simpa [X₁] using (contDiff_const (c := Real.sqrt 63 / 8)).mul contDiff_id
  have hL₁_cont : ContinuousOn L₁ (Set.Icc 0 8) :=
    (continuous_id.div_const 8).continuousOn
  have hbddL₁ : BddAbove ((fun q ↦ |L₁ q|) '' Set.Ioo (0 : ℝ) 8) := ⟨1, by
    rintro _ ⟨q, hq, rfl⟩; dsimp only [L₁]
    rw [abs_of_nonneg (div_nonneg hq.1.le (by norm_num))]; linarith [hq.2]⟩
  have hsupL₁ : sSup ((fun q ↦ |L₁ q|) '' Set.Ioo (0 : ℝ) 8) = (1 : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]; apply le_antisymm
    · refine csSup_le ⟨_, ⟨4, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
      rintro _ ⟨q, hq, rfl⟩; dsimp only [L₁]
      rw [abs_of_nonneg (div_nonneg hq.1.le (by norm_num))]; linarith [hq.2]
    · by_contra hlt; push Not at hlt
      let S := sSup ((fun q ↦ |L₁ q|) '' Set.Ioo (0 : ℝ) 8)
      let q₁ := max (4 : ℝ) (4 + 4 * S)
      have hq₁ : q₁ ∈ Set.Ioo (0 : ℝ) 8 :=
        ⟨by positivity, max_lt (by norm_num) (by linarith)⟩
      have hle := le_csSup hbddL₁ ⟨q₁, hq₁, rfl⟩
      dsimp only [L₁] at hle
      rw [abs_of_nonneg (div_nonneg hq₁.1.le (by norm_num))] at hle
      have hmax : 4 + 4 * S ≤ q₁ := le_max_right _ _
      linarith
  have hsupT₁ :
      sSup ((fun q ↦ |deriv X₁ q 0| / ‖deriv X₁ q‖) '' Set.Ioo (0 : ℝ) 8) = 1 / 8 := by
    have hpt : ∀ q : ℝ, |deriv X₁ q 0| / ‖deriv X₁ q‖ = 1 / 8 := fun q ↦ by
      rw [hnorm₁ q, hderiv₁ q, vec3Mk_apply_zero, div_one, abs_of_nonneg (by norm_num)]
    have himg : (fun q ↦ |deriv X₁ q 0| / ‖deriv X₁ q‖) '' Set.Ioo (0 : ℝ) 8 = {1 / 8} := by
      ext y; constructor
      · rintro ⟨q, _, rfl⟩; exact Set.mem_singleton_iff.mpr (hpt q)
      · rintro rfl; exact ⟨1, ⟨by norm_num, by norm_num⟩, hpt 1⟩
    rw [himg, csSup_singleton]
  have hderiv₂ : ∀ q : ℝ, deriv X₂ q = vec3Mk (1 / 10) 0 0 := fun q ↦ by
    have hd0 : HasDerivAt (fun u : ℝ ↦ u / 10) (1 / 10) q :=
      ((hasDerivAt_id q).div_const 10).congr_deriv (by simp)
    exact (hasDerivAt_vec3Mk hd0 (hasDerivAt_const q 0) (hasDerivAt_const q 0)).deriv
  have hnorm₂ : ∀ q : ℝ, ‖deriv X₂ q‖ = 1 / 10 := fun q ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [hderiv₂ q, norm_sq_vec3]; simp
  have hcd₂ : ContDiffOn ℝ 1 X₂ (Set.Icc 0 100) := by
    refine (contDiff_euclidean.mpr fun i ↦ ?_).contDiffOn.of_le le_top
    fin_cases i
    · simpa [X₂] using contDiff_id.div_const (10 : ℝ)
    · simpa [X₂] using contDiff_const (c := (0 : ℝ))
    · simpa [X₂] using contDiff_const (c := (0 : ℝ))
  have hL₂_cont : ContinuousOn L₂ (Set.Icc 0 100) :=
    (continuous_id.div_const 100).continuousOn
  have hbddL₂ : BddAbove ((fun q ↦ |L₂ q|) '' Set.Ioo (0 : ℝ) 100) := ⟨1, by
    rintro _ ⟨q, hq, rfl⟩; dsimp only [L₂]
    rw [abs_of_nonneg (div_nonneg hq.1.le (by norm_num))]; linarith [hq.2]⟩
  have hsupL₂ : sSup ((fun q ↦ |L₂ q|) '' Set.Ioo (0 : ℝ) 100) = (1 : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]; apply le_antisymm
    · refine csSup_le ⟨_, ⟨50, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
      rintro _ ⟨q, hq, rfl⟩; dsimp only [L₂]
      rw [abs_of_nonneg (div_nonneg hq.1.le (by norm_num))]; linarith [hq.2]
    · by_contra hlt; push Not at hlt
      let S := sSup ((fun q ↦ |L₂ q|) '' Set.Ioo (0 : ℝ) 100)
      let q₁ := max (50 : ℝ) (50 + 50 * S)
      have hq₁ : q₁ ∈ Set.Ioo (0 : ℝ) 100 :=
        ⟨by positivity, max_lt (by norm_num) (by linarith)⟩
      have hle := le_csSup hbddL₂ ⟨q₁, hq₁, rfl⟩
      dsimp only [L₂] at hle
      rw [abs_of_nonneg (div_nonneg hq₁.1.le (by norm_num))] at hle
      have hmax : 50 + 50 * S ≤ q₁ := le_max_right _ _
      linarith
  refine ⟨⟨by simp; linarith, hcd₁, hL₁_cont, fun q hq ↦ div_pos hq.1 (by norm_num),
      hsupL₁, by simp [X₁], fun q _ ↦ by rw [hderiv₁ q]; norm_num,
      fun q hq ↦ by
        rw [hnorm₁ q, Real.rpow_neg_one]; dsimp only [L₁, X₁]
        simp only [vec3Mk_apply_zero]; field_simp [hq.1.ne'],
      by simp [X₁], ?_⟩,
    ⟨by simp; linarith, hcd₂, hL₂_cont, fun q hq ↦ div_pos hq.1 (by norm_num),
      hsupL₂, by simp [X₂], fun q _ ↦ by rw [hderiv₂ q]; norm_num,
      fun q hq ↦ by
        rw [hnorm₂ q, Real.rpow_neg_one]; dsimp only [L₂, X₂]
        simp only [vec3Mk_apply_zero]; field_simp [hq.1.ne']; norm_num, ?_⟩⟩
  · rw [hsupT₁, Real.sqrt_one, one_add_one_eq_two, div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  · rw [Real.sqrt_one, one_add_one_eq_two, one_mul, div_one, one_div]
    have hx2 : X₂ 100 0 = 10 := by simp [X₂]; norm_num
    rw [hx2]
    have hlt100 : 2 * Real.pi < (10 : ℝ) ^ (2 : ℝ) := by
      have : 2 * Real.pi < 100 := by linarith
      simpa [show (10 : ℝ) ^ (2 : ℝ) = 100 by norm_num] using this
    exact (Real.rpow_lt_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 2)).mp
      (by simpa [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] using hlt100)

/-- Concrete smooth three-dimensional helical filament curve
`X(q) = (sin(q / 2), 1 - cos(q / 2), (√3 / 2) q)` witnessing all reconnection bounds on
`[0, π]`. -/
noncomputable def reconnectionWitnessCurve (q : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3Mk (Real.sin (q / 2)) (1 - Real.cos (q / 2)) (Real.sqrt 3 / 2 * q)

/-- Definitional unfolding of `reconnectionWitnessCurve`. -/
lemma reconnectionWitnessCurve_def (q : ℝ) :
    reconnectionWitnessCurve q =
      vec3Mk (Real.sin (q / 2)) (1 - Real.cos (q / 2)) (Real.sqrt 3 / 2 * q) := by rfl

/-- **Joint intended-domain non-vacuity witness**: `reconnectionWitnessCurve` is `C^∞`, has unit
speed everywhere, jointly inhabits all hypotheses of `general_inclination_lower_bound`,
`general_inclination_lower_bound_ordinaryHypergeometric` (`ε = 1`, `r_c = 2`, `[0, π]`),
`simplified_inclination_lower_bound`, `crow_halfWavelength_inclination_lower_bound`, and
`crow_halfWavelength_separation_upper_bound` (`ε = 1`, `b = 1`, `s = π`), and satisfies their
conclusions. -/
theorem reconnectionBounds_smooth_witness :
    ContDiff ℝ ⊤ reconnectionWitnessCurve ∧
    (∀ q : ℝ, ‖deriv reconnectionWitnessCurve q‖ = 1) ∧
    reconnectionWitnessCurve 0 0 = 0 ∧
    reconnectionWitnessCurve Real.pi 0 = 1 ∧
    sSup ((fun q ↦ |Real.sin (q / 2)|) '' Set.Ioo 0 Real.pi) = (1 : ℝ) ^ (1 : ℝ) ∧
    Real.sqrt 1 / ((1 + 1) * Real.pi) ≤
      sSup ((fun q ↦ |deriv reconnectionWitnessCurve q 0| /
        ‖deriv reconnectionWitnessCurve q‖) '' Set.Ioo 0 Real.pi) ∧
    reconnectionWitnessCurve Real.pi 0 ≤
      1 * ((1 + 1) * Real.pi / Real.sqrt 1) ^ (1 / (1 + (1 : ℝ))) ∧
    ((2 : ℝ) ^ (1 : ℝ) * reconnectionWitnessCurve Real.pi 0 *
          ordinaryHypergeometric (1 / 2) (-(1 : ℝ) / 2) (3 / 2)
            (-reconnectionWitnessCurve Real.pi 0 ^ 2 / 2 ^ 2) -
        (2 : ℝ) ^ (1 : ℝ) * reconnectionWitnessCurve 0 0 *
          ordinaryHypergeometric (1 / 2) (-(1 : ℝ) / 2) (3 / 2)
            (-reconnectionWitnessCurve 0 0 ^ 2 / 2 ^ 2)) /
        ((Real.pi - 0) * sSup ((fun q ↦ |(Real.sin (q / 2) ^ 2 + 4) ^ (1 / 2 : ℝ)|) ''
          Set.Ioo 0 Real.pi)) ≤
      sSup ((fun q ↦ |deriv reconnectionWitnessCurve q 0| /
        ‖deriv reconnectionWitnessCurve q‖) '' Set.Ioo 0 Real.pi) := by
  have hcd : ContDiff ℝ ⊤ reconnectionWitnessCurve := by
    refine contDiff_euclidean.mpr fun i ↦ ?_
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · rw [show (fun x ↦ reconnectionWitnessCurve x 0) = fun x ↦ Real.sin (x / 2) from
        funext fun x ↦ by simp [reconnectionWitnessCurve_def]]
      exact Real.contDiff_sin.comp (contDiff_id.div_const 2)
    · rw [show (fun x ↦ reconnectionWitnessCurve x 1) = fun x ↦ 1 - Real.cos (x / 2) from
        funext fun x ↦ by simp [reconnectionWitnessCurve_def]]
      exact (contDiff_const (c := (1 : ℝ))).sub (Real.contDiff_cos.comp (contDiff_id.div_const 2))
    · rw [show (fun x ↦ reconnectionWitnessCurve x 2) = fun x ↦ Real.sqrt 3 / 2 * x from
        funext fun x ↦ by simp [reconnectionWitnessCurve_def]]
      exact (contDiff_const (c := Real.sqrt 3 / 2)).mul contDiff_id
  have hderiv : ∀ q : ℝ, deriv reconnectionWitnessCurve q =
      vec3Mk (Real.cos (q / 2) / 2) (Real.sin (q / 2) / 2) (Real.sqrt 3 / 2) := fun q ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ Real.sin (u / 2)) (Real.cos (q / 2) / 2) q :=
      (((hasDerivAt_id q).div_const 2).sin).congr_deriv (by dsimp only [id]; ring)
    have hd2 : HasDerivAt (fun u : ℝ ↦ 1 - Real.cos (u / 2)) (Real.sin (q / 2) / 2) q :=
      ((hasDerivAt_const q (1 : ℝ)).sub (((hasDerivAt_id q).div_const 2).cos)).congr_deriv
        (by dsimp only [id]; ring)
    have hd3 : HasDerivAt (fun u : ℝ ↦ Real.sqrt 3 / 2 * u) (Real.sqrt 3 / 2) q :=
      ((hasDerivAt_id q).const_mul (Real.sqrt 3 / 2)).congr_deriv (mul_one _)
    rw [funext reconnectionWitnessCurve_def]; exact (hasDerivAt_vec3Mk hd1 hd2 hd3).deriv
  have hspeed : ∀ q : ℝ, ‖deriv reconnectionWitnessCurve q‖ = 1 := fun q ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [hderiv q, norm_sq_vec3]; simp only [vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]
    linear_combination (Real.sin_sq_add_cos_sq (q / 2)) / 4 +
      (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)) / 4
  have hx0 : reconnectionWitnessCurve 0 0 = 0 := by simp [reconnectionWitnessCurve_def]
  have hxpi : reconnectionWitnessCurve Real.pi 0 = 1 := by simp [reconnectionWitnessCurve_def]
  have hmono : ∀ q ∈ Set.Ioo 0 Real.pi, 0 ≤ deriv reconnectionWitnessCurve q 0 := fun q hq ↦ by
    rw [hderiv q, vec3Mk_apply_zero]
    exact div_nonneg (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hq.1, Real.pi_pos], by linarith [hq.2, Real.pi_pos]⟩) zero_le_two
  have hsin_pos : ∀ q ∈ Set.Ioo 0 Real.pi, 0 < Real.sin (q / 2) := fun q hq ↦
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hq.1]) (by linarith [hq.2, Real.pi_pos])
  have hsup_sin :
      sSup ((fun q ↦ |Real.sin (q / 2)|) '' Set.Ioo 0 Real.pi) = (1 : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]; apply le_antisymm
    · refine csSup_le ⟨_, ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, rfl⟩⟩ ?_
      rintro _ ⟨q, _, rfl⟩; exact Real.abs_sin_le_one _
    · by_contra hlt; push Not at hlt
      have hc : ContinuousAt (fun q : ℝ ↦ Real.sin (q / 2)) Real.pi :=
        (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousAt
      rcases Metric.mem_nhds_iff.mp (hc.preimage_mem_nhds (Ioi_mem_nhds (by simpa using hlt)))
        with ⟨r, hr_pos, hball⟩
      let q₁ := max (Real.pi / 2) (Real.pi - r / 2)
      have hq₁ : q₁ ∈ Set.Ioo 0 Real.pi := ⟨lt_of_lt_of_le (by positivity) (le_max_left _ _),
        max_lt (by linarith [Real.pi_pos]) (by linarith)⟩
      have hgt : _ < Real.sin (q₁ / 2) := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right (Real.pi / 2) (Real.pi - r / 2)], by linarith [hq₁.2]⟩)
      exact lt_irrefl _ (hgt.trans_le ((le_abs_self _).trans (le_csSup
        ⟨1, by rintro _ ⟨_, _, rfl⟩; exact Real.abs_sin_le_one _⟩ ⟨q₁, hq₁, rfl⟩)))
  have hmod0 : ∀ q ∈ Set.Ioo 0 Real.pi, ‖deriv reconnectionWitnessCurve q‖ =
      Real.sin (q / 2) * reconnectionWitnessCurve q 0 ^ (-(1 : ℝ)) := fun q hq ↦ by
    rw [hspeed q, reconnectionWitnessCurve_def, vec3Mk_apply_zero, Real.rpow_neg_one,
      mul_inv_cancel₀ (hsin_pos q hq).ne']
  have hcd_on : ContDiffOn ℝ 1 reconnectionWitnessCurve (Set.Icc 0 Real.pi) :=
    (hcd.of_le le_top).contDiffOn
  have hL0_cont : ContinuousOn (fun q : ℝ ↦ Real.sin (q / 2)) (Set.Icc 0 Real.pi) :=
    (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousOn
  have hs_le : Real.pi ≤ Real.pi * 1 / Real.sqrt 1 := by simp
  have hLrc_cont : ContinuousOn (fun q : ℝ ↦ (Real.sin (q / 2) ^ 2 + 4) ^ (1 / 2 : ℝ))
      (Set.Icc 0 Real.pi) :=
    ((hL0_cont.pow 2).add continuousOn_const).rpow_const fun q _ ↦
      Or.inl (by dsimp only [Pi.add_apply, Pi.pow_apply]; positivity)
  have hmod_rc : ∀ q ∈ Set.Ioo 0 Real.pi, ‖deriv reconnectionWitnessCurve q‖ =
      (Real.sin (q / 2) ^ 2 + 4) ^ (1 / 2 : ℝ) *
        (reconnectionWitnessCurve q 0 ^ 2 + 2 ^ 2) ^ (-(1 : ℝ) / 2) := fun q _ ↦ by
    rw [hspeed q, reconnectionWitnessCurve_def, vec3Mk_apply_zero,
      show (2 : ℝ) ^ 2 = 4 by norm_num, ← Real.rpow_add (by positivity),
      show (1 / 2 : ℝ) + -(1 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  exact ⟨hcd, hspeed, hx0, hxpi, hsup_sin,
    crow_halfWavelength_inclination_lower_bound zero_lt_one zero_lt_one Real.pi_pos hs_le hcd_on
      hL0_cont hsin_pos hsup_sin hx0 hmono hmod0 (by rw [hxpi]),
    crow_halfWavelength_separation_upper_bound zero_lt_one zero_lt_one Real.pi_pos hs_le hcd_on
      hL0_cont hsin_pos hsup_sin hx0 hmono hmod0,
    general_inclination_lower_bound_ordinaryHypergeometric Real.pi_pos hcd_on hLrc_cont
      (fun _ _ ↦ by positivity) two_pos hmono hmod_rc
      (by rw [hx0]; norm_num) (by rw [hxpi]; norm_num)⟩

end ReconnectionBounds

end Papers.arxiv_2305_08613

end
