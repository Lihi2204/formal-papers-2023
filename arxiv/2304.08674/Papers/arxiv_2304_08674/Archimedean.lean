module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Y. Wang, "Prime Hasse principles via
   Diophantine second moments", arXiv:2304.08674, https://arxiv.org/abs/2304.08674, DOI:
   https://doi.org/10.56994/JAMR.003.001.001. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.CardanoCubic
public import Papers.arxiv_2304_08674.Defs

import PaperLib.Analysis.Fourier.CompactPoissonResidue
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Archimedean Fiber Densities, Surface Integrals, and Smoothness (§2.2)

This module formalizes the first half of Section 2.2 ("Archimedean work") of Victor Y. Wang,
*Prime Hasse principles via Diophantine second moments* (`arXiv:2304.08674v1`,
`main.tex` lines 843--928), proved under standard Lean axioms:

1. **Rescaling and support bounds** (eq. `(2.12)`): `fiberRealDensity_eq_div_cube`,
   `fiberRealDensity_mul_cube`, `fiberRealDensity_eq_zero_of_abs_gt`, and
   `tsupport_fiberRealDensity_one_subset`.
2. **Surface-integral representation** (Observation 2.9, eq. `(2.13)`):
   `tendsto_fiberRealDensity_surface_integral` and `fiberRealDensity_eq_surface_integral`.
3. **Smoothness and uniform derivative bounds** (Proposition 2.10): `tendsto_fiberRealDensity`,
   `tendsto_fiberRealDensity_one`, `exists_abs_thickening_integral_le`,
   `contDiff_fiberRealDensity_one`, `hasCompactSupport_fiberRealDensity_one`,
   `exists_abs_iteratedDeriv_fiberRealDensity_le`, and
   `exists_uniform_bound_iteratedDeriv_fiberRealDensity`.

## Main declarations

- `Papers.arxiv_2304_08674.fiberRealDensity_eq_div_cube`,
  `Papers.arxiv_2304_08674.fiberRealDensity_mul_cube`,
  `Papers.arxiv_2304_08674.fiberRealDensity_eq_zero_of_abs_gt`,
  `Papers.arxiv_2304_08674.tsupport_fiberRealDensity_one_subset`.
- `Papers.arxiv_2304_08674.tendsto_fiberRealDensity_surface_integral`,
  `Papers.arxiv_2304_08674.fiberRealDensity_eq_surface_integral`.
- `Papers.arxiv_2304_08674.tendsto_fiberRealDensity`,
  `Papers.arxiv_2304_08674.tendsto_fiberRealDensity_one`,
  `Papers.arxiv_2304_08674.exists_abs_thickening_integral_le`,
  `Papers.arxiv_2304_08674.contDiff_fiberRealDensity_one`,
  `Papers.arxiv_2304_08674.hasCompactSupport_fiberRealDensity_one`,
  `Papers.arxiv_2304_08674.exists_abs_iteratedDeriv_fiberRealDensity_le`,
  `Papers.arxiv_2304_08674.exists_uniform_bound_iteratedDeriv_fiberRealDensity`.

## Source correspondence

* `arXiv:2304.08674v1` (`main.tex`):
  - `\label{EQN:rescale-real-density-integral}` (`main.tex:858`):
    `fiberRealDensity_eq_div_cube`, `fiberRealDensity_mul_cube`,
    `fiberRealDensity_eq_zero_of_abs_gt`, `tsupport_fiberRealDensity_one_subset`.
  - `\label{EQN:surface-integral-representation-of-real-density}` (`main.tex:875`):
    `tendsto_fiberRealDensity_surface_integral`, `fiberRealDensity_eq_surface_integral`.
  - `\label{PROP:uniform-bound-on-derivatives-of-densities}` (`main.tex:899`):
    `tendsto_fiberRealDensity`, `tendsto_fiberRealDensity_one`,
    `exists_abs_thickening_integral_le`, `contDiff_fiberRealDensity_one`,
    `hasCompactSupport_fiberRealDensity_one`, `exists_abs_iteratedDeriv_fiberRealDensity_le`,
    `exists_uniform_bound_iteratedDeriv_fiberRealDensity`.

## Formalization Notes

None.
-/

public section

open Diophantine Filter Finset Function MeasureTheory
open scoped ContDiff Pointwise Topology

namespace Papers.arxiv_2304_08674

/-! ### 1. Rescaling and Support Bounds for `fiberRealDensity` (eq. `(2.12)`) -/

private noncomputable def fiberThickening (a : ℝ) (ν : (Fin 3 → ℝ) → ℝ) (X ε : ℝ) : ℝ :=
  (2 * ε)⁻¹ * (X ^ 3)⁻¹ *
    ∫ y in {y : Fin 3 → ℝ | |(sumThreeCubes y - a) / X ^ 3| ≤ ε}, ν (fun i ↦ y i / X)

private lemma fiberThickening_eq_one (a : ℝ) (ν : (Fin 3 → ℝ) → ℝ) {X : ℝ} (hX : 0 < X)
    (ε : ℝ) :
    fiberThickening a ν X ε =
      (2 * ε)⁻¹ * ∫ u in {u : Fin 3 → ℝ | |sumThreeCubes u - a / X ^ 3| ≤ ε}, ν u := by
  have hX0 : X ≠ 0 := hX.ne'
  set S : Set (Fin 3 → ℝ) := {y | |(sumThreeCubes y - a) / X ^ 3| ≤ ε}
  set T : Set (Fin 3 → ℝ) := {u | |sumThreeCubes u - a / X ^ 3| ≤ ε}
  have hsmul_set : X⁻¹ • S = T := by
    ext u
    simp only [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hX0), inv_inv, S, T,
      Set.mem_ofPred, sumThreeCubes_smul]
    rw [show (X ^ 3 * sumThreeCubes u - a) / X ^ 3 = sumThreeCubes u - a / X ^ 3 by field_simp]
  have hfn : ∀ y : Fin 3 → ℝ, ν (fun i ↦ y i / X) = ν (X⁻¹ • y) := fun y ↦ by
    congr 1; ext i; simp [div_eq_inv_mul]
  simp_rw [fiberThickening, hfn]
  rw [(volume : Measure (Fin 3 → ℝ)).setIntegral_comp_smul_of_pos ν S (inv_pos.mpr hX),
    hsmul_set, show Module.finrank ℝ (Fin 3 → ℝ) = 3 by simp, smul_eq_mul]
  field_simp

private lemma fiberThickening_one (t : ℝ) (ν : (Fin 3 → ℝ) → ℝ) (ε : ℝ) :
    fiberThickening t ν 1 ε =
      (2 * ε)⁻¹ * ∫ u in {u : Fin 3 → ℝ | |sumThreeCubes u - t| ≤ ε}, ν u := by
  simpa using fiberThickening_eq_one t ν one_pos ε

/-- Linear rescaling identity $\sigma_{\infty, a, \nu}(X) = \sigma_{\infty, a / X^3, \nu}(1)$ for
$X > 0$. -/
theorem fiberRealDensity_eq_div_cube {a : ℝ} (ν : (Fin 3 → ℝ) → ℝ) {X : ℝ} (hX : 0 < X) :
    fiberRealDensity a ν X = fiberRealDensity (a / X ^ 3) ν 1 := by
  rw [fiberRealDensity_def, fiberRealDensity_def]; congr 1; ext ε
  exact (fiberThickening_eq_one a ν hX ε).trans (fiberThickening_one (a / X ^ 3) ν ε).symm

/-- Rescaled argument identity $\sigma_{\infty, X^3 t, \nu}(X) = \sigma_{\infty, t, \nu}(1)$ for
$X > 0$. -/
theorem fiberRealDensity_mul_cube (t : ℝ) (ν : (Fin 3 → ℝ) → ℝ) {X : ℝ} (hX : 0 < X) :
    fiberRealDensity (X ^ 3 * t) ν X = fiberRealDensity t ν 1 := by
  rw [fiberRealDensity_eq_div_cube ν hX, mul_div_cancel_left₀ t (pow_ne_zero 3 hX.ne')]

private lemma abs_sumThreeCubes_le_of_norm_le {u : Fin 3 → ℝ} {R : ℝ} (hu : ‖u‖ ≤ R) :
    |sumThreeCubes u| ≤ 3 * R ^ 3 := by
  have hc : ∀ i : Fin 3, |u i ^ 3| ≤ R ^ 3 := fun i ↦
    abs_pow (u i) 3 ▸ pow_le_pow_left₀ (abs_nonneg _)
      ((Real.norm_eq_abs _ ▸ norm_le_pi_norm u i).trans hu) 3
  rw [sumThreeCubes_def]
  calc |u 0 ^ 3 + u 1 ^ 3 + u 2 ^ 3|
      ≤ |u 0 ^ 3| + |u 1 ^ 3| + |u 2 ^ 3| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ R ^ 3 + R ^ 3 + R ^ 3 := add_le_add (add_le_add (hc 0) (hc 1)) (hc 2)
    _ = 3 * R ^ 3 := by ring

/-- Support bound on $\sigma_{\infty, a, \nu}(X)$: under `IsAnnularSupportBound ν B` and $X > 0$,
the archimedean fiber density vanishes whenever $|a / X^3| > 3 B^3$. -/
theorem fiberRealDensity_eq_zero_of_abs_gt {a : ℝ} {ν : (Fin 3 → ℝ) → ℝ} {B : ℕ}
    (hB : IsAnnularSupportBound ν B) {X : ℝ} (hX : 0 < X)
    (ha : 3 * (B : ℝ) ^ 3 < |a / X ^ 3|) :
    fiberRealDensity a ν X = 0 := by
  rw [fiberRealDensity_eq_div_cube ν hX, fiberRealDensity_def]
  set t := a / X ^ 3
  have hev : (fun ε : ℝ ↦ fiberThickening t ν 1 ε) =ᶠ[𝓝[>] (0 : ℝ)] 0 := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.mpr ha))] with ε hε
    rw [fiberThickening_one, Pi.zero_apply]
    have hint : (∫ u in {u : Fin 3 → ℝ | |sumThreeCubes u - t| ≤ ε}, ν u) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      by_contra hne
      have hmem : u ∈ tsupport ν := subset_tsupport ν (Function.mem_support.mpr hne)
      have hcube := abs_sumThreeCubes_le_of_norm_le ((isAnnularSupportBound_iff.mp hB).2 u hmem).2
      have htri : |t| ≤ |sumThreeCubes u| + |sumThreeCubes u - t| := by
        have := abs_sub_le t (sumThreeCubes u) 0
        rw [sub_zero, sub_zero, abs_sub_comm] at this; linarith
      have hu' : |sumThreeCubes u - t| ≤ ε := hu
      linarith [hε.2]
    rw [hint, mul_zero]
  exact (tendsto_const_nhds.congr' hev.symm).limUnder_eq

/-- Topological support bound $\mathrm{Supp}(t \mapsto \sigma_{\infty, t, \nu}(1)) \subseteq
[-3 B^3, 3 B^3]$ under `IsAnnularSupportBound ν B`. -/
theorem tsupport_fiberRealDensity_one_subset {ν : (Fin 3 → ℝ) → ℝ} {B : ℕ}
    (hB : IsAnnularSupportBound ν B) :
    tsupport (fun t : ℝ ↦ fiberRealDensity t ν 1) ⊆
      Set.Icc (-(3 * (B : ℝ) ^ 3)) (3 * (B : ℝ) ^ 3) := by
  refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
  rw [Function.mem_support] at ht; rw [Set.mem_Icc, ← abs_le]
  by_contra! hgt
  exact ht (fiberRealDensity_eq_zero_of_abs_gt hB one_pos (by simpa using hgt))

/-! ### 2. Surface-Integral Representation (Observation 2.9, eq. `(2.13)`) -/

private noncomputable def consThreeMeasurableEquiv : ℝ × (ℝ × ℝ) ≃ᵐ (Fin 3 → ℝ) :=
  ((MeasurableEquiv.refl ℝ).prodCongr (@MeasurableEquiv.finTwoArrow ℝ _).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm

private lemma consThreeMeasurableEquiv_apply (p : ℝ × (ℝ × ℝ)) :
    consThreeMeasurableEquiv p = ![p.1, p.2.1, p.2.2] := by ext i; fin_cases i <;> rfl

private lemma measurePreserving_consThree :
    MeasurePreserving consThreeMeasurableEquiv volume volume :=
  ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm).comp
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm)

private lemma contDiff_sumThreeCubes_real : ContDiff ℝ ∞ (sumThreeCubes (R := ℝ)) := by
  rw [show (sumThreeCubes (R := ℝ)) = fun u ↦ u 0 ^ 3 + u 1 ^ 3 + u 2 ^ 3 from
    funext sumThreeCubes_def]
  exact (((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).pow 3).add
    ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).pow 3)).add
    ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2).pow 3)

private lemma tendsto_icc_average_of_continuous {H : ℝ → ℝ} (hH : Continuous H) (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ (2 * ε)⁻¹ * ∫ t in Set.Icc (-ε) ε, H (c + t))
      (𝓝[>] (0 : ℝ)) (𝓝 (H c)) := by
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp (hH.continuousAt (x := c))
    (η / 2) (half_pos hη)
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
  have hε0 : 0 < ε := hε.1
  have hvol : volume.real (Set.Icc (-ε) ε) = 2 * ε := by
    rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hconst : (2 * ε)⁻¹ * (∫ _t in Set.Icc (-ε) ε, H c) = H c := by
    rw [setIntegral_const, smul_eq_mul, hvol, inv_mul_cancel_left₀ (by positivity)]
  have hint1 : IntegrableOn (fun t ↦ H (c + t)) (Set.Icc (-ε) ε) :=
    (hH.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_Icc
  rw [Real.dist_eq, ← hconst, ← mul_sub,
    ← integral_sub hint1 continuousOn_const.integrableOn_Icc, abs_mul, abs_of_pos (by positivity)]
  have hbound : ‖∫ t in Set.Icc (-ε) ε, (H (c + t) - H c)‖ ≤
      (η / 2) * volume.real (Set.Icc (-ε) ε) := by
    refine norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top fun t ht ↦ ?_
    have hdist : dist (c + t) c < r := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_lt]
      exact ⟨by linarith [ht.1, hε.2], by linarith [ht.2, hε.2]⟩
    exact (Real.dist_eq _ _ ▸ hball hdist).le
  rw [Real.norm_eq_abs, hvol] at hbound
  calc (2 * ε)⁻¹ * |∫ t in Set.Icc (-ε) ε, (H (c + t) - H c)|
      ≤ (2 * ε)⁻¹ * ((η / 2) * (2 * ε)) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = η / 2 := by field_simp
    _ < η := half_lt_self hη

private noncomputable def unitPlateau : ℝ → ℝ :=
  Classical.choose Fourier.exists_smooth_unit_plateau

private lemma unitPlateau_contDiff : ContDiff ℝ ∞ unitPlateau :=
  (Classical.choose_spec Fourier.exists_smooth_unit_plateau).1

private lemma unitPlateau_nonneg (x : ℝ) : 0 ≤ unitPlateau x :=
  (Classical.choose_spec Fourier.exists_smooth_unit_plateau).2.2.2.1 x

private lemma unitPlateau_le_one (x : ℝ) : unitPlateau x ≤ 1 :=
  (Classical.choose_spec Fourier.exists_smooth_unit_plateau).2.2.2.2.1 x

private lemma unitPlateau_eq_one {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : unitPlateau x = 1 :=
  (Classical.choose_spec Fourier.exists_smooth_unit_plateau).2.2.2.2.2.1 x hx

private lemma unitPlateau_eq_zero {x : ℝ} (hx : 2 < |x|) : unitPlateau x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem ↦ by
    linarith [abs_le.mpr ((Classical.choose_spec Fourier.exists_smooth_unit_plateau).2.2.1 hmem)]

private lemma unitPlateau_deriv_bound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ≤ j, ∀ x, |iteratedDeriv p unitPlateau x| ≤ C :=
  (Classical.choose_spec Fourier.exists_smooth_unit_plateau).2.2.2.2.2.2.2.2 j

private noncomputable def outerCutoff (v : ℝ) : ℝ := 1 - unitPlateau (3 * v)

private lemma contDiff_outerCutoff : ContDiff ℝ ∞ outerCutoff :=
  contDiff_const.sub (unitPlateau_contDiff.comp (contDiff_const.mul contDiff_id))

private lemma outerCutoff_nonneg (v : ℝ) : 0 ≤ outerCutoff v :=
  sub_nonneg.mpr (unitPlateau_le_one _)

private lemma outerCutoff_le_one (v : ℝ) : outerCutoff v ≤ 1 :=
  sub_le_self 1 (unitPlateau_nonneg _)

private lemma outerCutoff_eq_zero {v : ℝ} (hv : |v| ≤ 1 / 3) : outerCutoff v = 0 := by
  have hmem : 3 * v ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le, abs_mul, abs_of_pos (by positivity)]; linarith
  simp [outerCutoff, unitPlateau_eq_one hmem]

private lemma outerCutoff_eq_one {v : ℝ} (hv : 3 / 4 ≤ |v|) : outerCutoff v = 1 := by
  have hgt : 2 < |3 * v| := by rw [abs_mul, abs_of_pos (by positivity)]; linarith
  simp [outerCutoff, unitPlateau_eq_zero hgt]

private lemma contDiffAt_signedCbrt_of_ne {u : ℝ} (hu : u ≠ 0) :
    ContDiffAt ℝ ∞ Real.signedCbrt u := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · have hev : Real.signedCbrt =ᶠ[𝓝 u] fun w : ℝ ↦ -((-w) ^ ((1 : ℝ) / 3)) := by
      filter_upwards [Iio_mem_nhds hlt] with w hw; exact Real.signedCbrt_of_neg hw
    exact (((Real.contDiffAt_rpow_const_of_ne (neg_ne_zero.mpr hu)).comp u
      contDiff_neg.contDiffAt).neg).congr_of_eventuallyEq hev
  · have hev : Real.signedCbrt =ᶠ[𝓝 u] fun w : ℝ ↦ w ^ ((1 : ℝ) / 3) := by
      filter_upwards [Ioi_mem_nhds hgt] with w hw; exact Real.signedCbrt_of_nonneg hw.le
    exact (Real.contDiffAt_rpow_const_of_ne hu).congr_of_eventuallyEq hev

private lemma contDiff_outerCutoff_mul {g : ℝ → ℝ} (hg : ∀ v ≠ 0, ContDiffAt ℝ ∞ g v) :
    ContDiff ℝ ∞ (fun v ↦ outerCutoff v * g v) := by
  rw [contDiff_iff_contDiffAt]; intro v
  rcases eq_or_ne v 0 with rfl | hv
  · have hev : (fun w ↦ outerCutoff w * g w) =ᶠ[𝓝 0] 0 := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 3 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1 / 3)] with w hw
      rw [Pi.zero_apply, outerCutoff_eq_zero (abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩),
        zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact contDiff_outerCutoff.contDiffAt.mul (hg v hv)

private noncomputable def cbrtUnit (v : ℝ) : ℝ := outerCutoff v * Real.signedCbrt v
private noncomputable def jacUnit (v : ℝ) : ℝ := outerCutoff v * (3 * Real.signedCbrt v ^ 2)⁻¹

private lemma contDiff_cbrtUnit : ContDiff ℝ ∞ cbrtUnit :=
  contDiff_outerCutoff_mul fun _ hv ↦ contDiffAt_signedCbrt_of_ne hv

private lemma contDiff_jacUnit : ContDiff ℝ ∞ jacUnit :=
  contDiff_outerCutoff_mul fun _ hv ↦
    (contDiffAt_const.mul ((contDiffAt_signedCbrt_of_ne hv).pow 2)).inv
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 (Real.signedCbrt_eq_zero_iff.not.mpr hv)))

private noncomputable def cbrtSmooth (δ u : ℝ) : ℝ := δ * cbrtUnit (δ⁻¹ ^ 3 * u)
private noncomputable def jacSmooth (δ u : ℝ) : ℝ := δ⁻¹ ^ 2 * jacUnit (δ⁻¹ ^ 3 * u)

private lemma contDiff_cbrtSmooth (δ : ℝ) : ContDiff ℝ ∞ (cbrtSmooth δ) :=
  contDiff_const.mul (contDiff_cbrtUnit.comp (contDiff_const.mul contDiff_id))

private lemma contDiff_jacSmooth (δ : ℝ) : ContDiff ℝ ∞ (jacSmooth δ) :=
  contDiff_const.mul (contDiff_jacUnit.comp (contDiff_const.mul contDiff_id))

private lemma cbrtSmooth_eq_mul {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    cbrtSmooth δ u = outerCutoff (δ⁻¹ ^ 3 * u) * Real.signedCbrt u := by
  have hδ0 : δ ≠ 0 := hδ.ne'
  rw [cbrtSmooth, cbrtUnit, Real.signedCbrt_mul, Real.signedCbrt_cube]; field_simp

private lemma jacSmooth_eq_mul {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    jacSmooth δ u = outerCutoff (δ⁻¹ ^ 3 * u) * (3 * Real.signedCbrt u ^ 2)⁻¹ := by
  have hδ0 : δ ≠ 0 := hδ.ne'
  rw [jacSmooth, jacUnit, Real.signedCbrt_mul, Real.signedCbrt_cube]
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have hs0 : Real.signedCbrt u ≠ 0 := Real.signedCbrt_eq_zero_iff.not.mpr hu
    field_simp

private noncomputable def surfaceKernel (ν : (Fin 3 → ℝ) → ℝ) (u : ℝ) (y : ℝ × ℝ) : ℝ :=
  ν ![Real.signedCbrt u, y.1, y.2] * |3 * Real.signedCbrt u ^ 2|⁻¹

private noncomputable def surfaceIntegralZero (ν : (Fin 3 → ℝ) → ℝ) (t : ℝ) : ℝ :=
  ∫ y : ℝ × ℝ, surfaceKernel ν (t - y.1 ^ 3 - y.2 ^ 3) y

private lemma surfaceKernel_eq_smooth {ν : (Fin 3 → ℝ) → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcoord : ∀ z ∈ tsupport ν, δ ≤ |z 0|) (u : ℝ) (y : ℝ × ℝ) :
    surfaceKernel ν u y = ν ![cbrtSmooth δ u, y.1, y.2] * jacSmooth δ u := by
  by_cases hu : δ ^ 3 ≤ |u|
  · have hge : 1 ≤ |δ⁻¹ ^ 3 * u| := by
      rw [abs_mul, abs_pow, abs_inv, abs_of_pos hδ, inv_pow]
      exact (le_inv_mul_iff₀ (pow_pos hδ 3)).mpr (by linarith [hu])
    have hcut : outerCutoff (δ⁻¹ ^ 3 * u) = 1 := outerCutoff_eq_one (by linarith)
    rw [surfaceKernel, cbrtSmooth_eq_mul hδ, jacSmooth_eq_mul hδ, hcut, one_mul, one_mul,
      abs_of_nonneg (by positivity)]
  · push Not at hu
    have hs_lt : |Real.signedCbrt u| < δ := by
      by_contra! hge
      have hpow : δ ^ 3 ≤ |Real.signedCbrt u| ^ 3 := pow_le_pow_left₀ hδ.le hge 3
      rw [← abs_pow, Real.signedCbrt_pow_three] at hpow; linarith
    have hc_lt : |cbrtSmooth δ u| < δ := by
      rw [cbrtSmooth_eq_mul hδ, abs_mul, abs_of_nonneg (outerCutoff_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (outerCutoff_le_one _)).trans_lt hs_lt
    rw [surfaceKernel, image_eq_zero_of_notMem_tsupport (fun hm ↦ not_le_of_gt hs_lt (hcoord _ hm)),
      image_eq_zero_of_notMem_tsupport (fun hm ↦ not_le_of_gt hc_lt (hcoord _ hm)),
      zero_mul, zero_mul]

private lemma continuous_surfaceKernel_pair {ν : (Fin 3 → ℝ) → ℝ} (hν : Continuous ν)
    {δ : ℝ} (hδ : 0 < δ) (hcoord : ∀ z ∈ tsupport ν, δ ≤ |z 0|) :
    Continuous (fun p : ℝ × (ℝ × ℝ) ↦ surfaceKernel ν p.1 p.2) := by
  rw [show (fun p : ℝ × (ℝ × ℝ) ↦ surfaceKernel ν p.1 p.2) =
      fun p ↦ ν ![cbrtSmooth δ p.1, p.2.1, p.2.2] * jacSmooth δ p.1 from
    funext fun p ↦ surfaceKernel_eq_smooth hδ hcoord p.1 p.2]
  have hvec : Continuous (fun p : ℝ × (ℝ × ℝ) ↦
      (![cbrtSmooth δ p.1, p.2.1, p.2.2] : Fin 3 → ℝ)) :=
    continuous_pi fun i ↦ by
      fin_cases i
      · exact (contDiff_cbrtSmooth δ).continuous.comp continuous_fst
      · exact continuous_fst.comp continuous_snd
      · exact continuous_snd.comp continuous_snd
  exact (hν.comp hvec).mul ((contDiff_jacSmooth δ).continuous.comp continuous_fst)

private lemma abs_surfaceKernel_le {ν : (Fin 3 → ℝ) → ℝ} (hν : Continuous ν)
    (hsupp : HasCompactSupport ν) {δ R : ℝ} (hδ : 0 < δ)
    (hcoord : ∀ z ∈ tsupport ν, δ ≤ |z 0|) (hR : ∀ z ∈ tsupport ν, ‖z‖ ≤ R)
    (u : ℝ) (y : ℝ × ℝ) :
    |surfaceKernel ν u y| ≤
      (Set.Icc (-R) R ×ˢ Set.Icc (-R) R).indicator
        (fun _ ↦ sobolevSupNorm 0 ν * (3 * δ ^ 2)⁻¹) y := by
  by_cases hzero : ν ![Real.signedCbrt u, y.1, y.2] = 0
  · rw [surfaceKernel, hzero, zero_mul, abs_zero]
    exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (sobolevSupNorm_nonneg 0 ν) (by positivity)) y
  · have hmem : (![Real.signedCbrt u, y.1, y.2] : Fin 3 → ℝ) ∈ tsupport ν :=
      subset_tsupport ν (Function.mem_support.mpr hzero)
    have hnorm := hR _ hmem
    have hy : y ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R :=
      ⟨abs_le.mp ((Real.norm_eq_abs _ ▸
          norm_le_pi_norm (![Real.signedCbrt u, y.1, y.2] : Fin 3 → ℝ) 1).trans hnorm),
       abs_le.mp ((Real.norm_eq_abs _ ▸
          norm_le_pi_norm (![Real.signedCbrt u, y.1, y.2] : Fin 3 → ℝ) 2).trans hnorm)⟩
    rw [Set.indicator_of_mem hy, surfaceKernel, abs_mul, abs_inv, abs_abs]
    have hδ_sq : 3 * δ ^ 2 ≤ |3 * Real.signedCbrt u ^ 2| := by
      rw [abs_of_nonneg (by positivity)]
      have hsq : δ ^ 2 ≤ Real.signedCbrt u ^ 2 := by
        rw [← sq_abs (Real.signedCbrt u)]; exact pow_le_pow_left₀ hδ.le (hcoord _ hmem) 2
      linarith
    exact mul_le_mul (abs_apply_le_sobolevSupNorm_zero hν hsupp _)
      (inv_anti₀ (by positivity) hδ_sq) (by positivity) (sobolevSupNorm_nonneg 0 ν)

private lemma continuous_surfaceIntegralZero {ν : (Fin 3 → ℝ) → ℝ} (hν : Continuous ν)
    (hsupp : HasCompactSupport ν) {δ : ℝ} (hδ : 0 < δ)
    (hcoord : ∀ z ∈ tsupport ν, δ ≤ |z 0|) :
    Continuous (surfaceIntegralZero ν) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |surfaceIntegralZero ν t| ≤ M := by
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_closedBall (0 : Fin 3 → ℝ)
  set R := max R₀ 0
  have hR : ∀ z ∈ tsupport ν, ‖z‖ ≤ R := fun z hz ↦
    (show ‖z‖ ≤ R₀ by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hz).trans
      (le_max_left R₀ 0)
  set Box : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  set C₀ : ℝ := sobolevSupNorm 0 ν * (3 * δ ^ 2)⁻¹
  have hC₀ : 0 ≤ C₀ := mul_nonneg (sobolevSupNorm_nonneg 0 ν) (by positivity)
  have hcont_F : Continuous (fun p : ℝ × (ℝ × ℝ) ↦
      surfaceKernel ν (p.1 - p.2.1 ^ 3 - p.2.2 ^ 3) p.2) :=
    (continuous_surfaceKernel_pair hν hδ hcoord).comp
      (Continuous.prodMk ((continuous_fst.sub ((continuous_fst.comp continuous_snd).pow 3)).sub
        ((continuous_snd.comp continuous_snd).pow 3)) continuous_snd)
  have hbound_int : Integrable (Box.indicator fun _ : ℝ × ℝ ↦ C₀) :=
    (integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne).integrable_indicator
      (measurableSet_Icc.prod measurableSet_Icc)
  have hcont : Continuous (surfaceIntegralZero ν) := by
    refine continuous_of_dominated
      (fun t ↦
        (hcont_F.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable)
      (fun t ↦ Filter.Eventually.of_forall fun y ↦ ?_) hbound_int
      (Filter.Eventually.of_forall fun y ↦
        hcont_F.comp (Continuous.prodMk continuous_id continuous_const))
    change |surfaceKernel ν (t - y.1 ^ 3 - y.2 ^ 3) y| ≤ _
    exact abs_surfaceKernel_le hν hsupp hδ hcoord hR _ _
  refine ⟨hcont, ∫ y : ℝ × ℝ, Box.indicator (fun _ ↦ C₀) y,
    integral_nonneg fun y ↦ Set.indicator_nonneg (fun _ _ ↦ hC₀) y, fun t ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound_int
    (Filter.Eventually.of_forall fun y ↦ ?_))
  change |surfaceKernel ν (t - y.1 ^ 3 - y.2 ^ 3) y| ≤ _
  exact abs_surfaceKernel_le hν hsupp hδ hcoord hR _ _

private lemma fiberThickening_eq_icc_surfaceIntegralZero {ν : (Fin 3 → ℝ) → ℝ}
    (hν : Continuous ν) (hsupp : HasCompactSupport ν) {δ : ℝ} (hδ : 0 < δ)
    (hcoord : ∀ z ∈ tsupport ν, δ ≤ |z 0|) (a : ℝ) {X : ℝ} (hX : 0 < X) {ε : ℝ} (_hε : 0 < ε) :
    fiberThickening a ν X ε =
      (2 * ε)⁻¹ * ∫ t in Set.Icc (-ε) ε, surfaceIntegralZero ν (a / X ^ 3 + t) := by
  set c := a / X ^ 3
  rw [fiberThickening_eq_one a ν hX ε]; congr 1
  set S : Set (Fin 3 → ℝ) := {u | |sumThreeCubes u - c| ≤ ε}
  have hS_closed : IsClosed S :=
    isClosed_le (contDiff_sumThreeCubes_real.continuous.sub continuous_const).abs continuous_const
  have hint_ind : Integrable (S.indicator ν) :=
    (hν.integrable_of_hasCompactSupport hsupp).indicator hS_closed.measurableSet
  have hstep1 : ∫ u in S, ν u =
      ∫ y : ℝ × ℝ, ∫ u₀ : ℝ, S.indicator ν ![u₀, y.1, y.2] := by
    rw [← integral_indicator hS_closed.measurableSet,
      ← measurePreserving_consThree.integral_comp' (S.indicator ν)]
    have hp_int : Integrable (fun p : ℝ × (ℝ × ℝ) ↦ S.indicator ν (consThreeMeasurableEquiv p))
        (volume.prod volume) :=
      Measure.volume_eq_prod ℝ (ℝ × ℝ) ▸
        measurePreserving_consThree.integrable_comp_of_integrable hint_ind
    rw [Measure.volume_eq_prod, integral_prod_symm _ hp_int]
    simp_rw [consThreeMeasurableEquiv_apply]
  have h1D : ∀ y : ℝ × ℝ,
      (∫ u₀ : ℝ, S.indicator ν ![u₀, y.1, y.2]) =
        ∫ t in Set.Icc (-ε) ε, surfaceKernel ν (c + t - y.1 ^ 3 - y.2 ^ 3) y := by
    intro y
    set q := c - y.1 ^ 3 - y.2 ^ 3
    set J := Set.Icc (Real.signedCbrt (q - ε)) (Real.signedCbrt (q + ε))
    have hpre : ∀ u₀ : ℝ, (![u₀, y.1, y.2] : Fin 3 → ℝ) ∈ S ↔ u₀ ∈ J := by
      intro u₀
      simp only [Set.mem_ofPred, S, sumThreeCubes_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, J, Set.mem_Icc]
      rw [show u₀ ^ 3 + y.1 ^ 3 + y.2 ^ 3 - c = u₀ ^ 3 - q by ring, abs_sub_le_iff,
        sub_le_iff_le_add, sub_le_comm, add_comm ε q,
        ← Real.signedCbrt_le_signedCbrt_iff (a := q - ε),
        ← Real.signedCbrt_le_signedCbrt_iff (b := q + ε), Real.signedCbrt_cube]
      exact and_comm
    have himg : (fun u₀ : ℝ ↦ u₀ ^ 3) '' J = Set.Icc (q - ε) (q + ε) := by
      ext w; simp only [Set.mem_image, J, Set.mem_Icc]
      refine ⟨?_, fun hw ↦ ⟨Real.signedCbrt w,
        ⟨Real.signedCbrt_le_signedCbrt_iff.mpr hw.1,
          Real.signedCbrt_le_signedCbrt_iff.mpr hw.2⟩, Real.signedCbrt_pow_three w⟩⟩
      rintro ⟨u₀, ⟨hu1, hu2⟩, rfl⟩
      rw [← Real.signedCbrt_le_signedCbrt_iff (a := q - ε),
        ← Real.signedCbrt_le_signedCbrt_iff (b := q + ε), Real.signedCbrt_cube]
      exact ⟨hu1, hu2⟩
    have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (measurableSet_Icc (a := Real.signedCbrt (q - ε)) (b := Real.signedCbrt (q + ε)))
      (fun u₀ _ ↦ by simpa using (hasDerivAt_pow 3 u₀).hasDerivWithinAt)
      (fun x₁ _ x₂ _ h ↦ by simpa [Real.signedCbrt_cube] using congrArg Real.signedCbrt h)
      (fun w ↦ surfaceKernel ν w y)
    rw [himg] at hjac
    have hpoint : ∀ u₀ : ℝ, |3 * u₀ ^ 2| • surfaceKernel ν (u₀ ^ 3) y = ν ![u₀, y.1, y.2] := by
      intro u₀; rw [smul_eq_mul, surfaceKernel, Real.signedCbrt_cube]
      rcases eq_or_ne u₀ 0 with rfl | hu0
      · have hnot : (![(0 : ℝ), y.1, y.2] : Fin 3 → ℝ) ∉ tsupport ν := fun hm ↦ by
          have := hcoord _ hm; simp only [Matrix.cons_val_zero, abs_zero] at this; linarith
        simp [image_eq_zero_of_notMem_tsupport hnot]
      · have hpos : |3 * u₀ ^ 2| ≠ 0 :=
          abs_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu0))
        field_simp
    have hlhs : (∫ u₀ : ℝ, S.indicator ν ![u₀, y.1, y.2]) = ∫ u₀ in J, ν ![u₀, y.1, y.2] := by
      rw [← integral_indicator measurableSet_Icc]; congr 1; ext u₀
      by_cases hu : u₀ ∈ J
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem ((hpre u₀).mpr hu)]
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt (hpre u₀).mp hu)]
    rw [hlhs]; simp_rw [← hpoint]
    rw [← hjac, ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
      ← integral_add_left_eq_self
        (fun w ↦ (Set.Icc (q - ε) (q + ε)).indicator (fun w ↦ surfaceKernel ν w y) w) q]
    congr 1; ext t
    have hmem_iff : q + t ∈ Set.Icc (q - ε) (q + ε) ↔ t ∈ Set.Icc (-ε) ε := by
      simp only [Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
    by_cases ht : t ∈ Set.Icc (-ε) ε
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hmem_iff.mpr ht)]; congr 1; ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt hmem_iff.mp ht)]
  rw [hstep1]; simp_rw [h1D]
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_closedBall (0 : Fin 3 → ℝ)
  set R := max R₀ 0
  have hR : ∀ z ∈ tsupport ν, ‖z‖ ≤ R := fun z hz ↦
    (show ‖z‖ ≤ R₀ by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hz).trans
      (le_max_left R₀ 0)
  set Box : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  let W : ℝ × (ℝ × ℝ) → ℝ := fun p ↦
    if p.1 ∈ Set.Icc (-ε) ε then surfaceKernel ν (c + p.1 - p.2.1 ^ 3 - p.2.2 ^ 3) p.2 else 0
  have hcont_K : Continuous (fun p : ℝ × (ℝ × ℝ) ↦
      surfaceKernel ν (c + p.1 - p.2.1 ^ 3 - p.2.2 ^ 3) p.2) :=
    (continuous_surfaceKernel_pair hν hδ hcoord).comp
      (Continuous.prodMk (((continuous_const.add continuous_fst).sub
        ((continuous_fst.comp continuous_snd).pow 3)).sub
        ((continuous_snd.comp continuous_snd).pow 3)) continuous_snd)
  have hW_eq : W = (Set.Icc (-ε) ε ×ˢ (Set.univ : Set (ℝ × ℝ))).indicator
      (fun p ↦ surfaceKernel ν (c + p.1 - p.2.1 ^ 3 - p.2.2 ^ 3) p.2) := by
    ext p; dsimp only [W]; by_cases hp : p.1 ∈ Set.Icc (-ε) ε
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hp).elim,
        Set.indicator_of_mem (s := Set.Icc (-ε) ε ×ˢ Set.univ) ⟨hp, trivial⟩]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hp h).elim,
        Set.indicator_of_notMem (s := Set.Icc (-ε) ε ×ˢ Set.univ) (fun h ↦ hp h.1)]
  have hW_int : Integrable W (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hdom : Integrable ((Set.Icc (-ε) ε ×ˢ Box).indicator
        fun _ : ℝ × (ℝ × ℝ) ↦ sobolevSupNorm 0 ν * (3 * δ ^ 2)⁻¹) :=
      (integrableOn_const
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).measure_lt_top.ne
        ).integrable_indicator (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
    refine hdom.mono' (hW_eq ▸ hcont_K.aestronglyMeasurable.indicator
      (measurableSet_Icc.prod MeasurableSet.univ)) (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [W]
    by_cases hp1 : p.1 ∈ Set.Icc (-ε) ε
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hp1).elim]
      have hb := abs_surfaceKernel_le hν hsupp hδ hcoord hR (c + p.1 - p.2.1 ^ 3 - p.2.2 ^ 3) p.2
      by_cases hp2 : p.2 ∈ Box
      · rw [Set.indicator_of_mem (⟨hp1, hp2⟩ : p ∈ Set.Icc (-ε) ε ×ˢ Box)]
        rwa [Set.indicator_of_mem hp2] at hb
      · rw [Set.indicator_of_notMem (fun h : p ∈ Set.Icc (-ε) ε ×ˢ Box ↦ hp2 h.2)]
        rwa [Set.indicator_of_notMem hp2] at hb
    · rw [ite_eq_right_iff.mpr fun h ↦ (hp1 h).elim, abs_zero,
        Set.indicator_of_notMem (fun h : p ∈ Set.Icc (-ε) ε ×ˢ Box ↦ hp1 h.1)]
  have hlhs2 : (∫ y : ℝ × ℝ, ∫ t in Set.Icc (-ε) ε, surfaceKernel ν (c + t - y.1 ^ 3 - y.2 ^ 3) y) =
      ∫ y : ℝ × ℝ, ∫ t : ℝ, W (t, y) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [← integral_indicator measurableSet_Icc]
    congr 1; ext t; by_cases ht : t ∈ Set.Icc (-ε) ε
    · rw [Set.indicator_of_mem ht]; simp only [W, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]
    · rw [Set.indicator_of_notMem ht]; simp only [W, ite_eq_right_iff.mpr fun h ↦ (ht h).elim]
  have hrhs2 : (∫ t in Set.Icc (-ε) ε, surfaceIntegralZero ν (c + t)) =
      ∫ t : ℝ, ∫ y : ℝ × ℝ, W (t, y) := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; by_cases ht : t ∈ Set.Icc (-ε) ε
    · rw [Set.indicator_of_mem ht]; simp only [W, ite_eq_left_iff.mpr fun h ↦ (h ht).elim,
        surfaceIntegralZero]
    · rw [Set.indicator_of_notMem ht]; simp only [W, ite_eq_right_iff.mpr fun h ↦ (ht h).elim,
        integral_zero]
  rw [hlhs2, hrhs2, ← integral_prod_symm W hW_int, integral_prod W hW_int]

/-- Convergence of the $\varepsilon$-thickening limit to the $(y_1, y_2)$-surface integral when
$|y_0| \ge \delta > 0$ on $\mathrm{Supp}(\nu)$ and $X > 0$. -/
theorem tendsto_fiberRealDensity_surface_integral {ν : (Fin 3 → ℝ) → ℝ} (hν : Continuous ν)
    (hsupp : HasCompactSupport ν) {δ : ℝ} (hδ : 0 < δ) (hcoord : ∀ y ∈ tsupport ν, δ ≤ |y 0|)
    (a : ℝ) {X : ℝ} (hX : 0 < X) :
    Tendsto
      (fun ε : ℝ ↦ (2 * ε)⁻¹ * (X ^ 3)⁻¹ *
        ∫ y in {y : Fin 3 → ℝ | |(sumThreeCubes y - a) / X ^ 3| ≤ ε}, ν (fun i ↦ y i / X))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ y : ℝ × ℝ,
        ν ![Real.signedCbrt (a / X ^ 3 - y.1 ^ 3 - y.2 ^ 3), y.1, y.2] *
          |3 * Real.signedCbrt (a / X ^ 3 - y.1 ^ 3 - y.2 ^ 3) ^ 2|⁻¹)) := by
  refine (tendsto_icc_average_of_continuous
    (continuous_surfaceIntegralZero hν hsupp hδ hcoord).1 (a / X ^ 3)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (fiberThickening_eq_icc_surfaceIntegralZero hν hsupp hδ hcoord a hX hε).symm

/-- Surface-integral representation of $\sigma_{\infty, a, \nu}(X)$ over $\mathbb{R}^2$ when
$|y_0| \ge \delta > 0$ on $\mathrm{Supp}(\nu)$ and $X > 0$. -/
theorem fiberRealDensity_eq_surface_integral {ν : (Fin 3 → ℝ) → ℝ} (hν : Continuous ν)
    (hsupp : HasCompactSupport ν) {δ : ℝ} (hδ : 0 < δ) (hcoord : ∀ y ∈ tsupport ν, δ ≤ |y 0|)
    (a : ℝ) {X : ℝ} (hX : 0 < X) :
    fiberRealDensity a ν X =
      ∫ y : ℝ × ℝ,
        ν ![Real.signedCbrt (a / X ^ 3 - y.1 ^ 3 - y.2 ^ 3), y.1, y.2] *
          |3 * Real.signedCbrt (a / X ^ 3 - y.1 ^ 3 - y.2 ^ 3) ^ 2|⁻¹ := by
  rw [fiberRealDensity_def]
  exact (tendsto_fiberRealDensity_surface_integral hν hsupp hδ hcoord a hX).limUnder_eq

/-! ### 3. Smoothness and Uniform Derivative Bounds (Proposition 2.10) -/

private lemma eventuallyEq_iteratedDeriv {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) :
    ∀ m : ℕ, iteratedDeriv m f =ᶠ[𝓝 x] iteratedDeriv m g
  | 0 => by simpa using h
  | m + 1 => by
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      filter_upwards [(eventuallyEq_iteratedDeriv h m).eventually_nhds] with y hy
      exact Filter.EventuallyEq.deriv_eq hy

private lemma iteratedDeriv_const_mul_rpow_of_pos (c p : ℝ) :
    ∀ m : ℕ, ∀ {x : ℝ}, 0 < x →
      iteratedDeriv m (fun t : ℝ ↦ c * t ^ p) x =
        c * (∏ r ∈ Finset.range m, (p - (r : ℝ))) * x ^ (p - (m : ℝ))
  | 0, _, _ => by simp
  | m + 1, x, hx => by
      have hev : iteratedDeriv m (fun t : ℝ ↦ c * t ^ p) =ᶠ[𝓝 x]
          fun y : ℝ ↦ (c * ∏ r ∈ Finset.range m, (p - (r : ℝ))) * y ^ (p - (m : ℝ)) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact iteratedDeriv_const_mul_rpow_of_pos c p m hy
      rw [iteratedDeriv_succ, hev.deriv_eq,
        ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul _).deriv,
        Finset.prod_range_succ, show p - (m : ℝ) - 1 = p - ((m + 1 : ℕ) : ℝ) by push_cast; ring]
      ring

private lemma exists_abs_iteratedDeriv_cutoff_rpow_le {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (p c s : ℝ) (m : ℕ) (hpm : p - (m : ℝ) ≤ 0)
    (hpos : ∀ v : ℝ, 3 / 4 < v → g v = c * v ^ p)
    (hneg : ∀ v : ℝ, v < -3 / 4 → g v = s * c * (-v) ^ p) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ v : ℝ, |iteratedDeriv m g v| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuous_iteratedDeriv m (WithTop.coe_le_coe.mpr le_top)).continuousOn
  set P := |∏ r ∈ Finset.range m, (p - (r : ℝ))|
  have hpos_le : ∀ v : ℝ, 1 < v → |iteratedDeriv m g v| ≤ |c| * P := fun v hv ↦ by
    have hev : g =ᶠ[𝓝 v] fun w : ℝ ↦ c * w ^ p := by
      filter_upwards [Ioi_mem_nhds (by linarith : (3 / 4 : ℝ) < v)] with w hw
      exact hpos w (Set.mem_Ioi.mp hw)
    rw [(eventuallyEq_iteratedDeriv hev m).self_of_nhds,
      iteratedDeriv_const_mul_rpow_of_pos c p m (by linarith), abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg c) (abs_nonneg _))
      (Real.rpow_le_one_of_one_le_of_nonpos hv.le hpm)
  refine ⟨max 1 (max M₀ ((1 + |s|) * (|c| * P))), le_max_left _ _, fun v ↦ ?_⟩
  by_cases hv : |v| ≤ 1
  · exact (Real.norm_eq_abs _ ▸ hM₀ v (abs_le.mp hv)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · push Not at hv
    have hv0 : v ≠ 0 := by intro h0; subst h0; norm_num at hv
    rcases lt_or_gt_of_ne hv0 with hlt | hgt
    · have hv1 : 1 < -v := by rw [abs_of_neg hlt] at hv; linarith
      have hev : g =ᶠ[𝓝 v] s • (fun y ↦ g (-1 * y)) := by
        filter_upwards [Iio_mem_nhds (by linarith : v < -3 / 4)] with w hw
        have hw' : w < -3 / 4 := Set.mem_Iio.mp hw
        change g w = s * g (-1 * w)
        rw [hneg w hw', show -1 * w = -w by ring, hpos (-w) (by linarith)]; ring
      have hcd_neg : ContDiffAt ℝ m (fun y ↦ g (-1 * y)) v :=
        ((hg.comp ((contDiff_const (c := (-1 : ℝ))).mul contDiff_id)).contDiffAt.of_le
          (WithTop.coe_le_coe.mpr le_top))
      rw [(eventuallyEq_iteratedDeriv hev m).self_of_nhds,
        iteratedDeriv_const_smul hcd_neg,
        congr_fun (iteratedDeriv_comp_const_mul (hg.of_le (WithTop.coe_le_coe.mpr le_top)) (-1)) v,
        show -1 * v = -v by ring, smul_eq_mul, abs_mul, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul]
      exact (mul_le_mul (by linarith [abs_nonneg s]) (hpos_le (-v) hv1) (abs_nonneg _)
        (by positivity)).trans ((le_max_right _ _).trans (le_max_right _ _))
    · rw [abs_of_pos hgt] at hv
      exact (show |iteratedDeriv m g v| ≤ 1 * (|c| * P) by simpa using hpos_le v hv).trans
        ((mul_le_mul_of_nonneg_right (by linarith [abs_nonneg s]) (by positivity)).trans
          ((le_max_right _ _).trans (le_max_right _ _)))

private lemma exists_bound_iteratedDeriv_cbrtUnit (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m, 1 ≤ m → m ≤ k → ∀ v, |iteratedDeriv m cbrtUnit v| ≤ C := by
  have hsingle : ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, 1 ≤ C ∧ ∀ v, |iteratedDeriv m cbrtUnit v| ≤ C := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    refine exists_abs_iteratedDeriv_cutoff_rpow_le contDiff_cbrtUnit (1 / 3) 1 (-1) m
      (by linarith) (fun v hv ↦ ?_) (fun v hv ↦ ?_)
    · rw [cbrtUnit, outerCutoff_eq_one (by rw [abs_of_pos (by linarith)]; linarith),
        Real.signedCbrt_of_nonneg (by linarith), one_mul]
    · rw [cbrtUnit, outerCutoff_eq_one (by rw [abs_of_neg (by linarith)]; linarith),
        Real.signedCbrt_of_neg (by linarith)]; ring
  choose F hF1 hFb using fun m : {m : ℕ // 1 ≤ m} ↦ hsingle m.1 m.2
  refine ⟨1 + ∑ m ∈ (Finset.Icc 1 k).attach, F ⟨m.1, (Finset.mem_Icc.mp m.2).1⟩,
    le_add_of_nonneg_right (Finset.sum_nonneg fun m _ ↦ by
      linarith [hF1 ⟨m.1, (Finset.mem_Icc.mp m.2).1⟩]), fun m hm1 hmk v ↦ ?_⟩
  have hle := Finset.single_le_sum
    (f := fun q : {q // q ∈ Finset.Icc 1 k} ↦ F ⟨q.1, (Finset.mem_Icc.mp q.2).1⟩)
    (fun q _ ↦ by linarith [hF1 ⟨q.1, (Finset.mem_Icc.mp q.2).1⟩])
    (Finset.mem_attach _ ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmk⟩⟩)
  linarith [hFb ⟨m, hm1⟩ v]

private lemma exists_bound_iteratedDeriv_jacUnit (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m ≤ k, ∀ v, |iteratedDeriv m jacUnit v| ≤ C := by
  have hsingle : ∀ m : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ v, |iteratedDeriv m jacUnit v| ≤ C := fun m ↦ by
    refine exists_abs_iteratedDeriv_cutoff_rpow_le contDiff_jacUnit (-(2 : ℝ) / 3) 3⁻¹ 1 m
      (by linarith [Nat.cast_nonneg (α := ℝ) m]) (fun v hv ↦ ?_) (fun v hv ↦ ?_)
    · have hv0 : 0 ≤ v := by linarith
      rw [jacUnit, outerCutoff_eq_one (by rw [abs_of_nonneg hv0]; linarith), one_mul,
        Real.signedCbrt_of_nonneg hv0, mul_inv, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hv0, ← Real.rpow_neg hv0]; norm_num
    · have hvn : 0 ≤ -v := by linarith
      rw [jacUnit, outerCutoff_eq_one (by rw [abs_of_neg (by linarith)]; linarith), one_mul,
        Real.signedCbrt_of_neg (by linarith), neg_sq, mul_inv, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hvn, ← Real.rpow_neg hvn]; norm_num
  choose F hF1 hFb using hsingle
  refine ⟨1 + ∑ m ∈ Finset.range (k + 1), F m,
    le_add_of_nonneg_right (Finset.sum_nonneg fun m _ ↦ by linarith [hF1 m]), fun m hmk v ↦ ?_⟩
  have hle := Finset.single_le_sum (f := F) (fun q _ ↦ by linarith [hF1 q])
    (Finset.mem_range_succ_iff.mpr hmk)
  linarith [hFb m v]

private noncomputable def sliceDeriv (m : ℕ) (K : ℝ × (ℝ × ℝ) → ℝ) (p : ℝ × (ℝ × ℝ)) : ℝ :=
  iteratedDeriv m (fun s ↦ K (s, p.2)) p.1

private lemma contDiff_and_supp_sliceDeriv {K : ℝ × (ℝ × ℝ) → ℝ} (hK : ContDiff ℝ ∞ K)
    {Box : Set (ℝ × ℝ)} (hsupp : ∀ s y, y ∉ Box → K (s, y) = 0) :
    ∀ m : ℕ, ContDiff ℝ ∞ (sliceDeriv m K) ∧ ∀ s y, y ∉ Box → sliceDeriv m K (s, y) = 0
  | 0 => by
      have h0 : sliceDeriv 0 K = K := by ext ⟨s, y⟩; simp [sliceDeriv]
      exact ⟨h0 ▸ hK, fun s y hy ↦ by simp [sliceDeriv, hsupp s y hy]⟩
  | m + 1 => by
      obtain ⟨hcd_m, hsupp_m⟩ := contDiff_and_supp_sliceDeriv hK hsupp m
      have heq : sliceDeriv (m + 1) K = fun p ↦ fderiv ℝ (sliceDeriv m K) p (1, (0, 0)) := by
        ext p; rw [sliceDeriv, iteratedDeriv_succ]
        exact ((hcd_m.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt p.1
          ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
      have hcd_m1 : ContDiff ℝ ∞ (sliceDeriv (m + 1) K) := by
        rw [heq]
        exact ((ContinuousLinearMap.apply ℝ ℝ (1, (0, 0))).contDiff).comp
          (contDiff_infty_iff_fderiv.mp hcd_m).2
      refine ⟨hcd_m1, fun s y hy ↦ ?_⟩
      change iteratedDeriv (m + 1) (fun r ↦ K (r, y)) s = 0
      rw [iteratedDeriv_succ, show (iteratedDeriv m fun r ↦ K (r, y)) = 0 from
        funext fun r ↦ hsupp_m r y hy, deriv_zero]; rfl

private lemma contDiff_and_iteratedDeriv_parametric_integral {K : ℝ × (ℝ × ℝ) → ℝ}
    (hK : ContDiff ℝ ∞ K) {R : ℝ}
    (hsupp : ∀ s y, y ∉ Set.Icc (-R) R ×ˢ Set.Icc (-R) R → K (s, y) = 0) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ ∫ y : ℝ × ℝ, K (s, y)) ∧
      ∀ (k : ℕ) (s : ℝ),
        iteratedDeriv k (fun t : ℝ ↦ ∫ y : ℝ × ℝ, K (t, y)) s =
          ∫ y : ℝ × ℝ, iteratedDeriv k (fun t : ℝ ↦ K (t, y)) s := by
  set Box : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  have hBox_comp : IsCompact Box := isCompact_Icc.prod isCompact_Icc
  have hBox_meas : MeasurableSet Box := measurableSet_Icc.prod measurableSet_Icc
  have hstep : ∀ (m : ℕ) (s₀ : ℝ),
      HasDerivAt (fun s ↦ ∫ y : ℝ × ℝ, sliceDeriv m K (s, y))
        (∫ y : ℝ × ℝ, sliceDeriv (m + 1) K (s₀, y)) s₀ := by
    intro m s₀
    obtain ⟨hcd_m, hsupp_m⟩ := contDiff_and_supp_sliceDeriv hK hsupp m
    obtain ⟨hcd_m1, hsupp_m1⟩ := contDiff_and_supp_sliceDeriv hK hsupp (m + 1)
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := s₀ - 1) (b := s₀ + 1)).prod hBox_comp
      |>.exists_bound_of_continuousOn hcd_m1.continuous.continuousOn
    have hint_slice : ∀ s : ℝ, Integrable (fun y : ℝ × ℝ ↦ sliceDeriv m K (s, y)) := fun s ↦ by
      obtain ⟨N₀, hN₀⟩ := hBox_comp.exists_bound_of_continuousOn
        (hcd_m.continuous.comp (Continuous.prodMk continuous_const continuous_id)).continuousOn
      have hdom : Integrable (Box.indicator fun _ : ℝ × ℝ ↦ max N₀ 0) :=
        (integrableOn_const (C := max N₀ 0) hBox_comp.measure_lt_top.ne
          (by simp)).integrable_indicator hBox_meas
      have haesm : AEStronglyMeasurable (fun y : ℝ × ℝ ↦ sliceDeriv m K (s, y)) :=
        (hcd_m.continuous.comp (Continuous.prodMk continuous_const continuous_id)
          ).aestronglyMeasurable
      refine hdom.mono' haesm (Filter.Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ Box
      · rw [Set.indicator_of_mem hy]; exact (hN₀ y hy).trans (le_max_left N₀ 0)
      · rw [Set.indicator_of_notMem hy, hsupp_m s y hy, norm_zero]
    have hbound_int : Integrable (Box.indicator fun _ : ℝ × ℝ ↦ max M₀ 0) :=
      (integrableOn_const (C := max M₀ 0) hBox_comp.measure_lt_top.ne
        (by simp)).integrable_indicator hBox_meas
    have haesm1 : AEStronglyMeasurable (fun y : ℝ × ℝ ↦ sliceDeriv (m + 1) K (s₀, y)) :=
      (hcd_m1.continuous.comp (Continuous.prodMk continuous_const continuous_id)
        ).aestronglyMeasurable
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s y ↦ sliceDeriv m K (s, y)) (F' := fun s y ↦ sliceDeriv (m + 1) K (s, y))
      (Ioo_mem_nhds (by linarith : s₀ - 1 < s₀) (by linarith : s₀ < s₀ + 1))
      (Filter.Eventually.of_forall fun s ↦ (hint_slice s).aestronglyMeasurable)
      (hint_slice s₀) haesm1 (Filter.Eventually.of_forall fun y s hs ↦ ?_) hbound_int
      (Filter.Eventually.of_forall fun y s _ ↦ ?_)).2
    · by_cases hy : y ∈ Box
      · rw [Set.indicator_of_mem hy]
        exact (hM₀ (s, y) ⟨⟨hs.1.le, hs.2.le⟩, hy⟩).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hy, hsupp_m1 s y hy, norm_zero]
    · have hcd_s : ContDiff ℝ ∞ (fun t ↦ sliceDeriv m K (t, y)) :=
        hcd_m.comp (contDiff_id.prodMk contDiff_const)
      rw [show sliceDeriv (m + 1) K (s, y) = deriv (fun t ↦ sliceDeriv m K (t, y)) s by
        rw [sliceDeriv, iteratedDeriv_succ]; rfl]
      exact (hcd_s.differentiable (by simp)).differentiableAt.hasDerivAt
  have hiter : ∀ k : ℕ,
      iteratedDeriv k (fun t : ℝ ↦ ∫ y : ℝ × ℝ, K (t, y)) =
        fun s ↦ ∫ y : ℝ × ℝ, sliceDeriv k K (s, y) := by
    intro k; induction k with
    | zero => ext s; simp [sliceDeriv]
    | succ k ih => ext s; rw [iteratedDeriv_succ, ih, (hstep k s).deriv]
  refine ⟨contDiff_of_differentiable_iteratedDeriv (n := (⊤ : ℕ∞)) fun k _ ↦ ?_,
    fun k s ↦ by rw [hiter k]; rfl⟩
  rw [hiter k]; exact fun s ↦ (hstep k s).differentiableAt

private lemma case1_smooth_and_bound (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (f : (Fin 3 → ℝ) → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
        ∀ {δ R M : ℝ}, 0 < δ → δ ≤ 1 → 0 ≤ R → 0 ≤ M →
          (∀ z ∈ tsupport f, δ ≤ |z 0| ∧ ‖z‖ ≤ R) →
          (∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ M) →
          ContDiff ℝ ∞ (surfaceIntegralZero f) ∧
            ∀ t : ℝ, |iteratedDeriv k (surfaceIntegralZero f) t| ≤
              C * M * R ^ 2 * δ⁻¹ ^ (2 + 3 * k) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_bound_iteratedDeriv_cbrtUnit k
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_bound_iteratedDeriv_jacUnit k
  set C_ker : ℝ := ∑ n ∈ Finset.range (k + 1),
    (k.choose n : ℝ) * ((n.factorial : ℝ) * C₁ ^ n) * C₂
  refine ⟨max 1 (4 * C_ker), le_max_left _ _,
    fun f hf _hsupp δ R M hδ hδ1 hR hM hsupp_f hDf ↦ ?_⟩
  let K : ℝ × (ℝ × ℝ) → ℝ := fun p ↦
    f ![cbrtSmooth δ (p.1 - p.2.1 ^ 3 - p.2.2 ^ 3), p.2.1, p.2.2] *
      jacSmooth δ (p.1 - p.2.1 ^ 3 - p.2.2 ^ 3)
  have hsurf_eq : surfaceIntegralZero f = fun s ↦ ∫ y : ℝ × ℝ, K (s, y) :=
    funext fun s ↦ integral_congr_ae (Filter.Eventually.of_forall fun y ↦
      surfaceKernel_eq_smooth hδ (fun z hz ↦ (hsupp_f z hz).1) _ y)
  have hcd_K : ContDiff ℝ ∞ K := by
    have hu : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ p.1 - p.2.1 ^ 3 - p.2.2 ^ 3) :=
      (contDiff_fst.sub ((contDiff_fst.comp contDiff_snd).pow 3)).sub
        ((contDiff_snd.comp contDiff_snd).pow 3)
    have hvec : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦
        (![cbrtSmooth δ (p.1 - p.2.1 ^ 3 - p.2.2 ^ 3), p.2.1, p.2.2] : Fin 3 → ℝ)) :=
      contDiff_pi.mpr fun i ↦ by
        fin_cases i
        · exact (contDiff_cbrtSmooth δ).comp hu
        · exact contDiff_fst.comp contDiff_snd
        · exact contDiff_snd.comp contDiff_snd
    exact (hf.comp hvec).mul ((contDiff_jacSmooth δ).comp hu)
  have hK_box : ∀ s y, y ∉ Set.Icc (-R) R ×ˢ Set.Icc (-R) R → K (s, y) = 0 := fun s y hy ↦ by
    have hnot : (![cbrtSmooth δ (s - y.1 ^ 3 - y.2 ^ 3), y.1, y.2] : Fin 3 → ℝ) ∉ tsupport f :=
      fun hm ↦ by
        have hz := (hsupp_f _ hm).2
        have h1 : |y.1| ≤ R :=
          (Real.norm_eq_abs _ ▸ norm_le_pi_norm (![cbrtSmooth δ (s - y.1 ^ 3 - y.2 ^ 3), y.1, y.2] :
            Fin 3 → ℝ) 1).trans hz
        have h2 : |y.2| ≤ R :=
          (Real.norm_eq_abs _ ▸ norm_le_pi_norm (![cbrtSmooth δ (s - y.1 ^ 3 - y.2 ^ 3), y.1, y.2] :
            Fin 3 → ℝ) 2).trans hz
        exact hy ⟨abs_le.mp h1, abs_le.mp h2⟩
    simp [K, image_eq_zero_of_notMem_tsupport hnot]
  obtain ⟨hcd_int, hiter_int⟩ := contDiff_and_iteratedDeriv_parametric_integral hcd_K hK_box
  refine ⟨hsurf_eq ▸ hcd_int, fun t ↦ ?_⟩
  rw [hsurf_eq, hiter_int k t]
  set Box : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  set B_pt : ℝ := C_ker * M * δ⁻¹ ^ (2 + 3 * k)
  have hpt : ∀ y : ℝ × ℝ, |iteratedDeriv k (fun s ↦ K (s, y)) t| ≤
      Box.indicator (fun _ ↦ B_pt) y := by
    intro y
    by_cases hy : y ∈ Box
    · rw [Set.indicator_of_mem hy]
      let L₀ : ℝ →L[ℝ] (Fin 3 → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single 0 1)
      have hL₀_norm : ‖L₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by
        rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg r)]; intro i; fin_cases i <;> simp [L₀]
      let Φ_y : ℝ → (Fin 3 → ℝ) := (L₀ ∘ cbrtSmooth δ) + fun _ ↦ ![0, y.1, y.2]
      have hΦ_eq : ∀ w : ℝ, Φ_y w = ![cbrtSmooth δ w, y.1, y.2] := fun w ↦ by
        ext i; fin_cases i <;> simp [Φ_y, L₀]
      have hΦ_cd : ContDiff ℝ ∞ Φ_y :=
        (L₀.contDiff.comp (contDiff_cbrtSmooth δ)).add contDiff_const
      have hsub_eq : (fun s ↦ K (s, y)) =
          fun s ↦ ((f ∘ Φ_y) (s - (y.1 ^ 3 + y.2 ^ 3)) *
            jacSmooth δ (s - (y.1 ^ 3 + y.2 ^ 3))) := by
        ext s; simp only [K, Function.comp_apply, hΦ_eq]; ring_nf
      rw [hsub_eq, congr_fun (iteratedDeriv_comp_sub_const (n := k) (s := y.1 ^ 3 + y.2 ^ 3)
          (f := fun w ↦ (f ∘ Φ_y) w * jacSmooth δ w)) t,
        ← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      set u := t - (y.1 ^ 3 + y.2 ^ 3)
      refine (norm_iteratedFDeriv_mul_le (hf.comp hΦ_cd) (contDiff_jacSmooth δ) u
        (by simp)).trans ?_
      have hcomp_bd : ∀ n ≤ k, ‖iteratedFDeriv ℝ n (f ∘ Φ_y) u‖ ≤
          (n.factorial : ℝ) * M * (C₁ * δ⁻¹ ^ 3) ^ n := fun n hnk ↦ by
        refine norm_iteratedFDeriv_comp_le hf hΦ_cd (WithTop.coe_le_coe.mpr le_top) u
          (fun i hi ↦ hDf i (hi.trans hnk) (Φ_y u)) (fun m hm1 hmn ↦ ?_)
        rcases m with _ | m'
        · omega
        · rw [iteratedFDeriv_add_apply
            ((L₀.contDiff.comp (contDiff_cbrtSmooth δ)).contDiffAt.of_le
              (WithTop.coe_le_coe.mpr le_top))
            contDiffAt_const, iteratedFDeriv_succ_const, Pi.zero_apply, add_zero]
          have h1 : ‖iteratedFDeriv ℝ (m' + 1) (L₀ ∘ cbrtSmooth δ) u‖ ≤
              |iteratedDeriv (m' + 1) (cbrtSmooth δ) u| := by
            refine (L₀.norm_iteratedFDeriv_comp_left
              (contDiff_cbrtSmooth δ).contDiffAt (WithTop.coe_le_coe.mpr le_top)).trans ?_
            rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
            exact mul_le_of_le_one_left (abs_nonneg _) hL₀_norm
          have h2 : |iteratedDeriv (m' + 1) (cbrtSmooth δ) u| ≤
              (C₁ * δ⁻¹ ^ 3) ^ (m' + 1) := by
            change |iteratedDeriv (m' + 1) (fun w ↦ δ * cbrtUnit (δ⁻¹ ^ 3 * w)) u| ≤ _
            rw [iteratedDeriv_const_mul_field,
              congr_fun (iteratedDeriv_comp_const_mul
                (contDiff_cbrtUnit.of_le (WithTop.coe_le_coe.mpr le_top)) (δ⁻¹ ^ 3)) u,
              abs_mul, abs_mul, abs_of_pos hδ, abs_of_pos (by positivity), mul_pow]
            have hb := hb₁ (m' + 1) (by omega) (hmn.trans hnk) (δ⁻¹ ^ 3 * u)
            have hC_pow : C₁ * δ ≤ C₁ ^ (m' + 1) :=
              (mul_le_of_le_one_right (by linarith) hδ1).trans (le_self_pow₀ hC₁ (by omega))
            calc δ * ((δ⁻¹ ^ 3) ^ (m' + 1) * |iteratedDeriv (m' + 1) cbrtUnit (δ⁻¹ ^ 3 * u)|)
                ≤ δ * ((δ⁻¹ ^ 3) ^ (m' + 1) * C₁) := by gcongr
              _ = (C₁ * δ) * (δ⁻¹ ^ 3) ^ (m' + 1) := by ring
              _ ≤ C₁ ^ (m' + 1) * (δ⁻¹ ^ 3) ^ (m' + 1) :=
                  mul_le_mul_of_nonneg_right hC_pow (by positivity)
          exact h1.trans h2
      have hjac_bd : ∀ n ≤ k, ‖iteratedFDeriv ℝ (k - n) (jacSmooth δ) u‖ ≤
          C₂ * δ⁻¹ ^ (2 + 3 * (k - n)) := fun n _ ↦ by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
        change |iteratedDeriv (k - n) (fun w ↦ δ⁻¹ ^ 2 * jacUnit (δ⁻¹ ^ 3 * w)) u| ≤ _
        rw [iteratedDeriv_const_mul_field,
          congr_fun (iteratedDeriv_comp_const_mul
            (contDiff_jacUnit.of_le (WithTop.coe_le_coe.mpr le_top)) (δ⁻¹ ^ 3)) u,
          abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (by positivity), ← pow_mul,
          ← mul_assoc, ← pow_add]
        have hb := hb₂ (k - n) (Nat.sub_le k n) (δ⁻¹ ^ 3 * u)
        calc δ⁻¹ ^ (2 + 3 * (k - n)) * |iteratedDeriv (k - n) jacUnit (δ⁻¹ ^ 3 * u)|
            ≤ δ⁻¹ ^ (2 + 3 * (k - n)) * C₂ := by gcongr
          _ = C₂ * δ⁻¹ ^ (2 + 3 * (k - n)) := mul_comm _ _
      calc ∑ n ∈ Finset.range (k + 1),
            (k.choose n : ℝ) * ‖iteratedFDeriv ℝ n (f ∘ Φ_y) u‖ *
              ‖iteratedFDeriv ℝ (k - n) (jacSmooth δ) u‖
          ≤ ∑ n ∈ Finset.range (k + 1),
              (k.choose n : ℝ) * ((n.factorial : ℝ) * M * (C₁ * δ⁻¹ ^ 3) ^ n) *
                (C₂ * δ⁻¹ ^ (2 + 3 * (k - n))) := by
            gcongr with n hn
            · exact hcomp_bd n (Finset.mem_range_succ_iff.mp hn)
            · exact hjac_bd n (Finset.mem_range_succ_iff.mp hn)
        _ = B_pt := by
            simp only [B_pt, C_ker, Finset.sum_mul]
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            have hexp : 3 * n + (2 + 3 * (k - n)) = 2 + 3 * k := by
              have := Finset.mem_range_succ_iff.mp hn; omega
            rw [mul_pow, ← pow_mul]
            calc (k.choose n : ℝ) * ((n.factorial : ℝ) * M * (C₁ ^ n * δ⁻¹ ^ (3 * n))) *
                  (C₂ * δ⁻¹ ^ (2 + 3 * (k - n)))
                = (k.choose n : ℝ) * ((n.factorial : ℝ) * C₁ ^ n) * C₂ * M *
                    (δ⁻¹ ^ (3 * n) * δ⁻¹ ^ (2 + 3 * (k - n))) := by ring
              _ = (k.choose n : ℝ) * ((n.factorial : ℝ) * C₁ ^ n) * C₂ * M *
                    δ⁻¹ ^ (2 + 3 * k) := by rw [← pow_add, hexp]
    · rw [Set.indicator_of_notMem hy, show (fun s ↦ K (s, y)) = 0 from funext fun s ↦ hK_box s y hy]
      rcases k with _ | _ <;> simp
  have hdom_int : Integrable (Box.indicator fun _ : ℝ × ℝ ↦ B_pt) :=
    (integrableOn_const (C := B_pt)
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne (by simp)).integrable_indicator
      (measurableSet_Icc.prod measurableSet_Icc)
  have hvol_Box : volume.real Box = 4 * R ^ 2 := by
    rw [Measure.real_def, Measure.volume_eq_prod,
      show Box = Set.Icc (-R) R ×ˢ Set.Icc (-R) R from rfl,
      Measure.prod_prod, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [← Real.norm_eq_abs]
  calc ‖∫ y : ℝ × ℝ, iteratedDeriv k (fun s ↦ K (s, y)) t‖
      ≤ ∫ y : ℝ × ℝ, Box.indicator (fun _ ↦ B_pt) y :=
        (norm_integral_le_integral_norm _).trans <| integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hdom_int
          (Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hpt y)
    _ = 4 * C_ker * M * R ^ 2 * δ⁻¹ ^ (2 + 3 * k) := by
        rw [integral_indicator (measurableSet_Icc.prod measurableSet_Icc), setIntegral_const,
          smul_eq_mul, hvol_Box]; simp only [B_pt]; ring
    _ ≤ max 1 (4 * C_ker) * M * R ^ 2 * δ⁻¹ ^ (2 + 3 * k) := by
        have : 0 ≤ C_ker := Finset.sum_nonneg fun n _ ↦ by positivity
        gcongr; exact le_max_right 1 _

private def permLinearIsometry (j : Fin 3) : (Fin 3 → ℝ) ≃ₗᵢ[ℝ] (Fin 3 → ℝ) where
  toFun u := u ∘ Equiv.swap 0 j
  invFun u := u ∘ Equiv.swap 0 j
  left_inv u := by ext i; simp
  right_inv u := by ext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun i ↦ norm_le_pi_norm u (Equiv.swap 0 j i))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by
      have h := norm_le_pi_norm (u ∘ Equiv.swap 0 j) (Equiv.swap 0 j i)
      simpa [Function.comp_apply] using h)

private lemma fiberThickening_comp_swap (j : Fin 3) (a : ℝ) (g : (Fin 3 → ℝ) → ℝ)
    {X : ℝ} (hX : 0 < X) (ε : ℝ) :
    fiberThickening a (g ∘ permLinearIsometry j) X ε = fiberThickening a g X ε := by
  rw [fiberThickening_eq_one a _ hX ε, fiberThickening_eq_one a _ hX ε]; congr 1
  set S : Set (Fin 3 → ℝ) := {u | |sumThreeCubes u - a / X ^ 3| ≤ ε}
  have hS_m : MeasurableSet S :=
    (isClosed_le (contDiff_sumThreeCubes_real.continuous.sub continuous_const).abs
      continuous_const).measurableSet
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) (Equiv.swap 0 j)
  have hmp : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ ℝ) (Equiv.swap 0 j)
  rw [← integral_indicator hS_m, ← integral_indicator hS_m, ← hmp.integral_comp' (S.indicator g)]
  congr 1; ext u
  have he : e u = permLinearIsometry j u := by
    ext i
    change (Equiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) (Equiv.swap 0 j)) u i = u (Equiv.swap 0 j i)
    conv_lhs => rw [← Equiv.swap_apply_self 0 j i]
    rw [Equiv.piCongrLeft_apply_apply]
  have hmem : permLinearIsometry j u ∈ S ↔ u ∈ S := by
    change |sumThreeCubes (u ∘ Equiv.swap 0 j) - a / X ^ 3| ≤ ε ↔
      |sumThreeCubes u - a / X ^ 3| ≤ ε
    rw [sumThreeCubes_comp_perm]
  change S.indicator (g ∘ permLinearIsometry j) u = S.indicator g (e u)
  rw [he]
  by_cases hu : u ∈ S
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hmem.mpr hu)]; rfl
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hmem.mp hu)]

private noncomputable def partWeight : Fin 3 → (Fin 3 → ℝ) → ℝ
  | 0, u => outerCutoff (u 0)
  | 1, u => (1 - outerCutoff (u 0)) * outerCutoff (u 1)
  | 2, u => (1 - outerCutoff (u 0)) * (1 - outerCutoff (u 1)) * outerCutoff (u 2)

private lemma sum_partWeight_eq_one {u : Fin 3 → ℝ} (hu : 1 ≤ ‖u‖) :
    ∑ j : Fin 3, partWeight j u = 1 := by
  have hex : ∃ i : Fin 3, 1 ≤ |u i| := by
    by_contra! hall
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
    have hle : ‖u‖ ≤ max (max |u 0| |u 1|) |u 2| :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
        fin_cases i <;> simp [Real.norm_eq_abs, le_max_iff]
    have hlt : max (max |u 0| |u 1|) |u 2| < 1 := max_lt (max_lt h0 h1) h2
    linarith
  obtain ⟨i, hi⟩ := hex
  have hcut : outerCutoff (u i) = 1 := outerCutoff_eq_one (by linarith)
  have htel : ∑ j : Fin 3, partWeight j u =
      1 - (1 - outerCutoff (u 0)) * (1 - outerCutoff (u 1)) * (1 - outerCutoff (u 2)) := by
    rw [Fin.sum_univ_three]; simp only [partWeight]; ring
  rw [htel]
  have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi3 with rfl | rfl | rfl
  · rw [hcut]; ring
  · rw [hcut]; ring
  · rw [hcut]; ring

private lemma abs_coord_ge_of_mem_tsupport_partWeight {j : Fin 3} {u : Fin 3 → ℝ}
    (hu : u ∈ tsupport (partWeight j)) : 1 / 3 ≤ |u j| := by
  by_contra! hlt
  have hev : partWeight j =ᶠ[𝓝 u] 0 := by
    filter_upwards [(isOpen_lt (continuous_abs.comp (continuous_apply j)) continuous_const
      ).mem_nhds hlt] with w hw
    have hz : outerCutoff (w j) = 0 := outerCutoff_eq_zero (le_of_lt hw)
    have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hj3 with rfl | rfl | rfl
    · change outerCutoff (w 0) = 0; exact hz
    · change (1 - outerCutoff (w 0)) * outerCutoff (w 1) = 0; rw [hz, mul_zero]
    · change (1 - outerCutoff (w 0)) * (1 - outerCutoff (w 1)) * outerCutoff (w 2) = 0
      rw [hz, mul_zero]
  exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hu

private lemma contDiff_and_bound_partWeight (k : ℕ) :
    (∀ j : Fin 3, ContDiff ℝ ∞ (partWeight j)) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ (j : Fin 3) (m : ℕ), m ≤ k → ∀ u,
        ‖iteratedFDeriv ℝ m (partWeight j) u‖ ≤ C := by
  obtain ⟨C_φ, hC_φ0, hb_φ⟩ := unitPlateau_deriv_bound k
  set M₁ : ℝ := 1 + 3 ^ k * C_φ
  have hM₁ : 1 ≤ M₁ := le_add_of_nonneg_right (by positivity)
  let LCoord (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (3 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  let gCoord (i : Fin 3) : (Fin 3 → ℝ) → ℝ := unitPlateau ∘ LCoord i
  let fCoord (i : Fin 3) : (Fin 3 → ℝ) → ℝ := fun u ↦ (-1 : ℝ) * gCoord i u + 1
  have hg_val : ∀ i u, gCoord i u = unitPlateau (3 * u i) := fun i u ↦ by
    simp [gCoord, LCoord]
  have hg_cd : ∀ i, ContDiff ℝ ∞ (gCoord i) := fun i ↦
    unitPlateau_contDiff.comp (LCoord i).contDiff
  have hf_cd : ∀ i, ContDiff ℝ ∞ (fCoord i) := fun i ↦
    (contDiff_const.mul (hg_cd i)).add contDiff_const
  have hg_bd : ∀ i m, m ≤ k → ∀ u, ‖iteratedFDeriv ℝ m (gCoord i) u‖ ≤ M₁ := fun i m hmk u ↦ by
    have hL : ‖LCoord i‖ ≤ 3 := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      have h1 : |3 * v i| = 3 * |v i| := by rw [abs_mul, abs_of_pos (by positivity)]
      simpa [LCoord, Real.norm_eq_abs, h1] using
        mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (by norm_num : (0 : ℝ) ≤ 3)
    rw [show gCoord i = unitPlateau ∘ LCoord i from rfl,
      (LCoord i).iteratedFDeriv_comp_right
        (unitPlateau_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)) u (i := m) le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have hpow : ‖LCoord i‖ ^ m ≤ 3 ^ k :=
      (pow_le_pow_left₀ (norm_nonneg (LCoord i)) hL m).trans (pow_le_pow_right₀ (by norm_num) hmk)
    calc |iteratedDeriv m unitPlateau (LCoord i u)| * ‖LCoord i‖ ^ m
        ≤ C_φ * 3 ^ k := mul_le_mul (hb_φ m hmk (LCoord i u)) hpow (by positivity) hC_φ0
      _ ≤ M₁ := by linarith
  have hf_bd : ∀ i m, m ≤ k → ∀ u, ‖iteratedFDeriv ℝ m (fCoord i) u‖ ≤ M₁ := fun i m hmk u ↦ by
    rcases m with _ | m'
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      have hval : fCoord i u = outerCutoff (u i) := by
        simp only [fCoord, hg_val, outerCutoff]; ring
      rw [hval, abs_of_nonneg (outerCutoff_nonneg _)]
      exact (outerCutoff_le_one _).trans hM₁
    · have hf_fun : fCoord i = (fun w ↦ (-1 : ℝ) • gCoord i w) + fun _ ↦ 1 := by
        ext w; simp [fCoord]
      rw [hf_fun, iteratedFDeriv_add_apply
        (((hg_cd i).const_smul (-1 : ℝ)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        contDiffAt_const, iteratedFDeriv_succ_const, Pi.zero_apply, add_zero,
        show (fun y ↦ (-1 : ℝ) • gCoord i y) = (-1 : ℝ) • gCoord i from rfl,
        iteratedFDeriv_const_smul_apply
          ((hg_cd i).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
        norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul]
      exact hg_bd i (m' + 1) hmk u
  have hp0 : partWeight 0 = fCoord 0 := by
    ext u; simp only [partWeight, fCoord, hg_val, outerCutoff]; ring
  have hp1 : partWeight 1 = fun u ↦ gCoord 0 u * fCoord 1 u := by
    ext u; simp only [partWeight, fCoord, hg_val, outerCutoff]; ring
  have hp2 : partWeight 2 = fun u ↦ (gCoord 0 u * gCoord 1 u) * fCoord 2 u := by
    ext u; simp only [partWeight, fCoord, hg_val, outerCutoff]; ring
  have hcd_all : ∀ j : Fin 3, ContDiff ℝ ∞ (partWeight j) := fun j ↦ by
    fin_cases j
    · exact hp0 ▸ hf_cd 0
    · exact hp1 ▸ (hg_cd 0).mul (hf_cd 1)
    · exact hp2 ▸ ((hg_cd 0).mul (hg_cd 1)).mul (hf_cd 2)
  have hmul_bd : ∀ {A B_f : (Fin 3 → ℝ) → ℝ} {CA CB : ℝ}, ContDiff ℝ ∞ A → ContDiff ℝ ∞ B_f →
      0 ≤ CA → 0 ≤ CB → (∀ m ≤ k, ∀ u, ‖iteratedFDeriv ℝ m A u‖ ≤ CA) →
      (∀ m ≤ k, ∀ u, ‖iteratedFDeriv ℝ m B_f u‖ ≤ CB) →
      ∀ m ≤ k, ∀ u, ‖iteratedFDeriv ℝ m (fun v ↦ A v * B_f v) u‖ ≤ 2 ^ k * CA * CB := by
    intro A B_f CA CB hA hB hCA hCB hbA hbB m hmk u
    refine (norm_iteratedFDeriv_mul_le hA hB u (by simp)).trans ?_
    calc ∑ r ∈ Finset.range (m + 1),
          (m.choose r : ℝ) * ‖iteratedFDeriv ℝ r A u‖ * ‖iteratedFDeriv ℝ (m - r) B_f u‖
        ≤ ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) * CA * CB := by
          gcongr with r hr
          · exact hbA r ((Finset.mem_range_succ_iff.mp hr).trans hmk) u
          · exact hbB (m - r) ((Nat.sub_le m r).trans hmk) u
      _ = (∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ)) * CA * CB := by
          simp_rw [← Finset.sum_mul]
      _ = (2 : ℝ) ^ m * CA * CB := by
          rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ 2 ^ k * CA * CB :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hmk) hCA) hCB
  refine ⟨hcd_all, (2 ^ k) ^ 2 * M₁ ^ 3,
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ (by norm_num))) (one_le_pow₀ hM₁),
    fun j m hmk u ↦ ?_⟩
  have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hj3 with rfl | rfl | rfl
  · change ‖iteratedFDeriv ℝ m (partWeight 0) u‖ ≤ _
    rw [hp0]
    calc ‖iteratedFDeriv ℝ m (fCoord 0) u‖ ≤ M₁ := hf_bd 0 m hmk u
      _ = 1 * M₁ ^ 1 := by ring
      _ ≤ (2 ^ k) ^ 2 * M₁ ^ 3 :=
          mul_le_mul (one_le_pow₀ (one_le_pow₀ (by norm_num)))
            (pow_le_pow_right₀ hM₁ (by decide)) (by positivity) (by positivity)
  · change ‖iteratedFDeriv ℝ m (partWeight 1) u‖ ≤ _
    rw [hp1]
    calc ‖iteratedFDeriv ℝ m (fun v ↦ gCoord 0 v * fCoord 1 v) u‖
        ≤ 2 ^ k * M₁ * M₁ :=
          hmul_bd (hg_cd 0) (hf_cd 1) (by positivity) (by positivity) (hg_bd 0) (hf_bd 1) m hmk u
      _ = (2 ^ k) ^ 1 * M₁ ^ 2 := by ring
      _ ≤ (2 ^ k) ^ 2 * M₁ ^ 3 :=
          mul_le_mul (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by decide))
            (pow_le_pow_right₀ hM₁ (by decide)) (by positivity) (by positivity)
  · change ‖iteratedFDeriv ℝ m (partWeight 2) u‖ ≤ _
    rw [hp2]
    have hg01 := hmul_bd (hg_cd 0) (hg_cd 1) (by positivity) (by positivity) (hg_bd 0) (hg_bd 1)
    calc ‖iteratedFDeriv ℝ m (fun v ↦ (gCoord 0 v * gCoord 1 v) * fCoord 2 v) u‖
        ≤ 2 ^ k * (2 ^ k * M₁ * M₁) * M₁ :=
          hmul_bd ((hg_cd 0).mul (hg_cd 1)) (hf_cd 2) (by positivity) (by positivity) hg01
            (hf_bd 2) m hmk u
      _ = (2 ^ k) ^ 2 * M₁ ^ 3 := by ring

private noncomputable def rotPartition (ν : (Fin 3 → ℝ) → ℝ) (j : Fin 3) (z : Fin 3 → ℝ) : ℝ :=
  partWeight j ((annularSupportBound ν : ℝ) • permLinearIsometry j z) * ν (permLinearIsometry j z)

private lemma partition_fiberRealDensity_core {ν : (Fin 3 → ℝ) → ℝ} (hν : ContDiff ℝ ∞ ν)
    (hsupp : HasCompactSupport ν) (h0 : (0 : Fin 3 → ℝ) ∉ tsupport ν) :
    let B := annularSupportBound ν
    (∀ a X : ℝ, 0 < X → ∀ ε : ℝ,
      fiberThickening a ν X ε = ∑ j : Fin 3, fiberThickening a (rotPartition ν j) X ε) ∧
    (∀ j : Fin 3, ContDiff ℝ ∞ (rotPartition ν j) ∧ HasCompactSupport (rotPartition ν j) ∧
      ∀ z ∈ tsupport (rotPartition ν j), (3 * (B : ℝ))⁻¹ ≤ |z 0| ∧ ‖z‖ ≤ (B : ℝ)) := by
  intro B
  obtain ⟨hB1, hB_bounds⟩ :=
    isAnnularSupportBound_iff.mp (isAnnularSupportBound_annularSupportBound hsupp h0)
  let νPiece : Fin 3 → (Fin 3 → ℝ) → ℝ := fun j y ↦ partWeight j ((B : ℝ) • y) * ν y
  have hsum_ν : ∀ y : Fin 3 → ℝ, ν y = ∑ j : Fin 3, νPiece j y := fun y ↦ by
    by_cases hy : ν y = 0
    · simp [νPiece, hy]
    · have hmem : y ∈ tsupport ν := subset_tsupport ν (Function.mem_support.mpr hy)
      have hnorm : 1 ≤ ‖(B : ℝ) • y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact (inv_le_iff_one_le_mul₀' (by positivity)).mp (hB_bounds y hmem).1
      simp only [νPiece, ← Finset.sum_mul, sum_partWeight_eq_one hnorm, one_mul]
  have hcd_pw := (contDiff_and_bound_partWeight 0).1
  have hpiece_int : ∀ (j : Fin 3) (S : Set (Fin 3 → ℝ)),
      IntegrableOn (νPiece j) S := fun j S ↦ by
    have hsm : Continuous (fun y : Fin 3 → ℝ ↦ (B : ℝ) • y) := continuous_id.const_smul (B : ℝ)
    have hcont : Continuous (νPiece j) := ((hcd_pw j).continuous.comp hsm).mul hν.continuous
    have hcs : HasCompactSupport (νPiece j) :=
      HasCompactSupport.of_support_subset_isCompact hsupp fun y hy ↦
        subset_tsupport ν (Function.mem_support.mpr (right_ne_zero_of_mul hy))
    exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn
  refine ⟨fun a X hX ε ↦ ?_, fun j ↦ ?_⟩
  · rw [fiberThickening_eq_one a ν hX ε]
    set S : Set (Fin 3 → ℝ) := {u : Fin 3 → ℝ | |sumThreeCubes u - a / X ^ 3| ≤ ε}
    have hint_sum : (∫ u in S, ν u) = ∑ j : Fin 3, ∫ u in S, νPiece j u := by
      have hfn : ∀ u, ν u = (νPiece 0 u + νPiece 1 u) + νPiece 2 u := fun u ↦ by
        rw [hsum_ν u, Fin.sum_univ_three]
      have hadd12 : IntegrableOn (fun u ↦ νPiece 0 u + νPiece 1 u) S :=
        (hpiece_int 0 S).add (hpiece_int 1 S)
      simp_rw [hfn]
      rw [Fin.sum_univ_three, integral_add hadd12 (hpiece_int 2 S),
        integral_add (hpiece_int 0 S) (hpiece_int 1 S)]
    rw [hint_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (fiberThickening_eq_one a (νPiece j) hX ε).symm.trans
      (fiberThickening_comp_swap j a (νPiece j) hX ε).symm
  · have hcd_rot : ContDiff ℝ ∞ (rotPartition ν j) :=
      (((hcd_pw j).comp ((B : ℝ) • ContinuousLinearMap.id ℝ _).contDiff).mul hν).comp
        (permLinearIsometry j).toContinuousLinearEquiv.contDiff
    have hcs_piece : HasCompactSupport (νPiece j) :=
      HasCompactSupport.of_support_subset_isCompact hsupp fun y hy ↦
        subset_tsupport ν (Function.mem_support.mpr (right_ne_zero_of_mul hy))
    have hcs_rot : HasCompactSupport (rotPartition ν j) :=
      hcs_piece.comp_homeomorph (permLinearIsometry j).toHomeomorph
    refine ⟨hcd_rot, hcs_rot, fun z hz ↦ ?_⟩
    have hts_rot :
        tsupport (rotPartition ν j) =
          (permLinearIsometry j).toHomeomorph ⁻¹' tsupport (νPiece j) := by
      change tsupport (νPiece j ∘ (permLinearIsometry j).toHomeomorph) = _
      rw [tsupport, Function.support_comp_eq_preimage]
      exact ((permLinearIsometry j).toHomeomorph.preimage_closure _).symm
    rw [hts_rot, Set.mem_preimage] at hz
    have hy_ν : permLinearIsometry j z ∈ tsupport ν :=
      closure_minimal (fun w hw ↦
        subset_tsupport ν (Function.mem_support.mpr (right_ne_zero_of_mul hw)))
        (isClosed_tsupport ν) hz
    have hy_pw : (B : ℝ) • permLinearIsometry j z ∈ tsupport (partWeight j) := by
      by_contra hnot
      have hev_pw := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hsm : ContinuousAt (fun w : Fin 3 → ℝ ↦ (B : ℝ) • w) (permLinearIsometry j z) :=
        (continuous_id.const_smul (B : ℝ) :
          Continuous fun w : Fin 3 → ℝ ↦ (B : ℝ) • w).continuousAt
      have hev_p : νPiece j =ᶠ[𝓝 (permLinearIsometry j z)] 0 := by
        filter_upwards [hsm.preimage_mem_nhds hev_pw] with w hw
        change partWeight j ((B : ℝ) • w) * ν w = 0
        have hw' : partWeight j ((B : ℝ) • w) = 0 := by simpa using hw
        rw [hw', zero_mul]
      exact (notMem_tsupport_iff_eventuallyEq.mpr hev_p) hz
    have hcoord_pw := abs_coord_ge_of_mem_tsupport_partWeight hy_pw
    have hval : ((B : ℝ) • permLinearIsometry j z) j = (B : ℝ) * z 0 := by
      change (B : ℝ) * z (Equiv.swap 0 j j) = _; simp
    rw [hval, abs_mul, abs_of_pos (by positivity)] at hcoord_pw
    refine ⟨?_, ?_⟩
    · have hBpos : (0 : ℝ) < 3 * (B : ℝ) := by positivity
      rw [inv_le_iff_one_le_mul₀' hBpos]; linarith
    · simpa [(permLinearIsometry j).norm_map z] using (hB_bounds _ hy_ν).2

private lemma tendsto_fiberRealDensity_sum_surface {ν : (Fin 3 → ℝ) → ℝ} (hν : ContDiff ℝ ∞ ν)
    (hsupp : HasCompactSupport ν) (h0 : (0 : Fin 3 → ℝ) ∉ tsupport ν) (a : ℝ) {X : ℝ}
    (hX : 0 < X) :
    Tendsto (fun ε : ℝ ↦ fiberThickening a ν X ε) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ j : Fin 3, surfaceIntegralZero (rotPartition ν j) (a / X ^ 3))) := by
  obtain ⟨hsum_th, hrot⟩ := partition_fiberRealDensity_core hν hsupp h0
  have hB_pos : (0 : ℝ) < (3 * (annularSupportBound ν : ℝ))⁻¹ := by
    have := one_le_annularSupportBound ν; positivity
  have hterm : ∀ j : Fin 3,
      Tendsto (fun ε : ℝ ↦ fiberThickening a (rotPartition ν j) X ε) (𝓝[>] (0 : ℝ))
        (𝓝 (surfaceIntegralZero (rotPartition ν j) (a / X ^ 3))) := fun j ↦ by
    simpa only [fiberThickening, surfaceIntegralZero, surfaceKernel] using
      tendsto_fiberRealDensity_surface_integral (hrot j).1.continuous (hrot j).2.1 hB_pos
        (fun y hy ↦ ((hrot j).2.2 y hy).1) a hX
  have hfn : (fun ε : ℝ ↦ fiberThickening a ν X ε) =
      fun ε ↦ (fiberThickening a (rotPartition ν 0) X ε +
        fiberThickening a (rotPartition ν 1) X ε) +
          fiberThickening a (rotPartition ν 2) X ε := by
    ext ε; rw [hsum_th a X hX ε, Fin.sum_univ_three]
  rw [hfn, Fin.sum_univ_three]
  exact ((hterm 0).add (hterm 1)).add (hterm 2)

/-- Convergence of the $\varepsilon$-thickening limit defining $\sigma_{\infty, a, \nu}(X)$ for
all $\nu \in C^\infty_c(\mathbb{R}^3)$ with $0 \notin \mathrm{Supp}(\nu)$ and $X > 0$. -/
theorem tendsto_fiberRealDensity {ν : (Fin 3 → ℝ) → ℝ} (hν : ContDiff ℝ ∞ ν)
    (hsupp : HasCompactSupport ν) (h0 : (0 : Fin 3 → ℝ) ∉ tsupport ν) (a : ℝ) {X : ℝ}
    (hX : 0 < X) :
    Tendsto
      (fun ε : ℝ ↦ (2 * ε)⁻¹ * (X ^ 3)⁻¹ *
        ∫ y in {y : Fin 3 → ℝ | |(sumThreeCubes y - a) / X ^ 3| ≤ ε}, ν (fun i ↦ y i / X))
      (𝓝[>] (0 : ℝ)) (𝓝 (fiberRealDensity a ν X)) := by
  have htend := tendsto_fiberRealDensity_sum_surface hν hsupp h0 a hX
  rw [fiberRealDensity_def]
  exact htend.limUnder_eq.symm ▸ htend

/-- Convergence of the unit-scale $\varepsilon$-thickening limit defining
$\sigma_{\infty, t, \nu}(1)$ for all $\nu \in C^\infty_c(\mathbb{R}^3)$ with
$0 \notin \mathrm{Supp}(\nu)$. -/
theorem tendsto_fiberRealDensity_one {ν : (Fin 3 → ℝ) → ℝ} (hν : ContDiff ℝ ∞ ν)
    (hsupp : HasCompactSupport ν) (h0 : (0 : Fin 3 → ℝ) ∉ tsupport ν) (t : ℝ) :
    Tendsto
      (fun ε : ℝ ↦ (2 * ε)⁻¹ * ∫ u in {u : Fin 3 → ℝ | |sumThreeCubes u - t| ≤ ε}, ν u)
      (𝓝[>] (0 : ℝ)) (𝓝 (fiberRealDensity t ν 1)) := by
  refine (tendsto_fiberRealDensity hν hsupp h0 t one_pos).congr fun ε ↦ ?_
  exact (fiberThickening_eq_one t ν one_pos ε).trans (by simp)

private lemma fiberRealDensity_one_eq_sum_surface {ν : (Fin 3 → ℝ) → ℝ} (hν : ContDiff ℝ ∞ ν)
    (hsupp : HasCompactSupport ν) (h0 : (0 : Fin 3 → ℝ) ∉ tsupport ν) (t : ℝ) :
    fiberRealDensity t ν 1 = ∑ j : Fin 3, surfaceIntegralZero (rotPartition ν j) t := by
  have htend := tendsto_fiberRealDensity_sum_surface hν hsupp h0 t one_pos
  have heq : ∑ j : Fin 3, surfaceIntegralZero (rotPartition ν j) (t / (1 : ℝ) ^ 3) =
      ∑ j : Fin 3, surfaceIntegralZero (rotPartition ν j) t := by simp
  rw [heq] at htend
  rw [fiberRealDensity_def]; exact htend.limUnder_eq

/-- Uniform $L^\infty$ bound on the unit-scale $\varepsilon$-thickening averages over
$\varepsilon > 0$ and $t \in \mathbb{R}$, for $\nu \in C^\infty_c(\mathbb{R}^3)$ with
$0 \notin \mathrm{Supp}(\nu)$. -/
theorem exists_abs_thickening_integral_le {ν : (Fin 3 → ℝ) → ℝ} (hν : ContDiff ℝ ∞ ν)
    (hsupp : HasCompactSupport ν) (h0 : (0 : Fin 3 → ℝ) ∉ tsupport ν) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ t : ℝ,
      |(2 * ε)⁻¹ * ∫ u in {u : Fin 3 → ℝ | |sumThreeCubes u - t| ≤ ε}, ν u| ≤ M := by
  obtain ⟨hsum_th, hrot⟩ := partition_fiberRealDensity_core hν hsupp h0
  have hB_pos : (0 : ℝ) < (3 * (annularSupportBound ν : ℝ))⁻¹ := by
    have := one_le_annularSupportBound ν; positivity
  choose M_j hM_j0 hM_jb using fun j : Fin 3 ↦
    (continuous_surfaceIntegralZero (hrot j).1.continuous (hrot j).2.1 hB_pos
      (fun y hy ↦ ((hrot j).2.2 y hy).1)).2
  refine ⟨∑ j : Fin 3, M_j j, Finset.sum_nonneg fun j _ ↦ hM_j0 j, fun ε hε t ↦ ?_⟩
  rw [← fiberThickening_one, hsum_th t 1 one_pos ε]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [fiberThickening_eq_icc_surfaceIntegralZero (hrot j).1.continuous (hrot j).2.1 hB_pos
    (fun y hy ↦ ((hrot j).2.2 y hy).1) t one_pos hε, abs_mul, abs_of_pos (by positivity)]
  have hvol : volume.real (Set.Icc (-ε) ε) = 2 * ε := by
    rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hb : ‖∫ s in Set.Icc (-ε) ε, surfaceIntegralZero (rotPartition ν j) (t / 1 ^ 3 + s)‖ ≤
      M_j j * volume.real (Set.Icc (-ε) ε) :=
    norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top fun s _ ↦
      Real.norm_eq_abs _ ▸ hM_jb j _
  rw [Real.norm_eq_abs, hvol] at hb
  calc (2 * ε)⁻¹ * |∫ s in Set.Icc (-ε) ε, surfaceIntegralZero (rotPartition ν j) (t / 1 ^ 3 + s)|
      ≤ (2 * ε)⁻¹ * (M_j j * (2 * ε)) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = M_j j := by field_simp

/-- Smoothness $t \mapsto \sigma_{\infty, t, \nu}(1) \in C^\infty(\mathbb{R})$ for
$\nu \in C^\infty_c(\mathbb{R}^3)$ with $0 \notin \mathrm{Supp}(\nu)$. -/
theorem contDiff_fiberRealDensity_one {ν : (Fin 3 → ℝ) → ℝ} (hν : ContDiff ℝ ∞ ν)
    (hsupp : HasCompactSupport ν) (h0 : (0 : Fin 3 → ℝ) ∉ tsupport ν) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ fiberRealDensity t ν 1) := by
  rw [funext (fiberRealDensity_one_eq_sum_surface hν hsupp h0)]
  obtain ⟨_, hrot⟩ := partition_fiberRealDensity_core hν hsupp h0
  obtain ⟨_, _, hcase1⟩ := case1_smooth_and_bound 0
  set B := annularSupportBound ν
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast one_le_annularSupportBound ν
  have hterm : ∀ j : Fin 3, ContDiff ℝ ∞ (surfaceIntegralZero (rotPartition ν j)) := fun j ↦ by
    obtain ⟨M₀, hM₀, hb₀⟩ := (hrot j).2.1.exists_bound_iteratedFDeriv (hrot j).1 0
    exact (hcase1 _ (hrot j).1 (hrot j).2.1 (by positivity)
      (inv_le_one_of_one_le₀ (by linarith)) (by positivity) hM₀ (hrot j).2.2
      (fun i hi z ↦ hb₀ i hi z)).1
  have hsum_fn : (fun t : ℝ ↦ ∑ j : Fin 3, surfaceIntegralZero (rotPartition ν j) t) =
      (surfaceIntegralZero (rotPartition ν 0) + surfaceIntegralZero (rotPartition ν 1)) +
        surfaceIntegralZero (rotPartition ν 2) := by
    ext t; rw [Fin.sum_univ_three]; rfl
  rw [hsum_fn]
  exact ((hterm 0).add (hterm 1)).add (hterm 2)

/-- Compact support of $t \mapsto \sigma_{\infty, t, \nu}(1)$ when $\nu \in C_c(\mathbb{R}^3)$ and
$0 \notin \mathrm{Supp}(\nu)$. -/
theorem hasCompactSupport_fiberRealDensity_one {ν : (Fin 3 → ℝ) → ℝ}
    (hsupp : HasCompactSupport ν) (h0 : (0 : Fin 3 → ℝ) ∉ tsupport ν) :
    HasCompactSupport (fun t : ℝ ↦ fiberRealDensity t ν 1) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc <|
    (subset_tsupport _).trans
      (tsupport_fiberRealDensity_one_subset (isAnnularSupportBound_annularSupportBound hsupp h0))

/-- Explicit uniform derivative bound
$|\partial_{\tilde{a}}^k [\sigma_{\infty, X^3 \tilde{a}, \nu}(X)]|
\le C_k \|\nu\|_{k, \infty} B(\nu)^{4 + 4 k}$ for $\nu \in C^\infty_c(\mathbb{R}^3)$ with
$0 \notin \mathrm{Supp}(\nu)$ and $X > 0$. -/
theorem exists_abs_iteratedDeriv_fiberRealDensity_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ν : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ ν → HasCompactSupport ν →
        (0 : Fin 3 → ℝ) ∉ tsupport ν → ∀ a X : ℝ, 0 < X →
          |iteratedDeriv k (fun t : ℝ ↦ fiberRealDensity (X ^ 3 * t) ν X) (a / X ^ 3)| ≤
            C * sobolevSupNorm k ν * (annularSupportBound ν : ℝ) ^ (4 + 4 * k) := by
  obtain ⟨C_c1, hC_c1, hcase1⟩ := case1_smooth_and_bound k
  obtain ⟨hcd_pw, C_pw, hC_pw, hb_pw⟩ := contDiff_and_bound_partWeight k
  set C_mul : ℝ := 2 ^ k * C_pw * 3 ^ k
  set C_tot : ℝ := 3 * (C_c1 * C_mul * 3 ^ (2 + 3 * k))
  refine ⟨C_tot, by positivity, fun ν hν hsupp h0 a X hX ↦ ?_⟩
  have hfn_eq : (fun t : ℝ ↦ fiberRealDensity (X ^ 3 * t) ν X) =
      fun t : ℝ ↦ fiberRealDensity t ν 1 := funext fun t ↦ fiberRealDensity_mul_cube t ν hX
  rw [hfn_eq, funext (fiberRealDensity_one_eq_sum_surface hν hsupp h0)]
  obtain ⟨_, hrot⟩ := partition_fiberRealDensity_core hν hsupp h0
  set B := annularSupportBound ν
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast one_le_annularSupportBound ν
  let νPiece : Fin 3 → (Fin 3 → ℝ) → ℝ := fun j y ↦ partWeight j ((B : ℝ) • y) * ν y
  have hpiece_bd : ∀ (j : Fin 3) (i : ℕ), i ≤ k → ∀ z : Fin 3 → ℝ,
      ‖iteratedFDeriv ℝ i (rotPartition ν j) z‖ ≤ C_mul * (B : ℝ) ^ k * sobolevSupNorm k ν := by
    intro j i hik z
    rw [show rotPartition ν j = νPiece j ∘ permLinearIsometry j from rfl,
      (permLinearIsometry j).norm_iteratedFDeriv_comp_right _ z i]
    set y := permLinearIsometry j z
    let LB : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (B : ℝ) • ContinuousLinearMap.id ℝ _
    have hLB_norm : ‖LB‖ ≤ (B : ℝ) := ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      fun v ↦ by simp [LB, norm_smul]
    have hpw_B : ∀ m ≤ i, ‖iteratedFDeriv ℝ m (partWeight j ∘ LB) y‖ ≤ C_pw * (B : ℝ) ^ m := by
      intro m hmi
      rw [LB.iteratedFDeriv_comp_right
        ((hcd_pw j).of_le (WithTop.coe_le_coe.mpr le_top)) y (i := m) le_rfl]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul (hb_pw j m (hmi.trans hik) (LB y))
        (pow_le_pow_left₀ (norm_nonneg LB) hLB_norm m) (by positivity) (by positivity)
    refine (norm_iteratedFDeriv_mul_le ((hcd_pw j).comp LB.contDiff) hν y (by simp)).trans ?_
    calc ∑ m ∈ Finset.range (i + 1),
          (i.choose m : ℝ) * ‖iteratedFDeriv ℝ m (partWeight j ∘ LB) y‖ *
            ‖iteratedFDeriv ℝ (i - m) ν y‖
        ≤ ∑ m ∈ Finset.range (i + 1),
            (i.choose m : ℝ) * (C_pw * (B : ℝ) ^ k) * (3 ^ k * sobolevSupNorm k ν) := by
          gcongr with m hm
          · have hmi := Finset.mem_range_succ_iff.mp hm
            exact (hpw_B m hmi).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hB1 (hmi.trans hik)) (by positivity))
          · have hm_sub : i - m ≤ k := (Nat.sub_le i m).trans hik
            exact (norm_iteratedFDeriv_le_sobolevSupNorm hm_sub hν hsupp y).trans
              (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm_sub)
                (sobolevSupNorm_nonneg k ν))
      _ = (2 : ℝ) ^ i * C_pw * 3 ^ k * (B : ℝ) ^ k * sobolevSupNorm k ν := by
          simp_rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
            Nat.cast_ofNat]; ring
      _ ≤ C_mul * (B : ℝ) ^ k * sobolevSupNorm k ν := by
          have h2 : (2 : ℝ) ^ i ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hik
          have hnn : 0 ≤ C_pw * 3 ^ k * (B : ℝ) ^ k * sobolevSupNorm k ν :=
            mul_nonneg (by positivity) (sobolevSupNorm_nonneg k ν)
          simpa [C_mul, mul_assoc] using mul_le_mul_of_nonneg_right h2 hnn
  have hsurf_j : ∀ j : Fin 3, ContDiff ℝ ∞ (surfaceIntegralZero (rotPartition ν j)) ∧
      ∀ t : ℝ, |iteratedDeriv k (surfaceIntegralZero (rotPartition ν j)) t| ≤
        (C_c1 * C_mul * 3 ^ (2 + 3 * k)) * sobolevSupNorm k ν * (B : ℝ) ^ (4 + 4 * k) := by
    intro j
    have hc := hcase1 (rotPartition ν j) (hrot j).1 (hrot j).2.1
      (by positivity : (0 : ℝ) < (3 * (B : ℝ))⁻¹) (inv_le_one_of_one_le₀ (by linarith))
      (by positivity : (0 : ℝ) ≤ B)
      (mul_nonneg (by positivity) (sobolevSupNorm_nonneg k ν))
      (hrot j).2.2 (hpiece_bd j)
    refine ⟨hc.1, fun t ↦ (hc.2 t).trans (le_of_eq ?_)⟩
    rw [inv_inv, mul_pow]
    calc C_c1 * (C_mul * (B : ℝ) ^ k * sobolevSupNorm k ν) * (B : ℝ) ^ 2 *
          (3 ^ (2 + 3 * k) * (B : ℝ) ^ (2 + 3 * k))
        = (C_c1 * C_mul * 3 ^ (2 + 3 * k)) * sobolevSupNorm k ν *
            ((B : ℝ) ^ k * (B : ℝ) ^ 2 * (B : ℝ) ^ (2 + 3 * k)) := by ring
      _ = (C_c1 * C_mul * 3 ^ (2 + 3 * k)) * sobolevSupNorm k ν * (B : ℝ) ^ (4 + 4 * k) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
  have hsum_fn : (fun t : ℝ ↦ ∑ j : Fin 3, surfaceIntegralZero (rotPartition ν j) t) =
      (surfaceIntegralZero (rotPartition ν 0) + surfaceIntegralZero (rotPartition ν 1)) +
        surfaceIntegralZero (rotPartition ν 2) := by
    ext t; rw [Fin.sum_univ_three]; rfl
  rw [hsum_fn]
  have hcd0 := (hsurf_j 0).1; have hcd1 := (hsurf_j 1).1; have hcd2 := (hsurf_j 2).1
  have hadd_iter : ∀ {F₁ F₂ : ℝ → ℝ}, ContDiff ℝ ∞ F₁ → ContDiff ℝ ∞ F₂ → ∀ s : ℝ,
      |iteratedDeriv k (F₁ + F₂) s| ≤ |iteratedDeriv k F₁ s| + |iteratedDeriv k F₂ s| := by
    intro F₁ F₂ h₁ h₂ s
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedFDeriv_add_apply
        (h₁.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        (h₂.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
    have hna := norm_add_le (iteratedFDeriv ℝ k F₁ s) (iteratedFDeriv ℝ k F₂ s)
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using hna
  calc |iteratedDeriv k ((surfaceIntegralZero (rotPartition ν 0) +
          surfaceIntegralZero (rotPartition ν 1)) +
          surfaceIntegralZero (rotPartition ν 2)) (a / X ^ 3)|
      ≤ |iteratedDeriv k (surfaceIntegralZero (rotPartition ν 0)) (a / X ^ 3)| +
          |iteratedDeriv k (surfaceIntegralZero (rotPartition ν 1)) (a / X ^ 3)| +
          |iteratedDeriv k (surfaceIntegralZero (rotPartition ν 2)) (a / X ^ 3)| :=
        (hadd_iter (hcd0.add hcd1) hcd2 _).trans (add_le_add (hadd_iter hcd0 hcd1 _) le_rfl)
    _ ≤ C_tot * sobolevSupNorm k ν * (B : ℝ) ^ (4 + 4 * k) := by
        have hb0 := (hsurf_j 0).2 (a / X ^ 3)
        have hb1 := (hsurf_j 1).2 (a / X ^ 3)
        have hb2 := (hsurf_j 2).2 (a / X ^ 3)
        simp only [C_tot]; linarith

/-- Uniform derivative bound $|\partial_{\tilde{a}}^k [\sigma_{\infty, a, \nu}(X)]| \ll_k
\|\nu\|_{k, \infty} B(\nu)^{A_0 + A_1 k}$ with $A_0, A_1 \in [1, 10]$ over all
$\nu \in C^\infty_c(\mathbb{R}^3)$ ($0 \notin \mathrm{Supp}(\nu)$) and $(a, X) \in \mathbb{R} \times
\mathbb{R}_{> 0}$. -/
theorem exists_uniform_bound_iteratedDeriv_fiberRealDensity :
    ∃ A₀ A₁ : ℕ, A₀ ∈ Set.Icc 1 10 ∧ A₁ ∈ Set.Icc 1 10 ∧
      ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ ν : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ ν → HasCompactSupport ν →
          (0 : Fin 3 → ℝ) ∉ tsupport ν → ∀ a X : ℝ, 0 < X →
            |iteratedDeriv k (fun t : ℝ ↦ fiberRealDensity (X ^ 3 * t) ν X) (a / X ^ 3)| ≤
              C * sobolevSupNorm k ν * (annularSupportBound ν : ℝ) ^ (A₀ + A₁ * k) :=
  ⟨4, 4, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    exists_abs_iteratedDeriv_fiberRealDensity_le⟩

end Papers.arxiv_2304_08674
