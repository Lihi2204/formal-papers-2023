module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Maheux, "Upper bounds for the
   blow-up time of the 2-d parabolic-elliptic Patlak-Keller-Segel model of chemotaxis",
   arXiv:2306.07076, https://arxiv.org/abs/2306.07076, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129487. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07076.BetaVariance

import PaperLib.Analysis.PDE.HeatKernel.PlanarLaplace
import TauCeti.Analysis.PDE.HeatKernel.Smoothing
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Gaussian Initial Datum, Critical Time, Virial Bound, and $L^q$ Norms

Formalizes the Gaussian initial datum $n_0(x) = M p_\sigma(x - z_0)$ and its core analytic
properties in Section 4.1 (`lines 2760–2855`) of Patrick Maheux, *"Upper bounds for the blow-up
time of the 2-d parabolic-elliptic Patlak-Keller-Segel model of chemotaxis"* (`arXiv:2306.07076`,
`main.tex`): integrability, total mass, radial monotonicity, second
moment, barycenter, $2$-variance (`\eqref{var2}`), centered heat weight, exact critical time
$T^*_c(n_0) = \sigma \cdot 2M / (M - 8\pi)$ (`\eqref{gaussianexam}`), classical virial comparison
$T^*_v(n_0) < T^*_c(n_0)$, and exact $L^q$ / $L^\infty$ norms.

## Main declarations

* `Papers.arxiv_2306_07076.pksGaussianInitial`,
  `Papers.arxiv_2306_07076.pksGaussianInitial_def`,
  `Papers.arxiv_2306_07076.pksGaussianInitial_translate`,
  `Papers.arxiv_2306_07076.pksGaussianInitial_nonneg`,
  `Papers.arxiv_2306_07076.pksGaussianInitial_ae_nonneg`,
  `Papers.arxiv_2306_07076.integrable_pksGaussianInitial`,
  `Papers.arxiv_2306_07076.integral_pksGaussianInitial`,
  `Papers.arxiv_2306_07076.isRadiallyNonincreasingAt_pksGaussianInitial`,
  `Papers.arxiv_2306_07076.integrable_norm_sq_mul_heatKernel`,
  `Papers.arxiv_2306_07076.integral_norm_sq_mul_heatKernel`,
  `Papers.arxiv_2306_07076.integrable_norm_sq_mul_pksGaussianInitial`,
  `Papers.arxiv_2306_07076.pksVirialBarycenter_pksGaussianInitial`,
  `Papers.arxiv_2306_07076.pksBetaVariance_two_pksGaussianInitial`:
  Gaussian initial datum, mass, symmetry, second moment, barycenter, and $2$-variance.
* `Papers.arxiv_2306_07076.pksHeatWeight_pksGaussianInitial_center`,
  `Papers.arxiv_2306_07076.pksCriticalTime_pksGaussianInitial_eq`,
  `Papers.arxiv_2306_07076.maximalExistenceTime_le_pksGaussianInitial`,
  `Papers.arxiv_2306_07076.pksVirialBound_pksGaussianInitial_eq`,
  `Papers.arxiv_2306_07076.pksVirialBound_lt_pksCriticalTime_pksGaussianInitial`:
  centered heat weight, exact critical time $T^*_c(n_0)$, and strict virial comparison.
* `Papers.arxiv_2306_07076.memLp_pksGaussianInitial`,
  `Papers.arxiv_2306_07076.eLpNorm_pksGaussianInitial_eq`,
  `Papers.arxiv_2306_07076.eLpNormEssSup_pksGaussianInitial_eq`:
  exact $L^q$ ($1 \le q < \infty$) and $L^\infty$ norms of `pksGaussianInitial`.

## Source correspondence

* `main.tex` (`arXiv:2306.07076`):
  * Section 4.1 (`lines 2760–2855`): `\eqref{var2}` (`lines 2762–2776`, `2835–2839`),
    `\eqref{gaussianexam}` (`lines 2777–2855`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07076

open Filter MeasureTheory Module Real Set Topology TauCeti PatlakKellerSegel
  PaperLib.MeasureTheory
open scoped ENNReal NNReal

/-! ### 1. Gaussian Initial Datum, Barycenter, and 2-Variance -/

section InitialDatum

/-- Gaussian initial density $n_0(x) := M p_\sigma(x - z_0)$ on $\mathbb{R}^2$. -/
def pksGaussianInitial (M σ : ℝ) (z₀ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  M * heatKernel σ (x - z₀)

/-- Definitional expansion of `pksGaussianInitial`. -/
theorem pksGaussianInitial_def (M σ : ℝ) (z₀ x : EuclideanSpace ℝ (Fin 2)) :
    pksGaussianInitial M σ z₀ x = M * heatKernel σ (x - z₀) := by rfl

/-- Spatial translation covariance of `pksGaussianInitial`. -/
@[simp, grind =]
theorem pksGaussianInitial_translate (M σ : ℝ) (z₀ x : EuclideanSpace ℝ (Fin 2)) :
    pksGaussianInitial M σ z₀ (x + z₀) = pksGaussianInitial M σ 0 x := by
  simp only [pksGaussianInitial_def, add_sub_cancel_right, sub_zero]

/-- Pointwise nonnegativity of `pksGaussianInitial M σ z₀` for `0 ≤ M` and `0 < σ`. -/
theorem pksGaussianInitial_nonneg {M σ : ℝ} (hM : 0 ≤ M) (hσ : 0 < σ)
    (z₀ x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ pksGaussianInitial M σ z₀ x :=
  (pksGaussianInitial_def M σ z₀ x).symm ▸ mul_nonneg hM (heatKernel_pos hσ _).le

/-- Almost everywhere nonnegativity of `pksGaussianInitial M σ z₀` for `0 ≤ M` and `0 < σ`. -/
theorem pksGaussianInitial_ae_nonneg {M σ : ℝ} (hM : 0 ≤ M) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) : 0 ≤ᵐ[volume] pksGaussianInitial M σ z₀ :=
  ae_of_all _ fun x ↦ pksGaussianInitial_nonneg hM hσ z₀ x

/-- Integrability of `pksGaussianInitial M σ z₀` on `ℝ²` for `0 < σ`. -/
theorem integrable_pksGaussianInitial (M : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) : Integrable (pksGaussianInitial M σ z₀) :=
  ((integrable_heatKernel hσ).comp_sub_right z₀).const_mul M |>.congr
    (Eventually.of_forall fun x ↦ (pksGaussianInitial_def M σ z₀ x).symm)

/-- Exact total mass `∫ x, pksGaussianInitial M σ z₀ x = M` for `0 < σ`. -/
theorem integral_pksGaussianInitial (M : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    ∫ x : EuclideanSpace ℝ (Fin 2), pksGaussianInitial M σ z₀ x = M := by
  simp_rw [pksGaussianInitial_def]
  rw [integral_const_mul, integral_sub_right_eq_self (heatKernel σ) z₀,
    integral_heatKernel hσ, mul_one]

/-- Centered radial non-increasing monotonicity of `pksGaussianInitial M σ z₀` around `z₀`. -/
theorem isRadiallyNonincreasingAt_pksGaussianInitial {M σ : ℝ} (hM : 0 ≤ M) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    IsRadiallyNonincreasingAt (pksGaussianInitial M σ z₀) z₀ :=
  (isRadiallyNonincreasingAt_iff _ _).mpr fun x y hxy ↦ by
    simp only [pksGaussianInitial_def, add_sub_cancel_right]
    exact mul_le_mul_of_nonneg_left
      ((isRadiallyDecreasing_def _).mp (isRadiallyDecreasing_heatKernel hσ) hxy) hM

private lemma heatKernel_fin_two_apply {σ : ℝ} (x : EuclideanSpace ℝ (Fin 2)) :
    heatKernel σ x = (4 * π * σ)⁻¹ * Real.exp (-‖x‖ ^ 2 / (4 * σ)) := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  rw [heatKernel_apply, hdim]; norm_num [Real.rpow_neg_one]

private lemma norm_sq_mul_heatKernel_eq (σ : ℝ) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 * heatKernel σ x) =
      fun x ↦ (fun r : ℝ ↦ r ^ 2 * ((4 * π * σ)⁻¹ * Real.exp (-r ^ 2 / (4 * σ)))) ‖x‖ :=
  funext fun x ↦ by rw [heatKernel_fin_two_apply]

/-- Integrability of `x ↦ ‖x‖ ^ 2 * heatKernel σ x` on `ℝ²` for `0 < σ`. -/
theorem integrable_norm_sq_mul_heatKernel {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 * heatKernel σ x) := by
  rw [norm_sq_mul_heatKernel_eq, integrable_radial_two_iff (by simp)
    (fun r : ℝ ↦ r ^ 2 * ((4 * π * σ)⁻¹ * Real.exp (-r ^ 2 / (4 * σ))))]
  have hsq := (integrableOn_Ioi_mul_comp_sq_iff
    (fun ρ : ℝ ↦ ρ ^ 1 * Real.exp (-((4 * σ)⁻¹ * ρ)))).mpr
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 (by positivity : 0 < (4 * σ)⁻¹))
  refine IntegrableOn.congr_fun (hsq.const_mul (4 * π * σ)⁻¹) (fun r _ ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul, pow_one]; ring_nf

/-- Exact second moment `∫ x, ‖x‖ ^ 2 * heatKernel σ x = 4 * σ` for `0 < σ`. -/
theorem integral_norm_sq_mul_heatKernel {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 * heatKernel σ x = 4 * σ := by
  rw [norm_sq_mul_heatKernel_eq, integral_radial_two_eq (by simp)
    (fun r : ℝ ↦ r ^ 2 * ((4 * π * σ)⁻¹ * Real.exp (-r ^ 2 / (4 * σ))))]
  let f : ℝ → ℝ := fun ρ ↦ ρ ^ 1 * Real.exp (-((4 * σ)⁻¹ * ρ))
  rw [setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ show
      r * (r ^ 2 * ((4 * π * σ)⁻¹ * Real.exp (-r ^ 2 / (4 * σ)))) =
        (4 * π * σ)⁻¹ * (r * f (r ^ 2)) by dsimp only [f]; rw [pow_one]; ring_nf,
    integral_const_mul,
    show 2 * π * ((4 * π * σ)⁻¹ * ∫ r in Set.Ioi (0 : ℝ), r * f (r ^ 2)) =
      π * (4 * π * σ)⁻¹ * (2 * ∫ r in Set.Ioi (0 : ℝ), r * f (r ^ 2)) by ring,
    integral_mul_comp_sq_Ioi f]
  dsimp only [f]; rw [TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 (by positivity : 0 < (4 * σ)⁻¹)]
  have hpi : π ≠ 0 := pi_ne_zero; have hσne : σ ≠ 0 := hσ.ne'; norm_num; field_simp

/-- Finite second moment `Integrable (fun x ↦ ‖x‖ ^ 2 * pksGaussianInitial M σ z₀ x)`. -/
theorem integrable_norm_sq_mul_pksGaussianInitial (M : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 * pksGaussianInitial M σ z₀ x) := by
  have h0 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖x‖ ^ (2 : ℝ) * pksGaussianInitial M σ 0 x) := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ‖x‖ ^ (2 : ℝ) * pksGaussianInitial M σ 0 x) =
        fun x ↦ M * (‖x‖ ^ 2 * heatKernel σ x) := funext fun x ↦ by
      rw [Real.rpow_two, pksGaussianInitial_def, sub_zero]; ring
    rw [hfun]
    exact (integrable_norm_sq_mul_heatKernel hσ).const_mul M
  refine ((integrable_norm_sub_rpow_mul (integrable_pksGaussianInitial M hσ 0)
    (by norm_num : (1 : ℝ) ≤ 2) h0 (-z₀)).comp_sub_right z₀).congr
    (Eventually.of_forall fun x ↦ ?_)
  simp only [sub_neg_eq_add, sub_add_cancel, Real.rpow_two, pksGaussianInitial_def, sub_zero]

/-- Normalized virial barycenter of `pksGaussianInitial M σ z₀` equals `z₀` (`0 < M`, `0 < σ`). -/
theorem pksVirialBarycenter_pksGaussianInitial {M σ : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksVirialBarycenter (pksGaussianInitial M σ z₀) = z₀ := by
  have h0_smul_eq : ∫ x : EuclideanSpace ℝ (Fin 2), heatKernel σ x • x = 0 := by
    have hneg :=
      integral_neg_eq_self (fun x : EuclideanSpace ℝ (Fin 2) ↦ heatKernel σ x • x) volume
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ heatKernel σ (-x) • (-x)) =
        fun x ↦ -(heatKernel σ x • x) from funext fun x ↦ by rw [heatKernel_neg, smul_neg],
      integral_neg] at hneg
    have hadd : (∫ x : EuclideanSpace ℝ (Fin 2), heatKernel σ x • x) +
        (∫ x : EuclideanSpace ℝ (Fin 2), heatKernel σ x • x) = 0 := by
      nth_rw 2 [← hneg]; exact add_neg_cancel _
    rw [← two_smul ℝ] at hadd; exact (smul_eq_zero.mp hadd).resolve_left two_ne_zero
  have hM_smul : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ M • (heatKernel σ x • x)) :=
    (integrable_smul_of_rpow (integrable_heatKernel hσ) (by norm_num : (1 : ℝ) ≤ 2)
      (by simpa only [Real.rpow_two] using integrable_norm_sq_mul_heatKernel hσ)).smul M
  have hshift : ∫ x : EuclideanSpace ℝ (Fin 2), pksGaussianInitial M σ z₀ x • x = M • z₀ := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ pksGaussianInitial M σ z₀ x • x) =
        fun x ↦ (M * heatKernel σ (x - z₀)) • x from
          funext fun x ↦ by rw [pksGaussianInitial_def],
      ← integral_add_right_eq_self (fun x ↦ (M * heatKernel σ (x - z₀)) • x) z₀,
      show (fun x : EuclideanSpace ℝ (Fin 2) ↦ (M * heatKernel σ (x + z₀ - z₀)) • (x + z₀)) =
        fun x ↦ M • (heatKernel σ x • x) + (M * heatKernel σ x) • z₀ from funext fun x ↦ by
          rw [add_sub_cancel_right, smul_add, mul_smul],
      integral_add hM_smul (((integrable_heatKernel hσ).const_mul M).smul_const z₀),
      integral_smul, h0_smul_eq, smul_zero, zero_add, integral_smul_const,
      integral_const_mul, integral_heatKernel hσ, mul_one]
  rw [pksVirialBarycenter_def, integral_pksGaussianInitial M hσ z₀, hshift, smul_smul,
    inv_mul_cancel₀ hM.ne', one_smul]

/-- Exact 2-variance `V₂(n₀) = 4 * σ` for `pksGaussianInitial M σ z₀`. -/
theorem pksBetaVariance_two_pksGaussianInitial {M σ : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksBetaVariance (pksGaussianInitial M σ z₀) 2 = 4 * σ := by
  rw [pksBetaVariance_two, integral_pksGaussianInitial M hσ z₀,
    pksVirialBarycenter_pksGaussianInitial hM hσ z₀,
    show (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - z₀‖ ^ 2 * pksGaussianInitial M σ z₀ x) =
      fun x ↦ M * (‖x - z₀‖ ^ 2 * heatKernel σ (x - z₀)) from funext fun x ↦ by
        rw [pksGaussianInitial_def]; ring,
    integral_const_mul,
    integral_sub_right_eq_self
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 * heatKernel σ y) z₀,
    integral_norm_sq_mul_heatKernel hσ, ← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]

end InitialDatum

/-! ### 2. Exact Critical Time and Virial Comparison -/

section CriticalTimeAndVirial

/-- Exact centered heat weight `H_{z₀, n₀}(s) = M * s / (s + σ)` for `0 < σ` and `0 < s`. -/
theorem pksHeatWeight_pksGaussianInitial_center (M : ℝ) {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksHeatWeight (pksGaussianInitial M σ z₀) z₀ s = M * s / (s + σ) := by
  have htrans := pksHeatWeight_translate (pksGaussianInitial M σ z₀) 0 z₀ s
  rw [zero_add] at htrans
  rw [← htrans, show (fun x : EuclideanSpace ℝ (Fin 2) ↦ pksGaussianInitial M σ z₀ (x + z₀)) =
      (M • heatKernel σ) from funext fun x ↦ by
    simp only [pksGaussianInitial_def, add_sub_cancel_right, Pi.smul_apply, smul_eq_mul],
    pksHeatWeight_smul, pksHeatWeight_eq_heatKernel_convolution _ 0 hs,
    heatKernel_convolution_heatKernel hs hσ, heatKernel_fin_two_apply, norm_zero, sq, mul_zero,
    neg_zero, zero_div, Real.exp_zero, mul_one]
  have hpi : π ≠ 0 := pi_ne_zero; have hssig : s + σ ≠ 0 := (add_pos hs hσ).ne'; field_simp

/-- Exact critical time `T^*_c(n₀) = σ * (2 * M / (M - 8 * π))` for `8 * π < M`, `0 < σ`. -/
theorem pksCriticalTime_pksGaussianInitial_eq {M σ : ℝ} (hM : 8 * π < M) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksCriticalTime (pksGaussianInitial M σ z₀) = σ * (2 * M / (M - 8 * π)) := by
  have hMpos : 0 < M := by linarith [pi_pos]
  have hmass : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), pksGaussianInitial M σ z₀ x := by
    rwa [integral_pksGaussianInitial M hσ z₀]
  rw [pksCriticalTime_eq_center_of_radiallyNonincreasingAt
    (integrable_pksGaussianInitial M hσ z₀) (pksGaussianInitial_ae_nonneg hMpos.le hσ z₀) hmass
    (isRadiallyNonincreasingAt_pksGaussianInitial hMpos.le hσ z₀)]
  set s₀ : ℝ := σ * (2 * M / (M - 8 * π))
  have hs₀ : 0 < s₀ := mul_pos hσ (div_pos (by positivity) (sub_pos.mpr hM))
  refine pksCriticalTimeAt_eq_of_heatWeight_eq (integrable_pksGaussianInitial M hσ z₀)
    (pksGaussianInitial_ae_nonneg hMpos.le hσ z₀) hmass hs₀ ?_
  have hden1 : M - 8 * π ≠ 0 := (sub_pos.mpr hM).ne'
  have hσne : σ ≠ 0 := hσ.ne'
  rw [pksHeatWeight_pksGaussianInitial_center M hσ hs₀ z₀,
    integral_pksGaussianInitial M hσ z₀, pksThresholdMass_def,
    show s₀ + σ = σ * (3 * M - 8 * π) / (M - 8 * π) by dsimp only [s₀]; field_simp; ring]
  dsimp only [s₀]; field_simp

/-- Maximal existence time bound for `pksGaussianInitial M σ z₀`:
`T_star ≤ σ * (2 * M / (M - 8 * π))`. -/
theorem maximalExistenceTime_le_pksGaussianInitial {M σ : ℝ} {z₀ : EuclideanSpace ℝ (Fin 2)}
    {T_star : ℝ≥0∞} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hM : 8 * π < M) (hσ : 0 < σ)
    (hn : IsNonnegTwoDPKSMildSolutionUpTo (pksGaussianInitial M σ z₀) T_star n) :
    T_star.toReal ≤ σ * (2 * M / (M - 8 * π)) ∧
      T_star ≤ ENNReal.ofReal (σ * (2 * M / (M - 8 * π))) := by
  have htc := maximalExistenceTime_le_pksCriticalTime hn
    (by rwa [integral_pksGaussianInitial M hσ z₀])
  rwa [pksCriticalTime_pksGaussianInitial_eq hM hσ z₀] at htc

/-- Exact classical virial bound `T^*_v(n₀) = σ * (8 * π / (M - 8 * π))`. -/
theorem pksVirialBound_pksGaussianInitial_eq {M σ : ℝ} (hM : 8 * π < M) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksVirialBound (pksGaussianInitial M σ z₀) = σ * (8 * π / (M - 8 * π)) := by
  rw [pksVirialBound_def, pksBetaVariance_two_pksGaussianInitial (by linarith [pi_pos]) hσ z₀,
    integral_pksGaussianInitial M hσ z₀]; ring

/-- Strict virial comparison `T^*_v(n₀) < T^*_c(n₀)` for supercritical Gaussian initial data. -/
theorem pksVirialBound_lt_pksCriticalTime_pksGaussianInitial {M σ : ℝ} (hM : 8 * π < M)
    (hσ : 0 < σ) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksVirialBound (pksGaussianInitial M σ z₀) <
      pksCriticalTime (pksGaussianInitial M σ z₀) := by
  rw [pksVirialBound_pksGaussianInitial_eq hM hσ z₀,
    pksCriticalTime_pksGaussianInitial_eq hM hσ z₀]
  exact mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_right (by linarith [pi_pos]) (sub_pos.mpr hM)) hσ

end CriticalTimeAndVirial

/-! ### 3. $L^q$ Norms of the Gaussian Initial Datum -/

section LpNorms

/-- `MemLp (pksGaussianInitial M σ z₀) q volume` for all `q : ℝ≥0∞`, `M : ℝ`, and `0 < σ`. -/
theorem memLp_pksGaussianInitial (M : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {q : ℝ≥0∞} :
    MemLp (pksGaussianInitial M σ z₀) q volume := by
  rw [show pksGaussianInitial M σ z₀ = fun x ↦ (M • heatKernel σ) (x - z₀) from
    funext fun x ↦ by rw [pksGaussianInitial_def, Pi.smul_apply, smul_eq_mul]]
  exact ((memLp_heatKernel hσ).const_smul M).comp_measurePreserving
    (measurePreserving_sub_right volume z₀)

private lemma eLpNorm_pksGaussianInitial_eq_ennreal {M : ℝ} (hM : 0 ≤ M) (σ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) (q : ℝ≥0∞) :
    eLpNorm (pksGaussianInitial M σ z₀) q volume =
      ENNReal.ofReal M * eLpNorm (heatKernel σ : EuclideanSpace ℝ (Fin 2) → ℝ) q volume := by
  have hm : AEStronglyMeasurable (M • (heatKernel σ : EuclideanSpace ℝ (Fin 2) → ℝ)) volume :=
    ((contDiff_heatKernel (k := ⊤) σ).continuous.const_smul M).aestronglyMeasurable
  have hcomp : pksGaussianInitial M σ z₀ = (M • heatKernel σ) ∘ fun x ↦ x - z₀ :=
    funext fun x ↦ by
      rw [pksGaussianInitial_def, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  rw [hcomp, eLpNorm_comp_measurePreserving hm (measurePreserving_sub_right volume z₀),
    eLpNorm_const_smul, Real.eNorm_eq_ofReal hM]

/-- Exact finite-exponent $L^q$ norm of `pksGaussianInitial M σ z₀` (`1 ≤ q < ⊤`, `0 ≤ M`,
`0 < σ`). -/
theorem eLpNorm_pksGaussianInitial_eq {M σ : ℝ} (hM : 0 ≤ M) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hqtop : q < ⊤) :
    (eLpNorm (pksGaussianInitial M σ z₀) q volume).toReal =
      M * q.toReal ^ (-(1 / q.toReal)) * (4 * π * σ) ^ (1 / q.toReal - 1) := by
  have hdim : (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
  rw [eLpNorm_pksGaussianInitial_eq_ennreal hM σ z₀ q,
    eLpNorm_heatKernel_eq hσ (zero_lt_one.trans_le hq1).ne' hqtop.ne, hdim,
    ← ENNReal.ofReal_mul hM, ENNReal.toReal_ofReal (by positivity),
    show -(2 : ℝ) / (2 * q.toReal) = -(1 / q.toReal) by ring,
    show -(2 : ℝ) / 2 * (1 - 1 / q.toReal) = 1 / q.toReal - 1 by ring]; ring

/-- Exact $L^\infty$ norm of `pksGaussianInitial M σ z₀` (`0 ≤ M`, `0 < σ`). -/
theorem eLpNormEssSup_pksGaussianInitial_eq {M σ : ℝ} (hM : 0 ≤ M) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    (eLpNormEssSup (pksGaussianInitial M σ z₀) volume).toReal = M / (4 * π * σ) := by
  have hm := (integrable_pksGaussianInitial M hσ z₀).aestronglyMeasurable
  have hdim : (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
  rw [← eLpNorm_exponent_top hm, eLpNorm_pksGaussianInitial_eq_ennreal hM σ z₀ ⊤,
    eLpNorm_heatKernel_top hσ, hdim, show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one,
    ← ENNReal.ofReal_mul hM, ENNReal.toReal_ofReal (by positivity), div_eq_mul_inv]

end LpNorms

end Papers.arxiv_2306_07076

end
