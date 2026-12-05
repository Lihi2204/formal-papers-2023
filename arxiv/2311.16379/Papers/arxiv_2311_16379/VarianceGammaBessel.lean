module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. H. Nzokem, "Enhanced Fractional Fourier
   Transform (FRFT) scheme based on closed Newton-Cotes rules", arXiv:2311.16379,
   https://arxiv.org/abs/2311.16379. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Basset Integral Disproof, Analytic Continuation, and Modified Bessel ODE

Section 4.1 of `Enhanced_FRFT.tex` (lines 562–570) quotes the
Basset–Macdonald integral representation `eq:l04` for `K_α(z)` on the closed sector
`|arg(z)| ≤ π / 4` alongside the modified Bessel differential equation `eq:l04a`.

This module formalizes:
1. **Boundary disproof of `eq:l04`**: at `z = exp (I * π / 4)` (`‖z‖ = 1`, `arg z = π / 4`,
   `z ^ 2 = I`, `(z ^ 2).re = 0`), the Basset integrand diverges near `t = 0` for every `α ≥ 0`.
2. **Sharp repair on the open sector `|arg(z)| < π / 4`**: equivalence with
   `0 < z.re ∧ |z.im| < z.re` (for `z ≠ 0`), integrability for all `α : ℝ`, analyticity on
   `bassetSector`, agreement with `Real.besselK` on `(0, ∞)`, analytic continuation via
   `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`, and the modified Bessel ODE `eq:l04a`.

## Main declarations

* `Papers.arxiv_2311_16379.bassetIntegrand`, `Papers.arxiv_2311_16379.bassetIntegral`,
  `Papers.arxiv_2311_16379.bassetSector`.
* `Papers.arxiv_2311_16379.abs_arg_lt_pi_div_four_iff`,
  `Papers.arxiv_2311_16379.re_sq_pos_of_abs_arg_lt`.
* `Papers.arxiv_2311_16379.basset_boundary_point_props`,
  `Papers.arxiv_2311_16379.not_integrableOn_bassetIntegrand_exp_pi_div_four`.
* `Papers.arxiv_2311_16379.basset_integrableOn_of_abs_arg_lt`,
  `Papers.arxiv_2311_16379.analyticOnNhd_bassetIntegral`,
  `Papers.arxiv_2311_16379.complex_besselK_eq_basset_integral_of_abs_arg_lt`.
* `Papers.arxiv_2311_16379.eq_l04a_bessel_ode`,
  `Papers.arxiv_2311_16379.eq_l04a_basset_ode`.

## Source correspondence

* `Enhanced_FRFT.tex` (`arXiv:2311.16379`, Section 4.1):
  - `\label{eq:l04}` (L563–565): `bassetIntegrand`, `bassetIntegral`,
    `not_integrableOn_bassetIntegrand_exp_pi_div_four`,
    `basset_integrableOn_of_abs_arg_lt`,
    `complex_besselK_eq_basset_integral_of_abs_arg_lt`.
  - `\label{eq:l04a}` (L568–570): `eq_l04a_bessel_ode`, `eq_l04a_basset_ode`.

## Formalization Notes

* `\label{eq:l04}` (`Enhanced_FRFT.tex:564`) states `|arg(z)| ≤ π / 4`, which fails on the
  boundary `|arg(z)| = π / 4` when `α ≥ 0`; the sharp domain for `z ≠ 0` is `|arg(z)| < π / 4`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology Real

namespace Papers.arxiv_2311_16379

/-! ### Basset Integrand, Basset Integral, and Open Quarter-Plane Sector -/

/-- Integrand `t ↦ cexp (-t - z^2 / (4t)) * t^(-(α + 1))` appearing in the Basset integral
`eq:l04`. -/
def bassetIntegrand (α : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-(t : ℂ) - z ^ 2 / (4 * (t : ℂ))) * (t : ℂ) ^ (-(α + 1 : ℂ))

/-- Unfolding formula for `bassetIntegrand`. -/
theorem bassetIntegrand_def (α : ℝ) (z : ℂ) (t : ℝ) :
    bassetIntegrand α z t =
      Complex.exp (-(t : ℂ) - z ^ 2 / (4 * (t : ℂ))) * (t : ℂ) ^ (-(α + 1 : ℂ)) := by
  rfl

/-- Basset integral representation `(1 / 2) * (z / 2)^α * ∫ t in Ioi 0, bassetIntegrand α z t`. -/
def bassetIntegral (α : ℝ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (z / 2) ^ (α : ℂ) * ∫ t in Set.Ioi (0 : ℝ), bassetIntegrand α z t

/-- Unfolding formula for `bassetIntegral`. -/
theorem bassetIntegral_def (α : ℝ) (z : ℂ) :
    bassetIntegral α z =
      (1 / 2 : ℂ) * (z / 2) ^ (α : ℂ) *
        ∫ t in Set.Ioi (0 : ℝ), bassetIntegrand α z t := by
  rfl

/-- Open quarter-plane `{z : ℂ | 0 < z.re ∧ |z.im| < z.re}` (`|arg z| < π / 4` for `z ≠ 0`). -/
def bassetSector : Set ℂ := {z : ℂ | 0 < z.re ∧ |z.im| < z.re}

/-- Membership characterization for `bassetSector`. -/
theorem mem_bassetSector_iff {z : ℂ} : z ∈ bassetSector ↔ 0 < z.re ∧ |z.im| < z.re := by rfl

/-- `bassetSector` is open in `ℂ`. -/
theorem isOpen_bassetSector : IsOpen bassetSector :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) Complex.continuous_re)

/-- `bassetSector` is convex (hence preconnected). -/
theorem convex_bassetSector : Convex ℝ bassetSector := by
  have h1 : Convex ℝ {z : ℂ | (0 : ℝ) < z.re} := convex_halfSpace_re_gt 0
  have h2 : Convex ℝ {z : ℂ | (0 : ℝ) < z.re - z.im} :=
    convex_halfSpace_gt ⟨fun _ _ ↦ by simp; ring, fun _ _ ↦ by simp; ring⟩ 0
  have h3 : Convex ℝ {z : ℂ | (0 : ℝ) < z.re + z.im} :=
    convex_halfSpace_gt ⟨fun _ _ ↦ by simp; ring, fun _ _ ↦ by simp; ring⟩ 0
  have heq : bassetSector =
      {z : ℂ | (0 : ℝ) < z.re} ∩ ({z : ℂ | (0 : ℝ) < z.re - z.im} ∩
        {z : ℂ | (0 : ℝ) < z.re + z.im}) := by
    ext z; simp only [bassetSector, mem_inter_iff, mem_ofPred_eq, abs_lt]; constructor
    · rintro ⟨hz, ha, hb⟩; exact ⟨hz, by linarith, by linarith⟩
    · rintro ⟨hz, ha, hb⟩; exact ⟨hz, by linarith, by linarith⟩
  rw [heq]
  exact h1.inter (h2.inter h3)

private lemma arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have h := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [← Complex.tan_arg z, Real.arctan_tan h.1 h.2]

/-- For `z ≠ 0`, `|z.arg| < π / 4 ↔ 0 < z.re ∧ |z.im| < z.re`. -/
theorem abs_arg_lt_pi_div_four_iff {z : ℂ} (hz : z ≠ 0) :
    |z.arg| < Real.pi / 4 ↔ 0 < z.re ∧ |z.im| < z.re := by
  have htan1 : Real.arctan 1 = Real.pi / 4 := by
    rw [← Real.tan_pi_div_four]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  constructor
  · intro harg
    have hpi2 : |z.arg| < Real.pi / 2 := lt_trans harg (by linarith [Real.pi_pos])
    have hre : 0 < z.re := (Complex.abs_arg_lt_pi_div_two_iff.mp hpi2).resolve_right hz
    refine ⟨hre, ?_⟩
    rw [arg_eq_arctan_of_re_pos hre] at harg
    have hdiv : |z.im / z.re| < 1 := by
      rw [abs_lt]
      have h1 := (abs_lt.mp harg).1
      have h2 := (abs_lt.mp harg).2
      rw [← htan1, ← Real.arctan_neg] at h1
      rw [← htan1] at h2
      exact ⟨Real.arctan_lt_arctan_iff.mp h1, Real.arctan_lt_arctan_iff.mp h2⟩
    rwa [abs_div, abs_of_pos hre, div_lt_one hre] at hdiv
  · rintro ⟨hre, him⟩
    rw [arg_eq_arctan_of_re_pos hre, abs_lt]
    have hdiv : |z.im / z.re| < 1 := by rwa [abs_div, abs_of_pos hre, div_lt_one hre]
    rw [abs_lt] at hdiv
    rw [← htan1, ← Real.arctan_neg]
    exact ⟨Real.arctan_lt_arctan_iff.mpr hdiv.1, Real.arctan_lt_arctan_iff.mpr hdiv.2⟩

/-- For `z ≠ 0` with `|z.arg| < π / 4`, both `(z ^ 2).re > 0` and `z.re > 0`. -/
theorem re_sq_pos_of_abs_arg_lt {z : ℂ} (hz : z ≠ 0) (harg : |z.arg| < Real.pi / 4) :
    0 < (z ^ 2).re ∧ 0 < z.re := by
  obtain ⟨hre, him⟩ := (abs_arg_lt_pi_div_four_iff hz).mp harg
  have hsq : z.im ^ 2 < z.re ^ 2 := by
    rw [← sq_abs z.im]
    exact sq_lt_sq' (by linarith [abs_nonneg z.im]) him
  refine ⟨?_, hre⟩
  rw [sq, Complex.mul_re]
  linarith

/-! ### Boundary Disproof of `eq:l04` at `z = exp (I * π / 4)` -/

/-- Properties of the boundary ray point `z = exp (I * π / 4)` (`|arg z| = π / 4`, `z^2 = I`). -/
theorem basset_boundary_point_props :
    let z : ℂ := Complex.exp (Complex.I * Real.pi / 4)
    ‖z‖ = 1 ∧ z.arg = Real.pi / 4 ∧ |z.arg| ≤ Real.pi / 4 ∧ z ^ 2 = Complex.I ∧
      (z ^ 2).re = 0 := by
  intro z
  have hz_eq : z = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    dsimp only [z]; congr 1; push_cast; ring
  have hnorm : ‖z‖ = 1 := by rw [hz_eq]; exact Complex.norm_exp_ofReal_mul_I _
  have harg : z.arg = Real.pi / 4 := by
    rw [arg_eq_arctan_of_re_pos Complex.re_exp_I_mul_pi_div_four_pos.1]
    change Real.arctan (z.im / z.re) = Real.pi / 4
    rw [hz_eq, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, Real.sin_pi_div_four,
      Real.cos_pi_div_four, div_self (by positivity), ← Real.tan_pi_div_four]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsq := Complex.re_exp_I_mul_pi_div_four_pos.2
  refine ⟨hnorm, harg, by rw [harg, abs_of_pos (by positivity)], hsq, ?_⟩
  rw [hsq, Complex.I_re]

/-- **Boundary disproof of `eq:l04`**: at `z = exp (I * π / 4)` (so `|arg z| ≤ π / 4`), the Basset
integrand fails to be integrable on `(0, ∞)` for every `α ≥ 0`. -/
theorem not_integrableOn_bassetIntegrand_exp_pi_div_four {α : ℝ} (hα : 0 ≤ α) :
    ¬ IntegrableOn (bassetIntegrand α (Complex.exp (Complex.I * Real.pi / 4))) (Ioi 0) := by
  intro hint
  set z : ℂ := Complex.exp (Complex.I * Real.pi / 4)
  have hsq : z ^ 2 = Complex.I := basset_boundary_point_props.2.2.2.1
  have hIoc : IntegrableOn (bassetIntegrand α z) (Ioc 0 1) :=
    hint.mono_set Ioc_subset_Ioi_self
  have hinv : IntegrableOn (fun t : ℝ ↦ Real.exp (-1) * t⁻¹) (Ioc 0 1) := by
    refine hIoc.norm.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hnorm : ‖bassetIntegrand α z t‖ = Real.exp (-t) * t ^ (-(α + 1)) := by
      rw [bassetIntegrand_def, norm_mul, Complex.norm_exp, hsq]
      have hre : (-(t : ℂ) - Complex.I / (4 * (t : ℂ))).re = -t := by
        have hdiv : Complex.I / (4 * (t : ℂ)) = ((4 * t)⁻¹ : ℝ) * Complex.I := by
          push_cast; ring
        rw [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, hdiv]
        simp
      have hcpow : ‖(t : ℂ) ^ (-(α + 1 : ℂ))‖ = t ^ (-(α + 1)) := by
        rw [show -(α + 1 : ℂ) = ((-(α + 1) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow ht0.le, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
      rw [hre, hcpow]
    have hnn : 0 ≤ Real.exp (-1) * t⁻¹ := mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr ht0.le)
    rw [hnorm, Real.norm_eq_abs, abs_of_nonneg hnn]
    have hexp : Real.exp (-1) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
    have hrpow : t⁻¹ ≤ t ^ (-(α + 1)) := by
      rw [← Real.rpow_neg_one t]
      exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
    exact mul_le_mul hexp hrpow (inv_nonneg.mpr ht0.le) (Real.exp_pos (-t)).le
  have hinv' : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc 0 1) := by
    refine (hinv.const_mul (Real.exp 1)).congr (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hIntv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hinv'
  rw [intervalIntegrable_inv_iff] at hIntv
  rcases hIntv with h0 | h1
  · exact absurd h0 zero_ne_one
  · exact h1 Set.left_mem_uIcc

/-! ### Sharp Repair on `|arg(z)| < π / 4` via Analytic Continuation -/

private lemma bassetIntegrand_norm_of_pos (α : ℝ) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖bassetIntegrand α z t‖ = Real.exp (-t - (z ^ 2).re / (4 * t)) * t ^ (-(α + 1)) := by
  rw [bassetIntegrand_def, norm_mul, Complex.norm_exp]
  have hre : (-(t : ℂ) - z ^ 2 / (4 * (t : ℂ))).re = -t - (z ^ 2).re / (4 * t) := by
    rw [Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
      show (4 * (t : ℂ)) = ((4 * t : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
  have hcpow : ‖(t : ℂ) ^ (-(α + 1 : ℂ))‖ = t ^ (-(α + 1)) := by
    rw [show -(α + 1 : ℂ) = ((-(α + 1) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow ht.le, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  rw [hre, hcpow]

private lemma integrableOn_exp_neg_sub_div_mul_rpow (a : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t - c / (4 * t)) * t ^ (-(a + 1))) (Ioi 0) := by
  set k : ℝ := Real.sqrt c / 2
  have hk : 0 < k := by positivity
  have himg : (fun u : ℝ ↦ k * u) '' Ioi 0 = Ioi 0 := by
    ext t; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hu, hut⟩ ↦ hut ▸ mul_pos hk hu,
      fun ht ↦ ⟨t / k, div_pos ht hk, mul_div_cancel₀ t hk.ne'⟩⟩
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ ((hasDerivAt_id' u).const_mul k).hasDerivWithinAt)
    ((mul_right_injective₀ hk.ne').injOn)]
  refine ((Real.integrableOn_bassetMacdonald (-a) (Real.sqrt_pos.mpr hc)).const_mul
    (k * k ^ (-(a + 1)))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [smul_eq_mul, mul_one, abs_of_pos hk, Real.mul_rpow hk.le hu.le]
  have hkc : c / (4 * (k * u)) = k * u⁻¹ := by
    dsimp only [k]
    field_simp [hu.ne', (Real.sqrt_pos.mpr hc).ne']
    rw [Real.sq_sqrt hc.le]
    ring
  have hexp : -(k * u) - c / (4 * (k * u)) = -(Real.sqrt c / 2) * (u + u⁻¹) := by
    rw [hkc]; dsimp only [k]; ring
  rw [hexp, show -a - 1 = -(a + 1) by ring]
  ring

private lemma bassetIntegrand_aestronglyMeasurable (α : ℝ) (z : ℂ) :
    AEStronglyMeasurable (bassetIntegrand α z) (volume.restrict (Ioi 0)) := by
  have hcont : ContinuousOn (bassetIntegrand α z) (Ioi (0 : ℝ)) := by
    intro t (ht : 0 < t)
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun s : ℝ ↦ Complex.exp (-(s : ℂ) - z ^ 2 / (4 * (s : ℂ)))) t :=
      ContinuousAt.cexp (Continuous.continuousAt (by fun_prop) |>.sub
        (continuousAt_const.div (Continuous.continuousAt (by fun_prop)) (by simp [ht.ne'])))
    have h2 : ContinuousAt (fun s : ℝ ↦ (s : ℂ) ^ (-(α + 1 : ℂ))) t :=
      (_root_.continuousAt_cpow_const (Or.inl (by simpa using ht))).comp
        Complex.continuous_ofReal.continuousAt
    exact h1.mul h2
  exact hcont.aestronglyMeasurable measurableSet_Ioi

/-- **Sharp integrability of `eq:l04`**: for `z ≠ 0` with `|z.arg| < π / 4` (indeed whenever
`0 < (z ^ 2).re`), the Basset integrand is integrable on `(0, ∞)` for every `α : ℝ`. -/
theorem basset_integrableOn_of_re_sq_pos {α : ℝ} {z : ℂ} (hre : 0 < (z ^ 2).re) :
    IntegrableOn (bassetIntegrand α z) (Ioi 0) := by
  refine (integrableOn_exp_neg_sub_div_mul_rpow α hre).mono'
    (bassetIntegrand_aestronglyMeasurable α z) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [bassetIntegrand_norm_of_pos α z ht]

/-- **Sharp integrability on `|arg z| < π / 4`**: for every `α : ℝ` and `z ≠ 0` with
`|z.arg| < π / 4`, `bassetIntegrand α z` is integrable on `(0, ∞)`. -/
theorem basset_integrableOn_of_abs_arg_lt {α : ℝ} {z : ℂ} (hz0 : z ≠ 0)
    (hz : |z.arg| < Real.pi / 4) :
    IntegrableOn (bassetIntegrand α z) (Ioi 0) :=
  basset_integrableOn_of_re_sq_pos (re_sq_pos_of_abs_arg_lt hz0 hz).1

private lemma differentiableOn_bassetRaw (α : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ t in Ioi (0 : ℝ), bassetIntegrand α z t) bassetSector := by
  intro z₀ hz₀
  have hre0 : 0 < (z₀ ^ 2).re := by
    have := hz₀.1; have := hz₀.2
    rw [sq, Complex.mul_re]
    nlinarith [abs_lt.mp this]
  set c : ℝ := (z₀ ^ 2).re / 2
  have hc : 0 < c := half_pos hre0
  have hop : IsOpen ({w : ℂ | c < (w ^ 2).re} ∩ bassetSector) :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_pow 2))).inter
      isOpen_bassetSector
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hop z₀ ⟨half_lt_self hre0, hz₀⟩
  let F : ℂ → ℝ → ℂ := fun w t ↦ bassetIntegrand α w t
  let F' : ℂ → ℝ → ℂ := fun w t ↦ -(w / (2 * (t : ℂ))) * bassetIntegrand α w t
  let bound : ℝ → ℝ := fun t ↦
    ((‖z₀‖ + r) / 2) * (Real.exp (-t - c / (4 * t)) * t ^ (-((α + 1) + 1)))
  have hmeas_w : ∀ w ∈ Metric.ball z₀ r,
      AEStronglyMeasurable (F w) (volume.restrict (Ioi 0)) := fun w _ ↦
    bassetIntegrand_aestronglyMeasurable α w
  have hint_z₀ : Integrable (F z₀) (volume.restrict (Ioi 0)) :=
    basset_integrableOn_of_re_sq_pos hre0
  have hmeas_F' : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioi 0)) := by
    have hcont : ContinuousOn (F' z₀) (Ioi (0 : ℝ)) := by
      intro t (ht : 0 < t)
      refine ContinuousAt.continuousWithinAt ?_
      have hpre : ContinuousAt (fun s : ℝ ↦ -(z₀ / (2 * (s : ℂ)))) t :=
        (continuousAt_const.div (Continuous.continuousAt (by fun_prop))
          (by simp [ht.ne'])).neg
      have h1 : ContinuousAt (fun s : ℝ ↦ Complex.exp (-(s : ℂ) - z₀ ^ 2 / (4 * (s : ℂ)))) t :=
        ContinuousAt.cexp (Continuous.continuousAt (by fun_prop) |>.sub
          (continuousAt_const.div (Continuous.continuousAt (by fun_prop)) (by simp [ht.ne'])))
      have h2 : ContinuousAt (fun s : ℝ ↦ (s : ℂ) ^ (-(α + 1 : ℂ))) t :=
        (_root_.continuousAt_cpow_const (Or.inl (by simpa using ht))).comp
          Complex.continuous_ofReal.continuousAt
      exact hpre.mul (h1.mul h2)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ w ∈ Metric.ball z₀ r,
      ‖F' w t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w hw
    have hw_c : c < (w ^ 2).re := (hball hw).1.out
    have hw_norm : ‖w‖ ≤ ‖z₀‖ + r := by
      have h1 : ‖w - z₀‖ < r := mem_ball_iff_norm.mp hw
      linarith [norm_le_norm_add_norm_sub' w z₀]
    have hF'_norm : ‖F' w t‖ = (‖w‖ / (2 * t)) * ‖bassetIntegrand α w t‖ := by
      dsimp only [F']
      rw [norm_mul, norm_neg, norm_div, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg ht.le]
    rw [hF'_norm, bassetIntegrand_norm_of_pos α w ht]
    have hexp : Real.exp (-t - (w ^ 2).re / (4 * t)) ≤ Real.exp (-t - c / (4 * t)) := by
      apply Real.exp_le_exp.mpr
      have hdiv : c / (4 * t) ≤ (w ^ 2).re / (4 * t) :=
        div_le_div_of_nonneg_right hw_c.le (by positivity)
      linarith
    have hrpow : t⁻¹ * t ^ (-(α + 1)) = t ^ (-((α + 1) + 1)) := by
      rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]; congr 1; ring
    have hmul : (‖w‖ / (2 * t)) * (Real.exp (-t - (w ^ 2).re / (4 * t)) * t ^ (-(α + 1))) =
        (‖w‖ / 2) * (Real.exp (-t - (w ^ 2).re / (4 * t)) * (t⁻¹ * t ^ (-(α + 1)))) := by
      ring
    rw [hmul, hrpow]
    exact mul_le_mul (div_le_div_of_nonneg_right hw_norm zero_le_two)
      (mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg ht.le _)) (by positivity) (by positivity)
  have hint_bound : Integrable bound (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_neg_sub_div_mul_rpow (α + 1) hc).const_mul ((‖z₀‖ + r) / 2)
  have hderiv : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ w ∈ Metric.ball z₀ r,
      HasDerivAt (fun u ↦ F u t) (F' w t) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w _
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hsq : HasDerivAt (fun u : ℂ ↦ -(t : ℂ) - u ^ 2 / (4 * (t : ℂ)))
        (-(w / (2 * (t : ℂ)))) w := by
      have h1 := ((hasDerivAt_pow 2 w).div_const (4 * (t : ℂ))).const_sub (-(t : ℂ))
      refine h1.congr_deriv ?_
      simp only [Nat.cast_ofNat]
      field_simp [htC]; ring
    exact (hsq.cexp.mul_const _).congr_deriv (by
      dsimp only [F']; rw [bassetIntegrand_def]; field_simp [htC])
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr)
    (eventually_of_mem (Metric.ball_mem_nhds z₀ hr) hmeas_w) hint_z₀ hmeas_F'
    hbound hint_bound hderiv).2
  exact hd.differentiableAt.differentiableWithinAt

/-- `bassetIntegral α` is complex-analytic on `bassetSector`. -/
@[fun_prop]
theorem analyticOnNhd_bassetIntegral (α : ℝ) : AnalyticOnNhd ℂ (bassetIntegral α) bassetSector := by
  have hdiff : DifferentiableOn ℂ (bassetIntegral α) bassetSector := by
    intro z hz
    have hpre : DifferentiableAt ℂ (fun w : ℂ ↦ (1 / 2 : ℂ) * (w / 2) ^ (α : ℂ)) z := by
      have hslit : z / 2 ∈ Complex.slitPlane := Or.inl (by simp [hz.1])
      exact (((differentiableAt_id.div_const 2).cpow_const hslit)).const_mul (1 / 2 : ℂ)
    exact (hpre.differentiableWithinAt).mul (differentiableOn_bassetRaw α z hz)
  exact hdiff.analyticOnNhd isOpen_bassetSector

private lemma bassetIntegral_ofReal (α : ℝ) {x : ℝ} (hx : 0 < x) :
    bassetIntegral α (x : ℂ) = Complex.besselK α (x : ℂ) := by
  have hx2 : 0 < x / 2 := half_pos hx
  have hsub := integral_comp_mul_left_Ioi'
    (fun t : ℝ ↦ Real.exp (-t - x ^ 2 / (4 * t)) * t ^ (-(α + 1))) 0 hx2
  rw [mul_zero, smul_eq_mul] at hsub
  have hreal : Real.besselK α x =
      (1 / 2) * (x / 2) ^ α * ∫ t in Ioi (0 : ℝ),
        Real.exp (-t - x ^ 2 / (4 * t)) * t ^ (-(α + 1)) := by
    rw [← Real.besselK_neg_left α x, Real.besselK_eq_basset_integral (-α) hx]
    have hcongr : ∫ u in Ioi (0 : ℝ), u ^ (-α - 1) * Real.exp (-(x / 2) * (u + u⁻¹)) =
        (x / 2) ^ α * ∫ t in Ioi (0 : ℝ),
          Real.exp (-t - x ^ 2 / (4 * t)) * t ^ (-(α + 1)) := by
      rw [← hsub, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      have hexp : -(x / 2 * u) - x ^ 2 / (4 * (x / 2 * u)) = -(x / 2) * (u + u⁻¹) := by
        field_simp [hx.ne', hu.ne']; ring
      have hpow : (x / 2 * u) ^ (-(α + 1)) = (x / 2) ^ (-(α + 1)) * u ^ (-α - 1) := by
        rw [Real.mul_rpow hx2.le hu.le, show -(α + 1) = -α - 1 by ring]
      have hpow2 : (x / 2) ^ α * ((x / 2) * (x / 2) ^ (-(α + 1))) = 1 := by
        nth_rw 2 [← Real.rpow_one (x / 2)]
        rw [← Real.rpow_add hx2, ← Real.rpow_add hx2, show α + (1 + -(α + 1)) = 0 by ring,
          Real.rpow_zero]
      rw [hexp, hpow]
      linear_combination (u ^ (-α - 1) * Real.exp (-(x / 2) * (u + u⁻¹))) * hpow2.symm
    rw [hcongr]; ring
  rw [Complex.besselK_ofReal, hreal, bassetIntegral_def]
  have hint_eq : ∫ t in Ioi (0 : ℝ), bassetIntegrand α (x : ℂ) t =
      ((∫ t in Ioi (0 : ℝ), Real.exp (-t - x ^ 2 / (4 * t)) * t ^ (-(α + 1)) : ℝ) : ℂ) := by
    calc ∫ t in Ioi (0 : ℝ), bassetIntegrand α (x : ℂ) t
        = ∫ t in Ioi (0 : ℝ),
            ((Real.exp (-t - x ^ 2 / (4 * t)) * t ^ (-(α + 1)) : ℝ) : ℂ) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
          rw [bassetIntegrand_def, Complex.ofReal_mul, Complex.ofReal_exp,
            show -(α + 1 : ℂ) = ((-(α + 1) : ℝ) : ℂ) by push_cast; ring,
            ← Complex.ofReal_cpow ht.le]
          congr 2; push_cast; ring
      _ = _ := integral_ofReal
  rw [hint_eq, show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hx2.le]
  push_cast; ring

/-- **Sharp repair of `eq:l04`**: for `α : ℝ`, `z ≠ 0`, and `|z.arg| < π / 4`,
`(1 / 2) * (z / 2)^α * ∫ t in Ioi 0, bassetIntegrand α z t = Complex.besselK α z`. -/
theorem complex_besselK_eq_basset_integral_of_abs_arg_lt {α : ℝ} {z : ℂ} (hz0 : z ≠ 0)
    (hz : |z.arg| < Real.pi / 4) :
    (1 / 2 : ℂ) * (z / 2) ^ (α : ℂ) * ∫ t in Set.Ioi (0 : ℝ), bassetIntegrand α z t =
      Complex.besselK α z := by
  have hz_mem : z ∈ bassetSector := (abs_arg_lt_pi_div_four_iff hz0).mp hz
  have h1_mem : (1 : ℂ) ∈ bassetSector := by simp [bassetSector]
  have hanK : AnalyticOnNhd ℂ (Complex.besselK α) bassetSector :=
    (Complex.analyticOnNhd_besselK α).mono fun _ hw ↦ hw.1
  have hre : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have htend : Tendsto (fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto 1).comp hre) (Eventually.of_forall fun n heq ↦ by
        have hre := congrArg Complex.re heq; simp only [Complex.ofReal_re, Complex.one_re] at hre
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  exact (analyticOnNhd_bassetIntegral α).eqOn_of_preconnected_of_frequently_eq hanK
    convex_bassetSector.isPreconnected h1_mem
    (htend.frequently (Frequently.of_forall fun n ↦ bassetIntegral_ofReal α (by positivity))) hz_mem

/-! ### Modified Bessel Differential Equation (`eq:l04a`, L569) -/

/-- **Modified Bessel ODE `eq:l04a` for `Complex.besselK`** on `{z : ℂ | 0 < z.re}`. -/
theorem eq_l04a_bessel_ode (α : ℝ) {z : ℂ} (hz : 0 < z.re) :
    z ^ 2 * deriv (deriv (Complex.besselK α)) z + z * deriv (Complex.besselK α) z -
      (z ^ 2 + (α : ℂ) ^ 2) * Complex.besselK α z = 0 :=
  Complex.sq_mul_deriv_deriv_besselK_sub α hz

/-- **Modified Bessel ODE `eq:l04a` for the Basset integral** on `z ≠ 0`, `|z.arg| < π / 4`. -/
theorem eq_l04a_basset_ode (α : ℝ) {z : ℂ} (hz0 : z ≠ 0) (hz : |z.arg| < Real.pi / 4) :
    z ^ 2 * deriv (deriv (bassetIntegral α)) z + z * deriv (bassetIntegral α) z -
      (z ^ 2 + (α : ℂ) ^ 2) * bassetIntegral α z = 0 := by
  have hz_mem : z ∈ bassetSector := (abs_arg_lt_pi_div_four_iff hz0).mp hz
  have heq : bassetIntegral α =ᶠ[𝓝 z] Complex.besselK α := by
    filter_upwards [isOpen_bassetSector.mem_nhds hz_mem] with w hw
    have hw0 : w ≠ 0 := fun h ↦ by simp [h, bassetSector] at hw
    exact complex_besselK_eq_basset_integral_of_abs_arg_lt hw0
      ((abs_arg_lt_pi_div_four_iff hw0).mpr hw)
  have hd1 : deriv (bassetIntegral α) z = deriv (Complex.besselK α) z := heq.deriv_eq
  have heq1 : deriv (bassetIntegral α) =ᶠ[𝓝 z] deriv (Complex.besselK α) := by
    filter_upwards [isOpen_bassetSector.mem_nhds hz_mem] with w hw
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_bassetSector.mem_nhds hw] with u hu
    have hu0 : u ≠ 0 := fun h ↦ by simp [h, bassetSector] at hu
    exact complex_besselK_eq_basset_integral_of_abs_arg_lt hu0
      ((abs_arg_lt_pi_div_four_iff hu0).mpr hu)
  have hd2 : deriv (deriv (bassetIntegral α)) z = deriv (deriv (Complex.besselK α)) z :=
    heq1.deriv_eq
  rw [bassetIntegral_def, hd1, hd2, complex_besselK_eq_basset_integral_of_abs_arg_lt hz0 hz]
  exact eq_l04a_bessel_ode α hz_mem.1

end Papers.arxiv_2311_16379
