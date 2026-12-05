module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kuznetsov, "Series expansions for
   the Riemann zeta function", arXiv:2312.03261v1, https://arxiv.org/abs/2312.03261. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.HardyZ
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2312_03261.IncompleteGamma.Basic
public import Papers.arxiv_2312_03261.Kernel
public import Papers.arxiv_2312_03261.Proposition1

import PaperLib.Analysis.MellinTransform.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Papers.arxiv_2312_03261.ContourAndGamma
import Papers.arxiv_2312_03261.IncompleteGamma.BoundsAndMellin

/-!
# Example 1, Paris--Cang Formula, and Example 2

Formalizes Example 1 (`g(z) = 1 / z`) and its imaginary-axis limit giving the Paris--Cang formula
for Hardy's `Z`-function, together with Example 2 (`g(z) = exp(α z^2) / z`) and its Gaussian
expectation representation, using standard Lean axioms.

## Main declarations

* **Example 1 & Paris--Cang**: `invKernel`, `isKuznetsovKernel_inv`, `mellinKernelLog_inv`,
  `mellinKernel_inv`, `example_1_expansion`, `example_1_expansion_zeta`,
  `example_1_expansion_one`, `riemannSiegelPhase`, `norm_riemannSiegelPhase`,
  `ofReal_hardyZ_eq_riemannSiegelPhase_mul_zeta`, `paris_cang_formula`.
* **Example 2**: `gaussKernel`, `isKuznetsovKernel_gauss`, `gaussProp1Density`,
  `prop1KernelLog_gauss`, `prop1Kernel_gauss`, `example_2_lognormal_density_integral`,
  `example_2_mellinKernelLog_eq_gaussianReal`, `example_2_mellinKernel_eq_expectation`,
  `example_2_expansion_log`, `example_2_expansion_expectation`.

## Source correspondence

* `arXiv:2312.03261v1`, Section 1 (eq. (3), Paris--Cang formula) and Section 2
  (Example 1 and Example 2).
-/

public section

noncomputable section

open Complex Real Filter Set MeasureTheory Topology ProbabilityTheory

namespace Papers.arxiv_2312_03261

/-! ### Elementary Helpers -/

private lemma ofReal_mul_cpow {r : ℝ} (hr : 0 < r) {x : ℂ} (hx : x ≠ 0) (w : ℂ) :
    ((r : ℂ) * x) ^ w = (r : ℂ) ^ w * x ^ w := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hx), Complex.cpow_def_of_ne_zero hr0,
    Complex.cpow_def_of_ne_zero hx, log_ofReal_mul hr hx, ← Complex.ofReal_log hr.le,
    add_mul, Complex.exp_add]

private lemma abs_arg_le_pi_div_two_of_re_nonneg {x : ℂ} (hx0 : x ≠ 0) (hre : 0 ≤ x.re) :
    |Complex.arg x| ≤ Real.pi / 2 := by
  have hcos : 0 ≤ Real.cos (Complex.arg x) := by
    rw [Complex.cos_arg hx0]; exact div_nonneg hre (norm_nonneg x)
  by_contra hgt; push Not at hgt
  have hneg : Real.cos (Complex.arg x) < 0 := by
    rw [← Real.cos_abs]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt hgt
      (lt_of_le_of_lt (Complex.abs_arg_le_pi x) (by linarith [Real.pi_pos]))
  linarith

private lemma slitPlane_of_re_nonneg_ne_zero {x : ℂ} (hx0 : x ≠ 0) (hre : 0 ≤ x.re) :
    x ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases hre.eq_or_lt with h0 | hpos
  · exact Or.inr fun him ↦ hx0 (Complex.ext (by simpa using h0.symm) (by simpa using him))
  · exact Or.inl hpos

/-! ### Section 1: Example 1 and the Paris--Cang Formula (3) -/

/-- The Example 1 kernel `g(z) = 1 / z`. -/
def invKernel (z : ℂ) : ℂ := z⁻¹

/-- Unfolding lemma for `invKernel`. -/
theorem invKernel_def (z : ℂ) : invKernel z = z⁻¹ := by rfl

/-- `invKernel` satisfies `IsKuznetsovKernel a 0` for every `a > 1 / 2`. -/
theorem isKuznetsovKernel_inv {a : ℝ} (ha : 1 / 2 < a) : IsKuznetsovKernel a 0 invKernel := by
  refine IsKuznetsovKernel.of_le_growth ha (by positivity)
    (fun _ _ ↦ inv_neg) (differentiableOn_inv.mono fun _ hz ↦ hz.2)
    (tendsto_const_nhds.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun _ hz ↦
      (mul_inv_cancel₀ hz).symm))
    ⟨1, zero_lt_one, fun z _ him ↦ by
      rw [invKernel_def, norm_inv, zero_mul, zero_div, Real.exp_zero, mul_one]
      exact inv_le_one_of_one_le₀ (lt_of_lt_of_le him (Complex.abs_im_le_norm z)).le⟩

/-- Identification of the logarithmic-covering Mellin kernel for Example 1 (`g(z) = 1 / z`):
`h(s, e^u) = (1 / 2) e^{-s u / 2} Γ(s / 2, e^u)`. -/
theorem mellinKernelLog_inv {a : ℝ} (ha : 1 / 2 < a) {s u : ℂ} (hs : -a < s.re)
    (hu : |u.im| < Real.pi / 2) :
    mellinKernelLog a invKernel s u =
      (1 / 2 : ℂ) * Complex.exp (-s * u / 2) * upperIncompleteGammaLog (s / 2) u := by
  let F : ℂ → ℂ := fun z ↦
    (1 / 2 : ℂ) * Complex.exp (-s * z / 2) * upperIncompleteGammaLog (s / 2) z
  have hF_an : AnalyticOnNhd ℂ F {z : ℂ | |z.im| < Real.pi / 2 - 0} := fun z _ ↦
    (analyticAt_const.mul
      ((Complex.differentiable_exp.comp
        ((differentiable_id.const_mul (-s)).div_const 2)).differentiableOn.analyticOnNhd
        isOpen_univ z trivial)).mul
      ((analyticOnNhd_upperIncompleteGammaLog (s / 2, z) trivial).comp
        (analyticAt_const.prod analyticAt_id))
  let γ : ℝ := canonicalContour a s
  have hγ := canonicalContour_mem_Ioo (by linarith) hs
  have hF_mel : ∀ y : ℝ, HasMellin (fun x : ℝ ↦ F (Real.log x)) ((γ : ℂ) + (y : ℂ) * Complex.I)
      (Complex.Gamma ((γ : ℂ) + (y : ℂ) * Complex.I) *
        invKernel (2 * ((γ : ℂ) + (y : ℂ) * Complex.I) - s)) := fun y ↦ by
    set w : ℂ := (γ : ℂ) + (y : ℂ) * Complex.I
    have hw_re : w.re = γ := by simp [w]
    have hw_pos : 0 < w.re := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ max 0 s.re / 2)
      (hw_re ▸ hγ.1)
    have hws_pos : 0 < (w - s / 2).re := by
      rw [Complex.sub_re, Complex.div_ofNat_re, hw_re]
      have : s.re / 2 ≤ max 0 s.re / 2 :=
        div_le_div_of_nonneg_right (le_max_right _ _) zero_le_two
      linarith [hγ.1]
    have hm_base := hasMellin_cpow_neg_mul_upperIncompleteGamma hw_pos hws_pos
    have hm_smul := hasMellin_const_smul hm_base.1 (1 / 2 : ℂ)
    rw [hm_base.2, smul_eq_mul, show (1 / 2 : ℂ) * (Complex.Gamma w / (w - s / 2)) =
      Complex.Gamma w * invKernel (2 * w - s) by
      rw [invKernel_def, div_eq_mul_inv, show 2 * w - s = 2 * (w - s / 2) by ring, mul_inv]; ring]
      at hm_smul
    exact hasMellin_congr_Ioi hm_smul fun x hx ↦ by
      dsimp only [F]; have hx' : 0 < x := hx
      rw [smul_eq_mul, upperIncompleteGamma_of_ne_zero _ (Complex.ofReal_ne_zero.mpr hx'.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx'.ne'),
        ← Complex.ofReal_log hx'.le,
        show (Real.log x : ℂ) * -(s / 2) = -s * (Real.log x : ℂ) / 2 by ring, mul_assoc]
  exact (eqOn_mellinKernelLog_of_hasMellin (isKuznetsovKernel_inv ha) hs hγ hF_an hF_mel u
    (by simpa using hu)).symm

/-- Principal-branch identification of `mellinKernel` for Example 1 (`g(z) = 1 / z`). -/
theorem mellinKernel_inv {a : ℝ} (ha : 1 / 2 < a) {s x : ℂ} (hs : -a < s.re)
    (hx0 : x ≠ 0) (hx_arg : |Complex.arg x| < Real.pi / 2) :
    mellinKernel a invKernel s x =
      (1 / 2 : ℂ) * x ^ (-s / 2) * upperIncompleteGamma (s / 2) x := by
  rw [mellinKernel_def, mellinKernelLog_inv ha hs (by simpa [Complex.log_im] using hx_arg),
    upperIncompleteGamma_of_ne_zero _ hx0, Complex.cpow_def_of_ne_zero hx0,
    show Complex.log x * (-s / 2) = -s * Complex.log x / 2 by ring]

private lemma completedRiemannZeta_eq_pi_mul_Gamma_mul_zeta {s : ℂ} (hs0 : s ≠ 0)
    (hs_even : ∀ k : ℕ, s ≠ -2 * (k : ℂ)) :
    (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * riemannZeta s =
      completedRiemannZeta s := by
  rw [riemannZeta_def_of_ne_zero hs0, Complex.Gammaℝ_def]
  have hpi : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    exact Complex.exp_ne_zero _
  exact mul_div_cancel₀ _ (mul_ne_zero hpi
    (Complex.Gamma_ne_zero fun k hk ↦ hs_even k (by linear_combination 2 * hk)))

private lemma cpow_pi_mul_tau_mul_sq {τ : ℂ} (hτ0 : τ ≠ 0) (n : ℕ) (w : ℂ) :
    ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2) ^ w =
      (Real.pi : ℂ) ^ w * ((n + 1 : ℕ) : ℂ) ^ (2 * w) * τ ^ w := by
  have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hpm : 0 < Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
  rw [show (Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2 =
      ((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * τ by push_cast; ring,
    ofReal_mul_cpow hpm hτ0 w]
  congr 1
  rw [show ((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) =
      (Real.pi : ℂ) * ((((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ofReal_mul_cpow Real.pi_pos (Complex.ofReal_ne_zero.mpr (pow_pos hm 2).ne') w]
  congr 1
  have hm_cast : (((n + 1 : ℕ) : ℂ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hm_cast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (pow_pos hm 2).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne'),
    ← Complex.ofReal_log (pow_pos hm 2).le, ← Complex.ofReal_log hm.le,
    Real.log_pow, Nat.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1; ring

private lemma tsum_mellinKernel_inv_eq {a : ℝ} (ha : 1 / 2 < a) {w τ : ℂ} (hw : -a < w.re)
    (hτ0 : τ ≠ 0) (hτ_arg : |Complex.arg τ| < Real.pi / 2) :
    τ ^ (w / 2) * (2 * ∑' n : ℕ,
        mellinKernel a invKernel w ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2)) =
      (Real.pi : ℂ) ^ (-w / 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-w) *
        upperIncompleteGamma (w / 2) ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2) := by
  rw [← mul_assoc, ← tsum_mul_left, ← tsum_mul_left]; congr 1; ext n
  have hpm : 0 < Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have harg_n : |Complex.arg ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2)| < Real.pi / 2 := by
    rw [show (Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2 =
      ((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * τ by push_cast; ring,
      Complex.arg_real_mul τ hpm]
    exact hτ_arg
  have hne_n : (Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hτ0)
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
  have hcancel : τ ^ (w / 2) * τ ^ (-w / 2) = 1 := by
    rw [← Complex.cpow_add _ _ hτ0, show w / 2 + -w / 2 = 0 by ring, Complex.cpow_zero]
  rw [mellinKernel_inv ha hw hne_n harg_n, cpow_pi_mul_tau_mul_sq hτ0 n (-w / 2),
    show 2 * (-w / 2) = -w by ring]
  calc τ ^ (w / 2) * 2 * ((1 / 2 : ℂ) *
        ((Real.pi : ℂ) ^ (-w / 2) * ((n + 1 : ℕ) : ℂ) ^ (-w) * τ ^ (-w / 2)) *
        upperIncompleteGamma (w / 2) ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2))
      = (τ ^ (w / 2) * τ ^ (-w / 2)) * ((Real.pi : ℂ) ^ (-w / 2) *
          (((n + 1 : ℕ) : ℂ) ^ (-w) *
            upperIncompleteGamma (w / 2) ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2))) := by ring
    _ = _ := by rw [hcancel, one_mul]

/-- **Example 1** (`arXiv:2312.03261v1`, Section 2): incomplete-Gamma series expansion of
`completedRiemannZeta s` valid for all `s ≠ 0, 1` and `τ ≠ 0` with `|arg τ| < π / 2`. -/
theorem example_1_expansion {s τ : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hτ0 : τ ≠ 0)
    (hτ_arg : |Complex.arg τ| < Real.pi / 2) :
    completedRiemannZeta s =
      -(τ ^ (s / 2) / s) +
        (Real.pi : ℂ) ^ (-s / 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s) *
          upperIncompleteGamma (s / 2) ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2) +
      τ ^ ((s - 1) / 2) / (s - 1) +
        (Real.pi : ℂ) ^ ((s - 1) / 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (s - 1) *
          upperIncompleteGamma ((1 - s) / 2) ((Real.pi : ℂ) * τ⁻¹ * ((n + 1 : ℕ) : ℂ) ^ 2) := by
  let a : ℝ := |s.re| + 2
  have ha : (1 / 2 : ℝ) < a := by dsimp only [a]; linarith [abs_nonneg s.re]
  have hs_lo : 1 - a < s.re := by have := neg_abs_le s.re; dsimp only [a]; linarith
  have hs_hi : s.re < a := by have := le_abs_self s.re; dsimp only [a]; linarith
  have hmain := theorem_1_part_ii_of_neg_pi_div_two_le (isKuznetsovKernel_inv ha)
    (by linarith [Real.pi_pos]) hτ0 (by simpa using hτ_arg) hs_lo hs_hi hs0 hs1
  have hτ_slit : τ ∈ Complex.slitPlane :=
    slitPlane_of_abs_arg_lt_pi hτ0 (lt_trans hτ_arg (by linarith [Real.pi_pos]))
  have hτinv_arg : |Complex.arg τ⁻¹| < Real.pi / 2 := by
    have him : Complex.arg τ⁻¹ = -Complex.arg τ := by
      simpa [Complex.log_im] using congrArg Complex.im (log_inv_of_slitPlane hτ_slit)
    simpa [him] using hτ_arg
  have hpow_inv : τ ^ ((s - 1) / 2) = (τ⁻¹) ^ ((1 - s) / 2) := by
    rw [Complex.cpow_def_of_ne_zero hτ0, Complex.cpow_def_of_ne_zero (inv_ne_zero hτ0),
      log_inv_of_slitPlane hτ_slit]; congr 1; ring
  have h1 := tsum_mellinKernel_inv_eq ha (by linarith) hτ0 hτ_arg
  have h2 := tsum_mellinKernel_inv_eq ha (w := 1 - s) (by simp [Complex.sub_re]; linarith)
    (inv_ne_zero hτ0) hτinv_arg
  rw [← hpow_inv, show -(1 - s) / 2 = (s - 1) / 2 by ring,
    show -(1 - s) = s - 1 by ring] at h2
  rw [hmain, mul_add, mul_add, h1, h2, invKernel_def, invKernel_def]
  have hp1 : τ ^ (s / 2) * -s⁻¹ = -(τ ^ (s / 2) / s) := by rw [div_eq_mul_inv]; ring
  have hp2 : τ ^ ((s - 1) / 2) * -(1 - s)⁻¹ = τ ^ ((s - 1) / 2) / (s - 1) := by
    rw [show (1 - s : ℂ) = -(s - 1) by ring, inv_neg, neg_neg, ← div_eq_mul_inv]
  rw [hp1, hp2]; ring

/-- **Example 1** written explicitly for `π^{-s/2} Γ(s/2) ζ(s)`. -/
theorem example_1_expansion_zeta {s τ : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hs_even : ∀ k : ℕ, s ≠ -2 * (k : ℂ)) (hτ0 : τ ≠ 0)
    (hτ_arg : |Complex.arg τ| < Real.pi / 2) :
    (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * riemannZeta s =
      -(τ ^ (s / 2) / s) +
        (Real.pi : ℂ) ^ (-s / 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s) *
          upperIncompleteGamma (s / 2) ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2) +
      τ ^ ((s - 1) / 2) / (s - 1) +
        (Real.pi : ℂ) ^ ((s - 1) / 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (s - 1) *
          upperIncompleteGamma ((1 - s) / 2) ((Real.pi : ℂ) * τ⁻¹ * ((n + 1 : ℕ) : ℂ) ^ 2) := by
  rw [completedRiemannZeta_eq_pi_mul_Gamma_mul_zeta hs0 hs_even]
  exact example_1_expansion hs0 hs1 hτ0 hτ_arg

/-- Riemann's classical `τ = 1` specialization of Example 1. -/
theorem example_1_expansion_one {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    completedRiemannZeta s =
      -(1 / s) +
        (Real.pi : ℂ) ^ (-s / 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s) *
          upperIncompleteGamma (s / 2) ((Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ) ^ 2) +
      1 / (s - 1) +
        (Real.pi : ℂ) ^ ((s - 1) / 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (s - 1) *
          upperIncompleteGamma ((1 - s) / 2) ((Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ) ^ 2) := by
  simpa using example_1_expansion (τ := 1) hs0 hs1 one_ne_zero
    (by rw [Complex.arg_one, abs_zero]; positivity)

/-- The Riemann--Siegel phase factor `e^{i θ(t)} = Gammaℝ (1/2 + i t) / ‖Gammaℝ (1/2 + i t)‖`
appearing in eqs. (1)--(3) of `arXiv:2312.03261v1`. -/
def riemannSiegelPhase (t : ℝ) : ℂ :=
  Complex.Gammaℝ (1 / 2 + (t : ℂ) * Complex.I) /
    (‖Complex.Gammaℝ (1 / 2 + (t : ℂ) * Complex.I)‖ : ℂ)

/-- Unfolding lemma for `riemannSiegelPhase`. -/
theorem riemannSiegelPhase_def (t : ℝ) :
    riemannSiegelPhase t =
      Complex.Gammaℝ (1 / 2 + (t : ℂ) * Complex.I) /
        (‖Complex.Gammaℝ (1 / 2 + (t : ℂ) * Complex.I)‖ : ℂ) := by rfl

private lemma Gammaℝ_half_add_mul_I_ne_zero (t : ℝ) :
    Complex.Gammaℝ (1 / 2 + (t : ℂ) * Complex.I) ≠ 0 := by
  rw [Complex.Gammaℝ_def]
  refine mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos (by simp))
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
  exact Complex.exp_ne_zero _

/-- The Riemann--Siegel phase factor has unit modulus. -/
theorem norm_riemannSiegelPhase (t : ℝ) : ‖riemannSiegelPhase t‖ = 1 := by
  rw [riemannSiegelPhase_def, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr (Gammaℝ_half_add_mul_I_ne_zero t))]

/-- Relation `Z(t) = e^{i θ(t)} ζ(1/2 + i t)` between Hardy's `Z`-function,
`riemannSiegelPhase`, and `riemannZeta`. -/
theorem ofReal_hardyZ_eq_riemannSiegelPhase_mul_zeta (t : ℝ) :
    (hardyZ t : ℂ) = riemannSiegelPhase t * riemannZeta (1 / 2 + (t : ℂ) * Complex.I) := by
  set s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  have hs0 : s ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this
  rw [ofReal_hardyZ, riemannSiegelPhase_def, riemannZeta_def_of_ne_zero hs0, div_mul_div_comm,
    mul_comm (Complex.Gammaℝ s), mul_div_mul_right _ _ (Gammaℝ_half_add_mul_I_ne_zero t)]

private lemma upperIncompleteGammaLog_conj (w u : ℂ) :
    upperIncompleteGammaLog (starRingEnd ℂ w) (starRingEnd ℂ u) =
      starRingEnd ℂ (upperIncompleteGammaLog w u) := by
  rw [upperIncompleteGammaLog_def, upperIncompleteGammaLog_def, map_sub, map_mul,
    ← integral_conj, ← integral_conj]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [map_mul, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'),
      ← Complex.ofReal_log ht0.le, ← Complex.exp_conj, ← Complex.exp_conj]
    simp [map_sub, map_mul]
  · congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by
      rw [← Complex.exp_conj, map_sub, ← Complex.exp_conj]; simp [map_mul]

private lemma upperIncompleteGamma_conj (w : ℂ) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    upperIncompleteGamma (starRingEnd ℂ w) (starRingEnd ℂ x) =
      starRingEnd ℂ (upperIncompleteGamma w x) := by
  have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hx
  rw [upperIncompleteGamma_of_ne_zero _ (by simpa using hx0),
    upperIncompleteGamma_of_ne_zero _ hx0, ← upperIncompleteGammaLog_conj]
  congr 1
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im, Complex.arg_conj,
      ite_eq_right_iff.mpr fun h ↦ absurd h (arg_ne_pi_of_slitPlane hx)]

private lemma cpow_ofReal_pos_conj {r : ℝ} (hr : 0 < r) (w : ℂ) :
    (r : ℂ) ^ (starRingEnd ℂ w) = starRingEnd ℂ ((r : ℂ) ^ w) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    ← Complex.ofReal_log hr.le, ← Complex.exp_conj]; simp [map_mul]

/-- **Paris--Cang formula** (`arXiv:2312.03261v1`, eq. (3), derived as the `τ → i` limit of
Example 1). -/
theorem paris_cang_formula (t : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    hardyZ t = 2 * (riemannSiegelPhase t *
      ((∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s) *
          regularizedUpperGamma (s / 2) ((Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) ^ 2)) -
        (Real.pi : ℂ) ^ (s / 2) * Complex.exp ((Real.pi : ℂ) * Complex.I * s / 4) /
          (s * Complex.Gamma (s / 2)))).re := by
  dsimp only; set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hs0 : s ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this
  have hs1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this
  have h1s_conj : (1 - s : ℂ) = starRingEnd ℂ s := by
    apply Complex.ext <;> simp [s]; norm_num
  have hΓ_ne : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [s])
  have hpi_cancel : (Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (s / 2) = 1 := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
      show -s / 2 + s / 2 = 0 by ring, Complex.cpow_zero]
  have hθ_eq : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      hardyZ t = 2 * (riemannSiegelPhase t *
        ((∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s) *
            regularizedUpperGamma (s / 2)
              ((Real.pi : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * ((n + 1 : ℕ) : ℂ) ^ 2)) -
          (Real.pi : ℂ) ^ (s / 2) * Complex.exp (s * ((θ : ℂ) * Complex.I) / 2) /
            (s * Complex.Gamma (s / 2)))).re := fun θ hθ ↦ by
    let τ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hτ0 : τ ≠ 0 := Complex.exp_ne_zero _
    have hτ_arg : Complex.arg τ = θ := by
      rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    have hτ_abs_arg : |Complex.arg τ| < Real.pi / 2 := by
      rw [hτ_arg, abs_of_pos hθ.1]; exact hθ.2
    have hτ_log : Complex.log τ = (θ : ℂ) * Complex.I := by
      apply Complex.ext
      · rw [Complex.log_re, Complex.norm_exp_ofReal_mul_I, Real.log_one]; simp
      · rw [Complex.log_im, hτ_arg]; simp
    have hτ_cpow : τ ^ (s / 2) = Complex.exp (s * ((θ : ℂ) * Complex.I) / 2) := by
      rw [Complex.cpow_def_of_ne_zero hτ0, hτ_log]; congr 1; ring
    have hτ_inv_conj : τ⁻¹ = starRingEnd ℂ τ := by
      dsimp only [τ]; rw [← Complex.exp_neg, ← Complex.exp_conj]; simp
    let A : ℂ := -(τ ^ (s / 2) / s) +
      (Real.pi : ℂ) ^ (-s / 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s) *
        upperIncompleteGamma (s / 2) ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2)
    have hA_conj : starRingEnd ℂ A = τ ^ ((s - 1) / 2) / (s - 1) +
        (Real.pi : ℂ) ^ ((s - 1) / 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (s - 1) *
          upperIncompleteGamma ((1 - s) / 2) ((Real.pi : ℂ) * τ⁻¹ * ((n + 1 : ℕ) : ℂ) ^ 2) := by
      dsimp only [A]; rw [map_add, map_neg, map_div₀, map_mul, Complex.conj_tsum]; congr 1
      · have hnum : starRingEnd ℂ (τ ^ (s / 2)) = τ ^ ((s - 1) / 2) := by
          rw [hτ_cpow, ← Complex.exp_conj, Complex.cpow_def_of_ne_zero hτ0, hτ_log]
          congr 1; rw [map_div₀, map_mul, map_mul, ← h1s_conj, Complex.conj_ofReal,
            Complex.conj_I, map_ofNat]; ring
        rw [hnum, show starRingEnd ℂ s = 1 - s from h1s_conj.symm,
          show (1 - s : ℂ) = -(s - 1) by ring, div_neg, neg_neg]
      · have hpi_c :
            starRingEnd ℂ ((Real.pi : ℂ) ^ (-s / 2)) = (Real.pi : ℂ) ^ ((s - 1) / 2) := by
          rw [← cpow_ofReal_pos_conj Real.pi_pos, map_div₀, map_neg, ← h1s_conj, map_ofNat]
          congr 1; ring
        rw [hpi_c]; congr 1; congr 1; ext n
        have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hne_n : (Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hτ0)
            (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
        have hslit_n : (Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2 ∈ Complex.slitPlane :=
          slitPlane_of_abs_arg_lt_pi hne_n (lt_trans (by
            rw [show (Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2 =
              ((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * τ by push_cast; ring,
              Complex.arg_real_mul τ (by positivity)]
            exact hτ_abs_arg) (by linarith [Real.pi_pos]))
        rw [map_mul, ← upperIncompleteGamma_conj (s / 2) hslit_n]; congr 1
        · have h := cpow_ofReal_pos_conj hm (-s)
          rw [map_neg, ← h1s_conj] at h
          simpa [show -(1 - s) = s - 1 by ring] using h.symm
        · congr 1
          · rw [map_div₀, ← h1s_conj, map_ofNat]
          · rw [map_mul, map_mul, map_pow, Complex.conj_ofReal, map_natCast, hτ_inv_conj]
    have hcomp : completedRiemannZeta s = (2 * A.re : ℂ) := by
      have hsum : completedRiemannZeta s = A + starRingEnd ℂ A := by
        rw [example_1_expansion hs0 hs1 hτ0 hτ_abs_arg, hA_conj]; dsimp only [A]; ring
      rw [hsum, Complex.add_conj]; push_cast; ring
    have hhardy : hardyZ t = 2 * (A / (‖Complex.Gammaℝ s‖ : ℂ)).re := by
      have hz := ofReal_hardyZ t; rw [hcomp] at hz
      have hre := congrArg Complex.re hz
      rw [Complex.ofReal_re, show (2 * (A.re : ℂ)) / (‖Complex.Gammaℝ s‖ : ℂ) =
        ((2 * (A.re / ‖Complex.Gammaℝ s‖) : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re] at hre
      have hdiv : (A / (‖Complex.Gammaℝ s‖ : ℂ)).re = A.re / ‖Complex.Gammaℝ s‖ := by
        rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv, Complex.re_ofReal_mul, div_eq_inv_mul]
      rw [hre, hdiv]
    have hphase_inv : (‖Complex.Gammaℝ s‖ : ℂ)⁻¹ =
        riemannSiegelPhase t * (Real.pi : ℂ) ^ (s / 2) / Complex.Gamma (s / 2) := by
      rw [riemannSiegelPhase_def, Complex.Gammaℝ_def]
      calc (‖(Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)‖ : ℂ)⁻¹
          = ((Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (s / 2)) *
              (Complex.Gamma (s / 2) / Complex.Gamma (s / 2)) *
              (‖(Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)‖ : ℂ)⁻¹ := by
            rw [hpi_cancel, div_self hΓ_ne, one_mul, one_mul]
        _ = _ := by ring
    have htsum_Q : (Complex.Gamma (s / 2))⁻¹ * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s) *
          upperIncompleteGamma (s / 2) ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2) =
        ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s) *
          regularizedUpperGamma (s / 2) ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2) := by
      rw [← tsum_mul_left]; congr 1; ext n
      have hne_n : (Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hτ0)
          (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
      rw [regularizedUpperGamma_eq_div_gamma (s / 2) hne_n, div_eq_mul_inv]; ring
    rw [hhardy]; congr 1; congr 1
    rw [div_eq_mul_inv, hphase_inv, ← htsum_Q]; dsimp only [A]; rw [hτ_cpow]
    calc (-(Complex.exp (s * ((θ : ℂ) * Complex.I) / 2) / s) +
          (Real.pi : ℂ) ^ (-s / 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s) *
            upperIncompleteGamma (s / 2) ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2)) *
          (riemannSiegelPhase t * (Real.pi : ℂ) ^ (s / 2) / Complex.Gamma (s / 2))
        = riemannSiegelPhase t *
            (((Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (s / 2)) *
              ((Complex.Gamma (s / 2))⁻¹ * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s) *
                upperIncompleteGamma (s / 2) ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2)) -
              (Real.pi : ℂ) ^ (s / 2) * Complex.exp (s * ((θ : ℂ) * Complex.I) / 2) /
                (s * Complex.Gamma (s / 2))) := by
            rw [div_eq_mul_inv (_ * _) (s * Complex.Gamma (s / 2)), mul_inv,
              div_eq_mul_inv _ (Complex.Gamma (s / 2)), div_eq_mul_inv (Complex.exp _) s]
            ring
      _ = _ := by rw [hpi_cancel, one_mul]
  obtain ⟨C, hC, hbd⟩ := exists_norm_upperIncompleteGamma_rightHalfPlane_le (s / 2)
  let bound : ℕ → ℝ := fun n ↦
    (C * Real.pi ^ (-(3 / 4 : ℝ)) * ‖Complex.Gamma (s / 2)‖⁻¹) *
      (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹
  have hbound_sum : Summable bound := by
    simpa [bound] using ((Real.summable_nat_rpow_inv.mpr one_lt_two).comp_injective
      Nat.succ_injective).mul_left _
  have htsum_tend : Tendsto
      (fun θ : ℝ ↦ ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s) *
        regularizedUpperGamma (s / 2)
          ((Real.pi : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * ((n + 1 : ℕ) : ℂ) ^ 2))
      (𝓝[<] (Real.pi / 2))
      (𝓝 (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s) *
        regularizedUpperGamma (s / 2) ((Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) ^ 2))) := by
    refine tendsto_tsum_of_dominated_convergence hbound_sum (fun n ↦ ?_) ?_
    · have hexp_lim : Tendsto (fun θ : ℝ ↦
          (Real.pi : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * ((n + 1 : ℕ) : ℂ) ^ 2)
          (𝓝[<] (Real.pi / 2)) (𝓝 ((Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) ^ 2)) := by
        have hc : Continuous (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
        have h1 : Tendsto (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I))
            (𝓝[<] (Real.pi / 2)) (𝓝 Complex.I) := by
          simpa [Complex.exp_pi_div_two_mul_I] using
            (hc.continuousAt (x := Real.pi / 2)).tendsto.mono_left
              (nhdsWithin_le_nhds (s := Set.Iio (Real.pi / 2)))
        exact (h1.const_mul (Real.pi : ℂ)).mul_const _
      have hslit : (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) ^ 2 ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr <| Or.inr <| by
          have : ((Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) ^ 2).im =
              Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 := by simp [Complex.mul_im, sq]
          rw [this]; positivity
      exact (((analyticOnNhd_regularizedUpperGamma (s / 2, _) ⟨trivial, hslit⟩).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).tendsto.comp hexp_lim).const_mul _
    · filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < Real.pi / 2)] with θ hθ n
      set x : ℂ := (Real.pi : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * ((n + 1 : ℕ) : ℂ) ^ 2
      have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hx_re : 0 ≤ x.re := by
        have : x.re = Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.cos θ := by
          dsimp only [x]
          rw [show (Real.pi : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * ((n + 1 : ℕ) : ℂ) ^ 2 =
            ((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) by
              push_cast; ring, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
        rw [this]
        exact mul_nonneg (by positivity)
          (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩)
      have hx_norm : ‖x‖ = Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 := by
        dsimp only [x]; rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_pow, Complex.norm_natCast]
      have hx_ge1 : 1 ≤ ‖x‖ := by
        rw [hx_norm]
        have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        nlinarith [Real.two_le_pi]
      have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hΓu := hbd x (slitPlane_of_re_nonneg_ne_zero hx0 hx_re) hx_re hx_ge1
      rw [show (s / 2).re - 1 = -(3 / 4 : ℝ) by simp [s]; norm_num, hx_norm] at hΓu
      have hQ_bd : ‖regularizedUpperGamma (s / 2) x‖ ≤
          C * ‖Complex.Gamma (s / 2)‖⁻¹ * (Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) := by
        rw [regularizedUpperGamma_eq_div_gamma (s / 2) hx0, norm_div, div_eq_mul_inv]
        have hexp1 : Real.exp (-x.re) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hle : ‖upperIncompleteGamma (s / 2) x‖ ≤
            C * (Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) :=
          hΓu.trans (by
            have : 0 ≤ C * (Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) := by positivity
            nlinarith)
        calc ‖upperIncompleteGamma (s / 2) x‖ * ‖Complex.Gamma (s / 2)‖⁻¹
            ≤ C * (Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) *
                ‖Complex.Gamma (s / 2)‖⁻¹ := mul_le_mul_of_nonneg_right hle (by positivity)
          _ = _ := by ring
      have hcpow_norm : ‖((n + 1 : ℕ) : ℂ) ^ (-s)‖ = ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [show ((n + 1 : ℕ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_cpow_eq_rpow_re_of_pos hm]; congr 1; simp [s]
      rw [norm_mul, hcpow_norm]
      refine (mul_le_mul_of_nonneg_left hQ_bd (by positivity)).trans_eq ?_
      rw [Real.mul_rpow Real.pi_pos.le (by positivity),
        show (((n + 1 : ℕ) : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) = ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]; norm_num]
      dsimp only [bound]
      have hpow : ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
          (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ := by
        rw [← Real.rpow_add hm, show -(1 / 2 : ℝ) + -(3 / 2 : ℝ) = -(2 : ℝ) by norm_num,
          Real.rpow_neg hm.le]
      rw [← hpow]; ring
  have hpole_tend : Tendsto
      (fun θ : ℝ ↦ (Real.pi : ℂ) ^ (s / 2) * Complex.exp (s * ((θ : ℂ) * Complex.I) / 2) /
        (s * Complex.Gamma (s / 2)))
      (𝓝[<] (Real.pi / 2))
      (𝓝 ((Real.pi : ℂ) ^ (s / 2) * Complex.exp ((Real.pi : ℂ) * Complex.I * s / 4) /
        (s * Complex.Gamma (s / 2)))) := by
    have hc : Continuous (fun θ : ℝ ↦ (Real.pi : ℂ) ^ (s / 2) *
        Complex.exp (s * ((θ : ℂ) * Complex.I) / 2) / (s * Complex.Gamma (s / 2))) := by fun_prop
    rw [show (Real.pi : ℂ) * Complex.I * s / 4 =
      s * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) / 2 by push_cast; ring]
    exact (hc.continuousAt (x := Real.pi / 2)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (Real.pi / 2)))
  have hrhs_tend := (Complex.continuous_re.continuousAt.tendsto.comp
    ((htsum_tend.sub hpole_tend).const_mul (riemannSiegelPhase t))).const_mul 2
  exact tendsto_nhds_unique (tendsto_const_nhds (x := hardyZ t) (f := 𝓝[<] (Real.pi / 2)))
    (hrhs_tend.congr' (Filter.Eventually.mono (Ioo_mem_nhdsLT (by positivity))
      fun θ hθ ↦ (hθ_eq θ hθ).symm))

/-! ### Section 2: Example 2 (`g(z) = exp(α z^2) / z`) -/

/-- The Example 2 Gaussian kernel `g(z) = exp(α z^2) / z` (`α > 0`). -/
def gaussKernel (α : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((α : ℂ) * z ^ 2) / z

/-- Unfolding lemma for `gaussKernel`. -/
theorem gaussKernel_def (α : ℝ) (z : ℂ) :
    gaussKernel α z = Complex.exp ((α : ℂ) * z ^ 2) / z := by rfl

/-- `gaussKernel α` satisfies `IsKuznetsovKernel a b` for every `α > 0`, `a > 1 / 2`, and
`b < π / 2` (in particular for arbitrarily large `a` and arbitrarily negative `b < 0`). -/
theorem isKuznetsovKernel_gauss {α a b : ℝ} (hα : 0 < α) (ha : 1 / 2 < a) (hb : b < Real.pi / 2) :
    IsKuznetsovKernel a b (gaussKernel α) := by
  refine IsKuznetsovKernel.of_le_growth ha hb
    (fun z _ ↦ by simp [gaussKernel_def, div_neg])
    ((Complex.differentiable_exp.comp
      ((differentiable_id.pow 2).const_mul (α : ℂ))).differentiableOn.div
      differentiableOn_id fun _ hz ↦ hz.2)
    ?_ ⟨Real.exp (α * a ^ 2 + b ^ 2 / (16 * α)), Real.exp_pos _, fun z hre him ↦ ?_⟩
  · have hc : Continuous (fun z : ℂ ↦ Complex.exp ((α : ℂ) * z ^ 2)) := by fun_prop
    have h0 : Tendsto (fun z : ℂ ↦ Complex.exp ((α : ℂ) * z ^ 2)) (𝓝[≠] 0) (𝓝 1) := by
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [gaussKernel_def, mul_div_cancel₀ _ hz]
  · rw [gaussKernel_def, norm_div, Complex.norm_exp, div_eq_mul_inv,
      show ((α : ℂ) * z ^ 2).re = α * (z.re ^ 2 - z.im ^ 2) by simp [sq, Complex.mul_re]]
    have hinv : ‖z‖⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (lt_of_lt_of_le him (Complex.abs_im_le_norm z)).le
    refine (mul_le_of_le_one_right (Real.exp_pos _).le hinv).trans ?_
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hzre2 : z.re ^ 2 ≤ a ^ 2 := by
      have : |z.re| ≤ a := hre.le; nlinarith [sq_abs z.re, abs_nonneg z.re]
    have hsq : 0 ≤ α * (|z.im| + b / (4 * α)) ^ 2 := by positivity
    have hcomp : -α * z.im ^ 2 - b * |z.im| / 2 ≤ b ^ 2 / (16 * α) := by
      have : α * (|z.im| + b / (4 * α)) ^ 2 =
          α * z.im ^ 2 + b * |z.im| / 2 + b ^ 2 / (16 * α) := by
        rw [← sq_abs z.im]; field_simp [hα.ne']; ring
      linarith
    nlinarith

/-- The closed-form Proposition 1 density in Example 2: `(8 √(π α))⁻¹ exp(-u^2 / (16 α))`. -/
def gaussProp1Density (α : ℝ) (u : ℂ) : ℂ :=
  ((8 * Real.sqrt (Real.pi * α) : ℝ) : ℂ)⁻¹ * Complex.exp (-u ^ 2 / (16 * (α : ℂ)))

/-- Unfolding lemma for `gaussProp1Density`. -/
theorem gaussProp1Density_def (α : ℝ) (u : ℂ) :
    gaussProp1Density α u =
      ((8 * Real.sqrt (Real.pi * α) : ℝ) : ℂ)⁻¹ * Complex.exp (-u ^ 2 / (16 * (α : ℂ))) := by rfl

/-- Explicit Gaussian evaluation of `prop1KernelLog (gaussKernel α) u`. -/
theorem prop1KernelLog_gauss {α : ℝ} (hα : 0 < α) (u : ℂ) :
    prop1KernelLog (gaussKernel α) u = gaussProp1Density α u := by
  rw [prop1KernelLog_def, prop1KernelLogAt_def, gaussProp1Density_def]
  have hint_eq : (fun y : ℝ ↦
      prop1MellinWeight (gaussKernel α) (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (-((((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I) * u))) =
      (fun y : ℝ ↦ (1 / 2 : ℂ) *
        Complex.exp ((-(4 * (α : ℂ))) * (y : ℂ) ^ 2 + (-Complex.I * u) * (y : ℂ) + 0)) := by
    ext y; simp only [Complex.ofReal_zero, zero_add]
    by_cases hy : y = 0
    · simp [hy]
    · have hyI : (y : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hy) Complex.I_ne_zero
      rw [prop1MellinWeight_of_ne_zero _ hyI, gaussKernel_def]
      have hcancel : (y : ℂ) * Complex.I *
          (Complex.exp ((α : ℂ) * (2 * ((y : ℂ) * Complex.I)) ^ 2) /
            (2 * ((y : ℂ) * Complex.I))) =
          (1 / 2 : ℂ) * Complex.exp ((α : ℂ) * (2 * ((y : ℂ) * Complex.I)) ^ 2) := by
        have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
        field_simp [hyc]
      rw [hcancel, mul_assoc, ← Complex.exp_add]; congr 2
      calc (α : ℂ) * (2 * ((y : ℂ) * Complex.I)) ^ 2 + -((y : ℂ) * Complex.I * u)
          = (α : ℂ) * (4 * (y : ℂ) ^ 2 * Complex.I ^ 2) +
              (-Complex.I * u) * (y : ℂ) := by ring
        _ = -(4 * (α : ℂ)) * (y : ℂ) ^ 2 + (-Complex.I * u) * (y : ℂ) + 0 := by
            rw [Complex.I_sq]; ring
  rw [hint_eq, integral_const_mul,
    integral_cexp_quadratic (by simp; linarith : (-(4 * (α : ℂ))).re < 0)]
  have hexp_eq : (0 : ℂ) - (-Complex.I * u) ^ 2 / (4 * -(4 * (α : ℂ))) =
      -u ^ 2 / (16 * (α : ℂ)) := by
    have hI2 : (-Complex.I * u) ^ 2 = -u ^ 2 := by
      calc (-Complex.I * u) ^ 2 = Complex.I ^ 2 * u ^ 2 := by ring
        _ = -u ^ 2 := by rw [Complex.I_sq]; ring
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    rw [hI2, zero_sub]; field_simp [hαc]; ring
  rw [hexp_eq, ← mul_assoc, ← mul_assoc]; congr 1
  have hcpow : ((Real.pi : ℂ) / -(-(4 * (α : ℂ)))) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (Real.pi / (4 * α)) : ℝ) : ℂ) := by
    rw [neg_neg, show (Real.pi : ℂ) / (4 * (α : ℂ)) = ((Real.pi / (4 * α) : ℝ) : ℂ) by
        push_cast; rfl, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ Real.pi / (4 * α)), Real.sqrt_eq_rpow]
  rw [hcpow]
  have hreal_pref : (2 * Real.pi)⁻¹ * (1 / 2) * Real.sqrt (Real.pi / (4 * α)) =
      (8 * Real.sqrt (Real.pi * α))⁻¹ := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_mul Real.pi_pos.le]
    have hs1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hs2 : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    field_simp [Real.pi_ne_zero, hs1, hs2]
    nlinarith [Real.mul_self_sqrt Real.pi_pos.le]
  have hc := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal_pref
  simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat] using hc

/-- Evaluation of `prop1Kernel (gaussKernel α)` on `x > 0` (`arXiv:2312.03261v1`, Example 2). -/
theorem prop1Kernel_gauss {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    prop1Kernel (gaussKernel α) (x : ℂ) =
      ((8 * Real.sqrt (Real.pi * α) : ℝ) : ℂ)⁻¹ *
        Complex.exp (-((Real.log x : ℂ) ^ 2) / (16 * (α : ℂ))) := by
  rw [prop1Kernel_def, ← Complex.ofReal_log hx.le, prop1KernelLog_gauss hα, gaussProp1Density_def]

/-- Normalization of the lognormal density `2 f(x) / x` with parameters `μ = 0, σ^2 = 8 α`
in Example 2 (`arXiv:2312.03261v1`). -/
theorem example_2_lognormal_density_integral {α : ℝ} (hα : 0 < α) :
    ∫ x in Set.Ioi (0 : ℝ), (2 * (prop1Kernel (gaussKernel α) (x : ℂ)).re / x) = 1 := by
  have hcongr : EqOn (fun x : ℝ ↦ 2 * (prop1Kernel (gaussKernel α) (x : ℂ)).re / x)
      (fun x : ℝ ↦ x⁻¹ • ((4 * Real.sqrt (Real.pi * α))⁻¹ *
        Real.exp (-(Real.log x) ^ 2 / (16 * α)))) (Set.Ioi 0) := fun x hx ↦ by
    dsimp only; rw [prop1Kernel_gauss hα hx]
    have hexp : Complex.exp (-((Real.log x : ℂ) ^ 2) / (16 * (α : ℂ))) =
        ((Real.exp (-(Real.log x) ^ 2 / (16 * α)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re,
      smul_eq_mul, div_eq_mul_inv]
    have hne : Real.sqrt (Real.pi * α) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hne]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    MeasureTheory.integral_Ioi_inv_smul_eq_integral_exp_neg]
  simp only [Real.log_exp, neg_sq]
  rw [integral_const_mul, show (fun u : ℝ ↦ Real.exp (-(u ^ 2) / (16 * α))) =
      fun u : ℝ ↦ Real.exp (-(1 / (16 * α)) * u ^ 2) by ext u; congr 1; ring,
    integral_gaussian (1 / (16 * α)), div_div_eq_mul_div, div_one,
    show Real.pi * (16 * α) = 16 * (Real.pi * α) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),
    show Real.sqrt 16 = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact inv_mul_cancel₀ (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by positivity)).ne')

private lemma exists_norm_upperIncompleteGammaLog_strip_le (ν : ℂ) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ w : ℂ, |w.im| ≤ Real.pi / 2 →
      ‖upperIncompleteGammaLog ν w‖ ≤ C * Real.exp (M * |w.re|) := by
  obtain ⟨C₁, hC₁, hbd1⟩ := exists_norm_upperIncompleteGammaLog_rightHalfPlane_le ν
  let I₁ : ℝ := ‖∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (ν - 1) * Complex.exp (-t)‖
  let M : ℝ := max |ν.re - 1| (‖ν‖ + 1) + 1
  let C₂ : ℝ := I₁ + Real.exp (1 + (‖ν‖ + 1) * (Real.pi / 2))
  refine ⟨max C₁ C₂, M, lt_of_lt_of_le hC₁ (le_max_left _ _), by dsimp only [M]; positivity,
    fun w hw ↦ ?_⟩
  by_cases hre : 0 ≤ w.re
  · have hexp_re : 0 ≤ (Complex.exp w).re := by
      rw [Complex.exp_re]
      exact mul_nonneg (Real.exp_pos _).le
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp hw).1], (abs_le.mp hw).2⟩)
    have h2 : (ν.re - 1) * w.re - (Complex.exp w).re ≤ M * |w.re| := by
      rw [abs_of_nonneg hre]
      have := mul_le_mul_of_nonneg_right (le_abs_self (ν.re - 1)) hre
      have : |ν.re - 1| ≤ M := (le_max_left _ _).trans (by dsimp only [M]; linarith)
      nlinarith
    exact (hbd1 w hw hre).trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr h2)
      (Real.exp_pos _).le (by positivity))
  · replace hre : w.re ≤ 0 := (not_le.mp hre).le
    rw [upperIncompleteGammaLog_def]
    have hwnorm : ‖w‖ ≤ |w.re| + Real.pi / 2 := by
      linarith [Complex.norm_le_abs_re_add_abs_im w]
    have hint_le : ‖∫ θ in Set.Ioo (0 : ℝ) 1,
        Complex.exp (ν * w * (θ : ℂ) - Complex.exp (w * (θ : ℂ)))‖ ≤
        Real.exp (1 + ‖ν‖ * (|w.re| + Real.pi / 2)) := by
      refine (norm_integral_le_integral_norm _).trans <|
        (setIntegral_mono_on
          ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set
            Set.Ioo_subset_Icc_self)
          (integrableOn_const (C := Real.exp (1 + ‖ν‖ * (|w.re| + Real.pi / 2))) (by simp))
          measurableSet_Ioo fun θ hθ ↦ ?_).trans_eq
          (by simp)
      rw [Complex.norm_exp, Complex.sub_re]; apply Real.exp_le_exp.mpr
      have hexp_le : -(Complex.exp (w * (θ : ℂ))).re ≤ 1 := by
        have hne : ‖Complex.exp (w * (θ : ℂ))‖ ≤ 1 := by
          rw [Complex.norm_exp, show (w * (θ : ℂ)).re = w.re * θ by simp]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hre hθ.1.le)
        linarith [Complex.abs_re_le_norm (Complex.exp (w * (θ : ℂ))),
          neg_le_abs (Complex.exp (w * (θ : ℂ))).re]
      have hmul_le : (ν * w * (θ : ℂ)).re ≤ ‖ν‖ * (|w.re| + Real.pi / 2) := by
        calc (ν * w * (θ : ℂ)).re ≤ ‖ν * w * (θ : ℂ)‖ := Complex.re_le_norm _
          _ = ‖ν‖ * ‖w‖ * θ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ.1.le]
          _ ≤ ‖ν‖ * (|w.re| + Real.pi / 2) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hwnorm (norm_nonneg _))
                hθ.2.le hθ.1.le (by positivity)
          _ = ‖ν‖ * (|w.re| + Real.pi / 2) := mul_one _
      linarith
    have hM_ge : ‖ν‖ + 1 ≤ M := (le_max_right _ _).trans (by dsimp only [M]; linarith)
    have h1_le : 1 ≤ Real.exp (M * |w.re|) := Real.one_le_exp (by dsimp only [M]; positivity)
    have hw_exp : ‖w‖ ≤ Real.exp (|w.re| + Real.pi / 2) :=
      hwnorm.trans (by linarith [Real.add_one_le_exp (|w.re| + Real.pi / 2)])
    have hterm2 : ‖w‖ * Real.exp (1 + ‖ν‖ * (|w.re| + Real.pi / 2)) ≤
        Real.exp (1 + (‖ν‖ + 1) * (Real.pi / 2)) * Real.exp (M * |w.re|) := by
      refine (mul_le_mul_of_nonneg_right hw_exp (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg w.re])
    calc ‖(∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (ν - 1) * Complex.exp (-t)) -
          w * ∫ θ in Set.Ioo (0 : ℝ) 1,
            Complex.exp (ν * w * (θ : ℂ) - Complex.exp (w * (θ : ℂ)))‖
        ≤ I₁ + ‖w * ∫ θ in Set.Ioo (0 : ℝ) 1,
            Complex.exp (ν * w * (θ : ℂ) - Complex.exp (w * (θ : ℂ)))‖ := norm_sub_le _ _
      _ ≤ I₁ + ‖w‖ * Real.exp (1 + ‖ν‖ * (|w.re| + Real.pi / 2)) := by
          rw [norm_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hint_le (norm_nonneg _))
      _ ≤ I₁ * Real.exp (M * |w.re|) +
            Real.exp (1 + (‖ν‖ + 1) * (Real.pi / 2)) * Real.exp (M * |w.re|) :=
          add_le_add (by have : 0 ≤ I₁ := norm_nonneg _; nlinarith) hterm2
      _ = C₂ * Real.exp (M * |w.re|) := by dsimp only [C₂]; ring
      _ ≤ max C₁ C₂ * Real.exp (M * |w.re|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma integrable_exp_abs_gaussianReal (c : ℝ) :
    Integrable (fun t : ℝ ↦ Real.exp (c * |t|)) (ProbabilityTheory.gaussianReal 0 1) := by
  refine ((ProbabilityTheory.integrable_exp_mul_gaussianReal c (μ := 0) (v := 1)).add
    (ProbabilityTheory.integrable_exp_mul_gaussianReal (-c) (μ := 0) (v := 1))).mono'
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (c * |t|)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-c * t)]
  · rw [abs_of_nonpos ht, show c * -t = -c * t by ring]; linarith [Real.exp_pos (c * t)]

private lemma differentiable_upperIncompleteGammaLog_right (ν : ℂ) :
    Differentiable ℂ (upperIncompleteGammaLog ν) := fun w ↦
  (differentiable_upperIncompleteGammaLog (ν, w)).comp w
    ((differentiableAt_const ν).prodMk differentiableAt_id)

private lemma analyticOnNhd_gaussian_upperIncompleteGammaLog (ν : ℂ) {σ : ℝ} (hσ : 0 < σ) :
    AnalyticOnNhd ℂ
      (fun u : ℂ ↦ ∫ t : ℝ, upperIncompleteGammaLog ν (u + ((σ * t : ℝ) : ℂ))
        ∂(ProbabilityTheory.gaussianReal 0 1))
      {u : ℂ | |u.im| < Real.pi / 2} := by
  have hopen : IsOpen {u : ℂ | |u.im| < Real.pi / 2} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  obtain ⟨C, M, hC, hM, hbd⟩ := exists_norm_upperIncompleteGammaLog_strip_le ν
  refine DifferentiableOn.analyticOnNhd (fun u₀ hu₀ ↦ ?_) hopen
  have hu₀_im : |u₀.im| < Real.pi / 2 := hu₀
  let r : ℝ := (Real.pi / 2 - |u₀.im|) / 4; have hr : 0 < r := by dsimp only [r]; linarith
  let F : ℂ → ℝ → ℂ := fun u t ↦ upperIncompleteGammaLog ν (u + ((σ * t : ℝ) : ℂ))
  let F' : ℂ → ℝ → ℂ := fun u t ↦ deriv (upperIncompleteGammaLog ν) (u + ((σ * t : ℝ) : ℂ))
  have hdiff_Γ := differentiable_upperIncompleteGammaLog_right ν
  have hcont_d : Continuous (deriv (upperIncompleteGammaLog ν)) :=
    continuousOn_univ.mp
      (hdiff_Γ.differentiableOn.analyticOnNhd isOpen_univ).deriv.continuousOn
  have hF_meas :
      ∀ᶠ u in 𝓝 u₀, AEStronglyMeasurable (F u) (ProbabilityTheory.gaussianReal 0 1) :=
    Filter.Eventually.of_forall fun u ↦
      (hdiff_Γ.continuous.comp (by fun_prop)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' u₀) (ProbabilityTheory.gaussianReal 0 1) :=
    (hcont_d.comp (by fun_prop)).aestronglyMeasurable
  have hF_int : Integrable (F u₀) (ProbabilityTheory.gaussianReal 0 1) :=
    ((integrable_exp_abs_gaussianReal (M * σ)).const_mul (C * Real.exp (M * |u₀.re|))).mono'
      (hdiff_Γ.continuous.comp (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ (hbd _ (by simpa using hu₀_im.le)).trans <| by
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
        have : |(u₀ + ((σ * t : ℝ) : ℂ)).re| ≤ |u₀.re| + σ * |t| := by
          simpa [abs_mul, abs_of_pos hσ] using abs_add_le u₀.re (σ * t)
        nlinarith)
  let K : ℝ := 2 * C * Real.exp (M * (|u₀.re| + 2 * r)) / r
  have hbound : ∀ᵐ t ∂(ProbabilityTheory.gaussianReal 0 1), ∀ u ∈ Metric.ball u₀ r,
      ‖F' u t‖ ≤ K * Real.exp (M * σ * |t|) :=
    Filter.Eventually.of_forall fun t u hu ↦ by
      have hd_u := mem_ball_iff_norm.mp hu
      have hre_u : |u.re - u₀.re| < r := by
        simpa [Complex.sub_re] using lt_of_le_of_lt (Complex.abs_re_le_norm _) hd_u
      have him_u : |u.im - u₀.im| < r := by
        simpa [Complex.sub_im] using lt_of_le_of_lt (Complex.abs_im_le_norm _) hd_u
      set z : ℂ := u + ((σ * t : ℝ) : ℂ)
      let B : ℝ := C * Real.exp (M * (|u₀.re| + 2 * r)) * Real.exp (M * σ * |t|)
      have hz_im : z.im = u.im := by simp [z]
      have hz_re_le : |z.re| ≤ |u₀.re| + r + σ * |t| := by
        have := abs_sub_abs_le_abs_sub u.re u₀.re
        have h3 : |z.re| ≤ |u.re| + σ * |t| := by
          simpa [z, abs_mul, abs_of_pos hσ] using abs_add_le u.re (σ * t)
        linarith
      have hu_im_le : |u.im| ≤ |u₀.im| + r := by
        have := abs_sub_abs_le_abs_sub u.im u₀.im; linarith
      have hmaps : MapsTo (upperIncompleteGammaLog ν) (Metric.ball z r)
          (Metric.closedBall (upperIncompleteGammaLog ν z) (2 * B)) := fun w hw ↦ by
        have hd_w := mem_ball_iff_norm.mp hw
        have hre_w : |w.re - z.re| < r := by
          simpa [Complex.sub_re] using lt_of_le_of_lt (Complex.abs_re_le_norm _) hd_w
        have him_w : |w.im - z.im| < r := by
          simpa [Complex.sub_im] using lt_of_le_of_lt (Complex.abs_im_le_norm _) hd_w
        have hw_im : |w.im| ≤ Real.pi / 2 := by
          have := abs_sub_abs_le_abs_sub w.im z.im
          rw [hz_im] at him_w this
          dsimp only [r] at hu_im_le him_w ⊢; linarith
        have hw_re : |w.re| ≤ |u₀.re| + 2 * r + σ * |t| := by
          have := abs_sub_abs_le_abs_sub w.re z.re; linarith
        have hw_bd : ‖upperIncompleteGammaLog ν w‖ ≤ B := (hbd w hw_im).trans <| by
          dsimp only [B]; rw [mul_assoc, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC.le
        have hz_bd : ‖upperIncompleteGammaLog ν z‖ ≤ B :=
          (hbd z (by rw [hz_im]; dsimp only [r] at hu_im_le; linarith)).trans <| by
            dsimp only [B]; rw [mul_assoc, ← Real.exp_add]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC.le
        rw [Metric.mem_closedBall, dist_eq_norm]; exact (norm_sub_le _ _).trans (by linarith)
      exact (Complex.norm_deriv_le_div_of_mapsTo_ball hdiff_Γ.differentiableOn hmaps hr).trans_eq
        (by dsimp only [K, B]; ring)
  have hdiff : ∀ᵐ t ∂(ProbabilityTheory.gaussianReal 0 1), ∀ u ∈ Metric.ball u₀ r,
      HasDerivAt (fun w ↦ F w t) (F' u t) u :=
    Filter.Eventually.of_forall fun t u _ ↦ by
      have hc := (hdiff_Γ (u + ((σ * t : ℝ) : ℂ))).hasDerivAt.comp u
        ((hasDerivAt_id u).add_const ((σ * t : ℝ) : ℂ))
      simpa [F, F', Function.comp_def] using hc
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds u₀ hr)
    hF_meas hF_int hF'_meas hbound ((integrable_exp_abs_gaussianReal (M * σ)).const_mul K)
    hdiff).2).differentiableAt.differentiableWithinAt

/-- Gaussian expectation representation of `mellinKernelLog a (gaussKernel α) s u` in Example 2
(`arXiv:2312.03261v1`), valid on the closed right-half-plane strip `|Im u| ≤ π / 2`. -/
theorem example_2_mellinKernelLog_eq_gaussianReal {α a : ℝ} (hα : 0 < α) (ha : 1 / 2 < a)
    {s u : ℂ} (hs : -a < s.re) (hu : |u.im| ≤ Real.pi / 2) :
    mellinKernelLog a (gaussKernel α) s u =
      (1 / 2 : ℂ) * Complex.exp (-s * u / 2) *
        ∫ t : ℝ, upperIncompleteGammaLog (s / 2) (u + ((Real.sqrt (8 * α) * t : ℝ) : ℂ))
          ∂(ProbabilityTheory.gaussianReal 0 1) := by
  let σ : ℝ := Real.sqrt (8 * α); have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hg : IsKuznetsovKernel a (-1) (gaussKernel α) :=
    isKuznetsovKernel_gauss hα ha (by linarith [Real.pi_pos])
  have hreal : ∀ r : ℝ, mellinKernelLog a (gaussKernel α) s (r : ℂ) =
      (1 / 2 : ℂ) * Complex.exp (-s * (r : ℂ) / 2) *
        ∫ t : ℝ, upperIncompleteGammaLog (s / 2) ((r : ℂ) + ((σ * t : ℝ) : ℂ))
          ∂(ProbabilityTheory.gaussianReal 0 1) := fun r ↦ by
    rw [proposition_1_log hg (by norm_num) hs (u := (r : ℂ)) (by simp),
      mul_assoc (1 / 2 : ℂ), mul_comm (1 / 2 : ℂ), mul_assoc]; congr 1
    have hcongr : EqOn (fun v : ℝ ↦ upperIncompleteGamma (s / 2) (v : ℂ) *
          prop1KernelLog (gaussKernel α) ((r : ℂ) - (Real.log v : ℂ)) * (v : ℂ)⁻¹)
        (fun v : ℝ ↦ v⁻¹ • (upperIncompleteGammaLog (s / 2) (Real.log v) *
          gaussProp1Density α ((r : ℂ) - (Real.log v : ℂ)))) (Set.Ioi 0) := fun v hv ↦ by
      dsimp only; have hv0 : 0 < v := hv
      rw [upperIncompleteGamma_of_ne_zero _ (Complex.ofReal_ne_zero.mpr hv0.ne'),
        ← Complex.ofReal_log hv0.le, prop1KernelLog_gauss hα, Complex.real_smul,
        Complex.ofReal_inv]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      MeasureTheory.integral_Ioi_inv_smul_eq_integral_exp_neg]
    simp only [Real.log_exp]
    rw [← MeasureTheory.integral_neg_eq_self (fun y : ℝ ↦
      upperIncompleteGammaLog (s / 2) ((-y : ℝ) : ℂ) *
        gaussProp1Density α ((r : ℂ) - ((-y : ℝ) : ℂ)))]
    simp only [neg_neg]
    rw [← MeasureTheory.integral_add_left_eq_self (fun y : ℝ ↦
      upperIncompleteGammaLog (s / 2) (y : ℂ) * gaussProp1Density α ((r : ℂ) - (y : ℂ))) r]
    have hscale := MeasureTheory.Measure.integral_comp_mul_left
      (fun w : ℝ ↦ upperIncompleteGammaLog (s / 2) (((r + w : ℝ) : ℂ)) *
        gaussProp1Density α ((r : ℂ) - ((r + w : ℝ) : ℂ))) σ
    rw [abs_inv, abs_of_pos hσ] at hscale
    have hmul : ∫ w : ℝ, upperIncompleteGammaLog (s / 2) (((r + w : ℝ) : ℂ)) *
          gaussProp1Density α ((r : ℂ) - ((r + w : ℝ) : ℂ)) =
        σ • ∫ t : ℝ, upperIncompleteGammaLog (s / 2) (((r + σ * t : ℝ) : ℂ)) *
          gaussProp1Density α ((r : ℂ) - ((r + σ * t : ℝ) : ℂ)) := by
      rw [hscale, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
    rw [hmul, ← MeasureTheory.integral_smul,
      ProbabilityTheory.integral_gaussianReal_eq_integral_smul (v := 1) one_ne_zero,
      ← integral_mul_const]
    congr 1; ext t
    have hpref : σ * (8 * Real.sqrt (Real.pi * α))⁻¹ =
        (1 / 2 : ℝ) * (Real.sqrt (2 * Real.pi * (1 : NNReal)))⁻¹ := by
      have hσ_eq : σ = 2 * Real.sqrt (2 * α) := by
        dsimp only [σ]; rw [show (8 * α : ℝ) = 4 * (2 * α) by ring,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      simp only [NNReal.coe_one, mul_one]
      rw [hσ_eq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul Real.pi_pos.le,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hs_a : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
      have hs_p : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hs_2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp [hs_a, hs_p, hs_2]; nlinarith [Real.mul_self_sqrt zero_le_two]
    have hexp_eq : -(((r : ℂ) - ((r + σ * t : ℝ) : ℂ)) ^ 2) / (16 * (α : ℂ)) =
        ((-(t - 0) ^ 2 / (2 * (1 : NNReal)) : ℝ) : ℂ) := by
      have hsub : (r : ℂ) - ((r + σ * t : ℝ) : ℂ) = -((σ * t : ℝ) : ℂ) := by push_cast; ring
      have hσ2 : (σ : ℂ) ^ 2 = ((8 * α : ℝ) : ℂ) := by
        exact_mod_cast Real.sq_sqrt (by positivity)
      rw [hsub, neg_sq]; push_cast; rw [mul_pow, hσ2]; push_cast
      have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
      field_simp [hαc]; ring
    rw [gaussProp1Density_def, hexp_eq, ← Complex.ofReal_exp,
      ProbabilityTheory.gaussianPDFReal_def, Complex.real_smul, Complex.real_smul]
    push_cast
    have hpref_c : (σ : ℂ) * (8 * (Real.sqrt (Real.pi * α) : ℂ))⁻¹ =
        (1 / 2 : ℂ) * (Real.sqrt (2 * Real.pi * 1) : ℂ)⁻¹ := by
      have h := congrArg (fun x : ℝ ↦ (x : ℂ)) hpref
      simp only [NNReal.coe_one] at h
      simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat] using h
    linear_combination
      (upperIncompleteGammaLog (s / 2) ((r : ℂ) + (σ : ℂ) * (t : ℂ)) *
        Complex.exp (-((t : ℂ) - 0) ^ 2 / (2 * 1))) * hpref_c
  have hopen_eq : ∀ z : ℂ, |z.im| < Real.pi / 2 →
      mellinKernelLog a (gaussKernel α) s z = (1 / 2 : ℂ) * Complex.exp (-s * z / 2) *
        ∫ t : ℝ, upperIncompleteGammaLog (s / 2) (z + ((σ * t : ℝ) : ℂ))
          ∂(ProbabilityTheory.gaussianReal 0 1) :=
    eqOn_strip_of_eq_ofReal (by positivity)
      (fun z hz ↦ (analyticOnNhd_mellinKernelLog hg (s, z)
        (mem_kuznetsovLogDomain.mpr ⟨hs, by
          dsimp only; linarith [show |z.im| < Real.pi / 2 from hz]⟩)).comp
        (analyticAt_const.prod analyticAt_id))
      ((analyticOnNhd_const.mul
        ((Complex.differentiable_exp.comp
          ((differentiable_id.const_mul (-s)).div_const 2)).differentiableOn.analyticOnNhd
          isOpen_univ |>.mono (Set.subset_univ _))).mul
        (analyticOnNhd_gaussian_upperIncompleteGammaLog (s / 2) hσ)) hreal
  rcases hu.lt_or_eq with hlt | heq
  · exact hopen_eq u hlt
  · let seq : ℕ → ℂ := fun n ↦
      (u.re : ℂ) + (((1 - ((n + 2 : ℕ) : ℝ)⁻¹) * u.im : ℝ) : ℂ) * Complex.I
    have hseq_tend : Tendsto seq atTop (𝓝 u) := by
      have hfac : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
      have him_t : Tendsto
          (fun n : ℕ ↦ (((1 - ((n + 2 : ℕ) : ℝ)⁻¹) * u.im : ℝ) : ℂ) * Complex.I)
          atTop (𝓝 ((u.im : ℂ) * Complex.I)) := by
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (hfac.mul_const u.im)).mul_const Complex.I
      simpa [seq, Complex.re_add_im] using (tendsto_const_nhds (x := (u.re : ℂ))).add him_t
    have hseq_im : ∀ n : ℕ, |(seq n).im| < Real.pi / 2 := fun n ↦ by
      have him : (seq n).im = (1 - ((n + 2 : ℕ) : ℝ)⁻¹) * u.im := by
        simp only [seq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
      have hpos : 0 < ((n + 2 : ℕ) : ℝ)⁻¹ := by positivity
      have hle : ((n + 2 : ℕ) : ℝ)⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]; exact Or.inr (by exact_mod_cast (by omega : 1 < n + 2))
      rw [him, abs_mul, abs_of_pos (sub_pos.mpr hle), heq]; nlinarith [Real.pi_pos]
    have hL_tend := ((analyticOnNhd_mellinKernelLog hg (s, u)
      (mem_kuznetsovLogDomain.mpr ⟨hs, by linarith⟩)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).tendsto.comp hseq_tend
    obtain ⟨C, M, hC, hM, hbd⟩ := exists_norm_upperIncompleteGammaLog_strip_le (s / 2)
    have hdiff_Γ := differentiable_upperIncompleteGammaLog_right (s / 2)
    have hint_tend : Tendsto
        (fun n : ℕ ↦ ∫ t : ℝ, upperIncompleteGammaLog (s / 2) (seq n + ((σ * t : ℝ) : ℂ))
          ∂(ProbabilityTheory.gaussianReal 0 1))
        atTop (𝓝 (∫ t : ℝ, upperIncompleteGammaLog (s / 2) (u + ((σ * t : ℝ) : ℂ))
          ∂(ProbabilityTheory.gaussianReal 0 1))) :=
      tendsto_integral_of_dominated_convergence
        (fun t : ℝ ↦ C * Real.exp (M * |u.re|) * Real.exp (M * σ * |t|))
        (fun n ↦ (hdiff_Γ.continuous.comp (by fun_prop)).aestronglyMeasurable)
        ((integrable_exp_abs_gaussianReal (M * σ)).const_mul (C * Real.exp (M * |u.re|)))
        (fun n ↦ Filter.Eventually.of_forall fun t ↦
          (hbd _ (by simpa using (hseq_im n).le)).trans <| by
            rw [mul_assoc, ← Real.exp_add]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
            have hseq_re : (seq n).re = u.re := by simp [seq]
            have : |(seq n + ((σ * t : ℝ) : ℂ)).re| ≤ |u.re| + σ * |t| := by
              simpa [hseq_re, abs_mul, abs_of_pos hσ] using abs_add_le u.re (σ * t)
            nlinarith)
        (Filter.Eventually.of_forall fun t ↦
          hdiff_Γ.continuous.continuousAt.tendsto.comp (hseq_tend.add tendsto_const_nhds))
    have hR_tend := (((Complex.continuous_exp.continuousAt.tendsto.comp
      ((hseq_tend.const_mul (-s)).div_const 2))).const_mul (1 / 2 : ℂ)).mul hint_tend
    exact tendsto_nhds_unique hL_tend
      (hR_tend.congr fun n ↦ (hopen_eq (seq n) (hseq_im n)).symm)

/-- Probabilistic expectation representation of `mellinKernel a (gaussKernel α) s x` for any
standard normal random variable `X` on any measurable space `(Ω, P)` and any nonzero `x` in the
closed right half-plane `0 ≤ Re x` (`arXiv:2312.03261v1`, Example 2). -/
theorem example_2_mellinKernel_eq_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 1) P)
    {α a : ℝ} (hα : 0 < α) (ha : 1 / 2 < a) {s x : ℂ} (hs : -a < s.re)
    (hx0 : x ≠ 0) (hx_re : 0 ≤ x.re) :
    mellinKernel a (gaussKernel α) s x =
      (1 / 2 : ℂ) * x ^ (-s / 2) *
        ∫ ω, upperIncompleteGamma (s / 2)
          (x * Complex.exp ((Real.sqrt (8 * α) * X ω : ℝ) : ℂ)) ∂P := by
  have harg : |(Complex.log x).im| ≤ Real.pi / 2 := by
    rw [Complex.log_im]; exact abs_arg_le_pi_div_two_of_re_nonneg hx0 hx_re
  rw [mellinKernel_def, example_2_mellinKernelLog_eq_gaussianReal hα ha hs harg,
    Complex.cpow_def_of_ne_zero hx0,
    show Complex.log x * (-s / 2) = -s * Complex.log x / 2 by ring]
  congr 1
  let f : ℝ → ℂ := fun t ↦
    upperIncompleteGammaLog (s / 2) (Complex.log x + ((Real.sqrt (8 * α) * t : ℝ) : ℂ))
  have hf_meas : AEStronglyMeasurable f (ProbabilityTheory.gaussianReal 0 1) :=
    ((differentiable_upperIncompleteGammaLog_right (s / 2)).continuous.comp
      (by fun_prop)).aestronglyMeasurable
  rw [← hX.integral_comp hf_meas]
  congr 1; ext ω; dsimp only [Function.comp_apply, f]
  rw [upperIncompleteGamma_of_ne_zero _ (mul_ne_zero hx0 (Complex.exp_ne_zero _))]
  congr 1
  rw [← Complex.ofReal_exp, mul_comm x, log_ofReal_mul (Real.exp_pos _) hx0, Real.log_exp,
    add_comm]

/-- **Example 2** logarithmic-coordinate series expansion of `completedRiemannZeta s`
for any `α > 0`, `a > 1 / 2`, `1 - a < Re s < a`, `s ≠ 0, 1`, and ANY `u : ℂ`. -/
theorem example_2_expansion_log {α a : ℝ} (hα : 0 < α) (ha : 1 / 2 < a) {s u : ℂ}
    (hs_lo : 1 - a < s.re) (hs_hi : s.re < a) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    completedRiemannZeta s =
      Complex.exp (s * u / 2) * (-gaussKernel α s + 2 * ∑' n : ℕ,
        mellinKernelLog a (gaussKernel α) s
          (Complex.log (Real.pi : ℂ) + u + 2 * Complex.log ((n + 1 : ℕ) : ℂ))) +
      Complex.exp ((s - 1) * u / 2) * (-gaussKernel α (1 - s) + 2 * ∑' n : ℕ,
        mellinKernelLog a (gaussKernel α) (1 - s)
          (Complex.log (Real.pi : ℂ) - u + 2 * Complex.log ((n + 1 : ℕ) : ℂ))) :=
  theorem_1_part_ii_log (isKuznetsovKernel_gauss hα ha (b := -(|u.im| + 1))
    (by linarith [abs_nonneg u.im, Real.pi_pos]))
    (by linarith [Real.pi_pos]) hs_lo hs_hi hs0 hs1

private lemma tsum_mellinKernel_gauss_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 1) P)
    {α a : ℝ} (hα : 0 < α) (ha : 1 / 2 < a) {w τ : ℂ} (hw : -a < w.re)
    (hτ0 : τ ≠ 0) (hτ_re : 0 ≤ τ.re) :
    τ ^ (w / 2) * (2 * ∑' n : ℕ,
        mellinKernel a (gaussKernel α) w ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2)) =
      (Real.pi : ℂ) ^ (-w / 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-w) *
        (∫ ω, upperIncompleteGamma (w / 2)
          ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2 *
            Complex.exp ((Real.sqrt (8 * α) * X ω : ℝ) : ℂ)) ∂P) := by
  rw [← mul_assoc, ← tsum_mul_left, ← tsum_mul_left]; congr 1; ext n
  have hpm : 0 < Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hne_n : (Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hτ0)
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
  have hre_n : 0 ≤ ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2).re := by
    rw [show (Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2 =
      ((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * τ by push_cast; ring, Complex.re_ofReal_mul]
    exact mul_nonneg hpm.le hτ_re
  have hcancel : τ ^ (w / 2) * τ ^ (-w / 2) = 1 := by
    rw [← Complex.cpow_add _ _ hτ0, show w / 2 + -w / 2 = 0 by ring, Complex.cpow_zero]
  rw [example_2_mellinKernel_eq_expectation hX hα ha hw hne_n hre_n,
    cpow_pi_mul_tau_mul_sq hτ0 n (-w / 2), show 2 * (-w / 2) = -w by ring]
  calc τ ^ (w / 2) * 2 * ((1 / 2 : ℂ) *
        ((Real.pi : ℂ) ^ (-w / 2) * ((n + 1 : ℕ) : ℂ) ^ (-w) * τ ^ (-w / 2)) *
        (∫ ω, upperIncompleteGamma (w / 2)
          ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2 *
            Complex.exp ((Real.sqrt (8 * α) * X ω : ℝ) : ℂ)) ∂P))
      = (τ ^ (w / 2) * τ ^ (-w / 2)) * ((Real.pi : ℂ) ^ (-w / 2) *
          (((n + 1 : ℕ) : ℂ) ^ (-w) * ∫ ω, upperIncompleteGamma (w / 2)
            ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2 *
              Complex.exp ((Real.sqrt (8 * α) * X ω : ℝ) : ℂ)) ∂P)) := by ring
    _ = _ := by rw [hcancel, one_mul]

/-- **Example 2** expectation series expansion of `completedRiemannZeta s` for all `α > 0`,
`s ≠ 0, 1`, any `τ ≠ 0` with `0 ≤ Re τ`, and any standard normal random variable `X`. -/
theorem example_2_expansion_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα : 0 < α) {s τ : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hτ0 : τ ≠ 0) (hτ_re : 0 ≤ τ.re) :
    completedRiemannZeta s =
      -(τ ^ (s / 2) * gaussKernel α s) +
        (Real.pi : ℂ) ^ (-s / 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s) *
          (∫ ω, upperIncompleteGamma (s / 2)
            ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2 *
              Complex.exp ((Real.sqrt (8 * α) * X ω : ℝ) : ℂ)) ∂P) +
      -(τ ^ ((s - 1) / 2) * gaussKernel α (1 - s)) +
        (Real.pi : ℂ) ^ ((s - 1) / 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (s - 1) *
          (∫ ω, upperIncompleteGamma ((1 - s) / 2)
            ((Real.pi : ℂ) * τ⁻¹ * ((n + 1 : ℕ) : ℂ) ^ 2 *
              Complex.exp ((Real.sqrt (8 * α) * X ω : ℝ) : ℂ)) ∂P) := by
  let a : ℝ := |s.re| + 2
  have ha : (1 / 2 : ℝ) < a := by dsimp only [a]; linarith [abs_nonneg s.re]
  have hs_lo : 1 - a < s.re := by have := neg_abs_le s.re; dsimp only [a]; linarith
  have hs_hi : s.re < a := by have := le_abs_self s.re; dsimp only [a]; linarith
  have hτ_slit : τ ∈ Complex.slitPlane := slitPlane_of_re_nonneg_ne_zero hτ0 hτ_re
  have hmain := theorem_1_part_ii
    (isKuznetsovKernel_gauss hα ha (b := -1) (by linarith [Real.pi_pos]))
    hτ_slit (by have := abs_arg_le_pi_div_two_of_re_nonneg hτ0 hτ_re; linarith)
    hs_lo hs_hi hs0 hs1
  have hpow_inv : τ ^ ((s - 1) / 2) = (τ⁻¹) ^ ((1 - s) / 2) := by
    rw [Complex.cpow_def_of_ne_zero hτ0, Complex.cpow_def_of_ne_zero (inv_ne_zero hτ0),
      log_inv_of_slitPlane hτ_slit]; congr 1; ring
  have h1 := tsum_mellinKernel_gauss_eq hX hα ha (by linarith) hτ0 hτ_re
  have h2 := tsum_mellinKernel_gauss_eq hX hα ha (w := 1 - s) (by simp [Complex.sub_re]; linarith)
    (inv_ne_zero hτ0) (by rw [Complex.inv_re]; exact div_nonneg hτ_re (Complex.normSq_nonneg τ))
  rw [← hpow_inv, show -(1 - s) / 2 = (s - 1) / 2 by ring,
    show -(1 - s) = s - 1 by ring] at h2
  rw [hmain, mul_add, mul_add, h1, h2]; ring

end Papers.arxiv_2312_03261
