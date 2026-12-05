module

/- Source paper attribution (adapted work):
   Adapted from Philipp Krah et al. (https://arxiv.org/abs/2311.09379v2); copyright (c) 2023 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2311_09379/README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Philipp Krah, Xi-Yuan Yin, Julius Bergmann,
Jean-Christophe Nave, and Kai Schneider, "A Characteristic Mapping Method for Vlasov--Poisson
with Extreme Resolution Properties", arXiv:2311.09379 (v2), https://arxiv.org/abs/2311.09379v2
(Commun. Comput. Phys., 35 (2024), pp. 905-937, DOI: 10.4208/cicp.OA-2024-0012).
Original paper copyright (c) 2023-2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2311_09379/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2311_09379.CharacteristicMap

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Periodic Velocity Extension, Advection Error Bounds, and Boundary-Layer Optimization

Formalization of Section 3.2.1 and Appendix A of Philipp Krah, Xi-Yuan Yin, Julius Bergmann,
Jean-Christophe Nave,
and Kai Schneider, *A Characteristic Mapping Method for Vlasov--Poisson with Extreme Resolution
Properties* (`arXiv:2311.09379v2`), under standard Lean axioms.

## Main declarations

* **Standard bump mollifier $\eta$**: `mollifierNormConst`,
  `mollifierNormConst_pos`, `stdMollifier`,
  `stdMollifier_of_abs_lt_one`, `stdMollifier_of_one_le_abs`,
  `contDiff_stdMollifier`, `stdMollifier_neg`,
  `stdMollifier_nonneg`, `support_stdMollifier`,
  `intervalIntegral_stdMollifier`, `integral_stdMollifier`,
  `intervalIntegral_stdMollifier_left_half`.
* **Total circulation vanishing condition**: `periodizedVorticity`,
  `integral_periodizedVorticity`, `totalCirculation_eq_zero_iff`,
  `totalCirculation_eq_zero_iff_boundary`.
* **Unscaled profile, rescaled Heaviside, and $2L_v$-periodic velocity**:
  `unscaledSigma`, `unscaledSigma_eq_one_of_mem_Icc`,
  `unscaledSigma_le_one`, `intervalIntegral_unscaledSigma`,
  `paperRescaledHeaviside`,
  `integral_paperRescaledHeaviside_ne_zero_landau`,
  `rescaledHeaviside`, `rescaledHeaviside_eq`,
  `rescaledHeaviside_eq_one_of_mem_Icc`,
  `intervalIntegral_rescaledHeaviside`, `periodicHeaviside`,
  `periodicHeaviside_periodic`, `contDiff_periodicHeaviside`,
  `periodicHeaviside_eq_rescaledHeaviside_of_mem_Icc`,
  `periodizedVelocity`, `contDiff_periodizedVelocity`,
  `deriv_periodizedVelocity`, `periodizedVelocity_periodic`,
  `periodizedVelocity_neg`, `periodizedVelocity_at_pos_bdry`,
  `periodizedVelocity_at_neg_bdry`,
  `periodizedVelocity_eq_id_of_mem_Icc`.
* **Advection error bounds and strip containment**:
  `advection_error_le_union_support_of_lipschitz`,
  `advection_error_le_union_support_of_fderiv_le`,
  `advection_error_gt_one_side_support_bound`,
  `periodized_pullback_eq_exact_of_support_subset_strip`.
* **Appendix A**: `boxVorticity`, `boxVorticity_eq_one_of_mem_Ioo`,
  `intervalIntegral_boxVorticity`,
  `no_analyticOnNhd_periodic_vorticity_extension`,
  `wastedGridPoints`, `spatialTruncErrorModel`,
  `extensionErrorModel`, `totalExtensionErrorModel`,
  `extensionEfficiency`, `extensionOptimalityResidual`,
  `hasDerivAt_totalExtensionErrorModel`,
  `extensionOptimalityResidual_eq_zero_of_isLocalMin`,
  `exists_globalMin_totalExtensionErrorModel`.

## Source correspondence

* `\label{subsec:periodify}`,
  `\label{eq:rescale_shifted}` (lines 253–318): `stdMollifier`, `periodizedVorticity`,
  `totalCirculation_eq_zero_iff`, `unscaledSigma`, `paperRescaledHeaviside`, `rescaledHeaviside`,
  `periodicHeaviside`, `periodizedVelocity`, `advection_error_le_union_support_of_lipschitz`,
  `periodized_pullback_eq_exact_of_support_subset_strip`.
* `\label{appdx:BLayer}`, `\label{eq:ExtensionOptimizationFormula}` (lines 998–1044):
  `boxVorticity`, `no_analyticOnNhd_periodic_vorticity_extension`, `wastedGridPoints`,
  `spatialTruncErrorModel`, `extensionErrorModel`, `totalExtensionErrorModel`,
  `extensionEfficiency`, `extensionOptimalityResidual`, `hasDerivAt_totalExtensionErrorModel`,
  `extensionOptimalityResidual_eq_zero_of_isLocalMin`, `exists_globalMin_totalExtensionErrorModel`.

## Formalization Notes

* **Rescaling shift normalization in Section 3.2.1**: Line 297
  subtracts the domain integral $C = \int_{-L_v}^{L_v} \sigma(w)\,\mathrm{d}w$ rather than the
  domain average $\bar{\sigma} = \frac{1}{2L_v}\int_{-L_v}^{L_v} \sigma(w)\,\mathrm{d}w$. For
  $L_v = 4\pi$ and $a = 0.1\,L_v$, this gives $\int_{-L_v}^{L_v} h(v)\,\mathrm{d}v \neq 0$
  (`integral_paperRescaledHeaviside_ne_zero_landau`), violating `\label{eq:h_circ_condition}`.
  Subtracting $\bar{\sigma}$ (`rescaledHeaviside`) yields $1 - \frac{2L_v}{a}\eta((|v|-L_v)/a)$
  with zero integral (`rescaledHeaviside_eq`, `intervalIntegral_rescaledHeaviside`).
* **One-sided support restriction in Section 3.2.1 (lines 305–309)**: Pointwise and
  computational-strip error bounds using only $\mathbf{1}_{R_t}$ ($R_t = \Phi^{-1}(R_0)$) or
  $\nabla f_0|_{\Phi}$ miss points $z \in \tilde{R}_t \setminus R_t$ where $X(z) \in R_0$ while
  $\Phi(z) \notin R_0$ (`advection_error_gt_one_side_support_bound`). Replacing $\mathbf{1}_{R_t}$
  by $\mathbf{1}_{R_t \cup \tilde{R}_t}$ restores the pointwise bound
  (`advection_error_le_union_support_of_lipschitz`), and strip containment on $[0, T]$ gives
  $f_0 \circ X_t = f_0 \circ \Phi_t$ globally
  (`periodized_pullback_eq_exact_of_support_subset_strip`). For global homeomorphisms $X, \Phi$
  of $\mathbb{R}^2$ and globally $L$-Lipschitz compactly supported $f_0$, the global supremum
  bound $|f_0(X z) - f_0(\Phi z)| \le L \sup_{w \in R_t}\|X w - \Phi w\|$ holds by Brouwer degree
  invariance on $R_0$, whereas the pointwise indicator and strip-restricted bounds fail.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace Papers.arxiv_2311_09379

/-! ### Section 1: Standard Bump Mollifier -/

section BumpMollifier
/-- Normalization constant $I = \int_{-1}^{1} e^{-1/(1 - x^2)}\,\mathrm{d}x$ for the standard
$C^\infty$ bump mollifier. -/
def mollifierNormConst : ℝ := ∫ x in (-1 : ℝ)..1, expNegInvGlue (1 - x ^ 2)

/-- Unfolding identity for `mollifierNormConst`. -/
theorem mollifierNormConst_def :
    mollifierNormConst = ∫ x in (-1 : ℝ)..1, expNegInvGlue (1 - x ^ 2) := rfl

/-- Strict positivity $0 < I$ of the mollifier normalization constant. -/
theorem mollifierNormConst_pos : 0 < mollifierNormConst := by
  rw [mollifierNormConst_def]
  refine intervalIntegral.integral_pos (by norm_num) ?_ (fun x _ ↦ expNegInvGlue.nonneg _)
    ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
  · exact ((expNegInvGlue.contDiff (n := 0)).continuous.comp
      (continuous_const.sub (continuous_id.pow 2))).continuousOn
  · simpa using expNegInvGlue.pos_of_pos (by norm_num : (0 : ℝ) < 1 - 0 ^ 2)

/-- Non-vanishing of the mollifier normalization constant. -/
theorem mollifierNormConst_ne_zero : mollifierNormConst ≠ 0 := mollifierNormConst_pos.ne'

/-- Standard smooth compactly-supported bump mollifier $\eta(v) = I^{-1} e^{-1/(1 - |v|^2)}$ for
$|v| < 1$ and $0$ for $|v| \ge 1$. -/
def stdMollifier (v : ℝ) : ℝ := mollifierNormConst⁻¹ * expNegInvGlue (1 - v ^ 2)

/-- Unfolding identity for `stdMollifier`. -/
theorem stdMollifier_def :
    stdMollifier = fun v ↦ mollifierNormConst⁻¹ * expNegInvGlue (1 - v ^ 2) := rfl

@[simp, grind =] theorem stdMollifier_apply (v : ℝ) :
    stdMollifier v = mollifierNormConst⁻¹ * expNegInvGlue (1 - v ^ 2) := rfl

/-- Piecewise interior formula $\eta(v) = I^{-1} \exp(-1 / (1 - |v|^2))$ for $|v| < 1$. -/
theorem stdMollifier_of_abs_lt_one {v : ℝ} (hv : |v| < 1) :
    stdMollifier v = mollifierNormConst⁻¹ * Real.exp (-1 / (1 - |v| ^ 2)) := by
  have hsq : v ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg v]
  have hpos : 0 < 1 - v ^ 2 := sub_pos.mpr hsq
  simp only [stdMollifier_apply, expNegInvGlue, not_le.mpr hpos, ↓reduceIte, sq_abs, neg_div,
    one_div]

/-- Exterior vanishing $\eta(v) = 0$ for $|v| \ge 1$. -/
theorem stdMollifier_of_one_le_abs {v : ℝ} (hv : 1 ≤ |v|) : stdMollifier v = 0 := by
  have hsq : 1 ≤ v ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg v]
  rw [stdMollifier_apply, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hsq), mul_zero]

/-- Smoothness (`C^∞`) of `stdMollifier` on $\mathbb{R}$. -/
theorem contDiff_stdMollifier : ContDiff ℝ ∞ stdMollifier := by
  rw [stdMollifier_def]
  exact contDiff_const.mul
    ((expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.sub (contDiff_id.pow 2)))

/-- Evenness $\eta(-v) = \eta(v)$ of the standard bump mollifier. -/
theorem stdMollifier_neg (v : ℝ) : stdMollifier (-v) = stdMollifier v := by
  simp [stdMollifier_apply]

/-- Non-negativity $0 \le \eta(v)$ of the standard bump mollifier. -/
theorem stdMollifier_nonneg (v : ℝ) : 0 ≤ stdMollifier v :=
  mul_nonneg (inv_nonneg.mpr mollifierNormConst_pos.le) (expNegInvGlue.nonneg _)

/-- Strict positivity $0 < \eta(v)$ when $|v| < 1$. -/
theorem stdMollifier_pos_of_abs_lt_one {v : ℝ} (hv : |v| < 1) : 0 < stdMollifier v := by
  have hsq : v ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg v]
  exact mul_pos (inv_pos.mpr mollifierNormConst_pos) (expNegInvGlue.pos_of_pos (sub_pos.mpr hsq))

/-- Open support $\mathrm{supp}(\eta) = (-1, 1)$ of the standard bump mollifier. -/
theorem support_stdMollifier : Function.support stdMollifier = Set.Ioo (-1) 1 := by
  ext v; simp only [Function.mem_support, ne_eq, Set.mem_Ioo]
  refine ⟨fun h ↦ by_contra fun hnot ↦ h (stdMollifier_of_one_le_abs ?_),
    fun hv ↦ (stdMollifier_pos_of_abs_lt_one (abs_lt.mpr hv)).ne'⟩
  rcases le_or_gt 1 v with hv1 | hv1
  · exact le_trans hv1 (le_abs_self v)
  · rcases le_or_gt v (-1) with hv2 | hv2
    · exact le_trans (by linarith) (neg_le_abs v)
    · exact False.elim (hnot ⟨hv2, hv1⟩)

/-- Unit interval normalization $\int_{-1}^{1} \eta(v)\,\mathrm{d}v = 1$. -/
theorem intervalIntegral_stdMollifier : ∫ v in (-1 : ℝ)..1, stdMollifier v = 1 := by
  simp_rw [stdMollifier_apply, intervalIntegral.integral_const_mul, ← mollifierNormConst_def]
  exact inv_mul_cancel₀ mollifierNormConst_ne_zero

/-- Unit whole-line normalization $\int_{\mathbb{R}} \eta(v)\,\mathrm{d}v = 1$. -/
theorem integral_stdMollifier : ∫ v, stdMollifier v = 1 := by
  have hsupp : Function.support stdMollifier ⊆ Set.Icc (-1) 1 :=
    support_stdMollifier ▸ Set.Ioo_subset_Icc_self
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ by_contra fun h ↦ hv (hsupp h),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  exact intervalIntegral_stdMollifier

/-- Half-interval integral $\int_{-1}^{0} \eta(v)\,\mathrm{d}v = \frac{1}{2}$. -/
theorem intervalIntegral_stdMollifier_left_half :
    ∫ v in (-1 : ℝ)..0, stdMollifier v = 1 / 2 := by
  have hcont : Continuous stdMollifier := contDiff_stdMollifier.continuous
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable (-1 : ℝ) 0) (hcont.intervalIntegrable (0 : ℝ) 1)
  have hsymm : ∫ v in (0 : ℝ)..1, stdMollifier v = ∫ v in (-1 : ℝ)..0, stdMollifier v := by
    simpa [stdMollifier_neg] using
      (intervalIntegral.integral_comp_neg stdMollifier (a := (-1 : ℝ)) (b := 0)).symm
  rw [intervalIntegral_stdMollifier, hsymm] at hsplit; linarith

/-- Right half-interval integral $\int_{0}^{1} \eta(v)\,\mathrm{d}v = \frac{1}{2}$. -/
theorem intervalIntegral_stdMollifier_right_half :
    ∫ v in (0 : ℝ)..1, stdMollifier v = 1 / 2 := by
  have hcont : Continuous stdMollifier := contDiff_stdMollifier.continuous
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable (-1 : ℝ) 0) (hcont.intervalIntegrable (0 : ℝ) 1)
  rw [intervalIntegral_stdMollifier_left_half, intervalIntegral_stdMollifier] at hsplit; linarith
end BumpMollifier

/-! ### Section 2: Total Circulation Vanishing Condition -/

section CirculationCondition
/-- Periodized 2D Vlasov vorticity
$\nabla \times \mathbf{u}(x, v) = \partial_v g(v) - \partial_{xx} \phi(x)$ associated with a
periodized velocity component $g(v)$ and electrostatic potential $\phi(x)$. -/
def periodizedVorticity (g φ : ℝ → ℝ) (x v : ℝ) : ℝ := deriv g v - deriv (deriv φ) x

/-- Unfolding identity for `periodizedVorticity`. -/
theorem periodizedVorticity_def (g φ : ℝ → ℝ) :
    periodizedVorticity g φ = fun x v ↦ deriv g v - deriv (deriv φ) x := rfl

@[simp, grind =] theorem periodizedVorticity_apply (g φ : ℝ → ℝ) (x v : ℝ) :
    periodizedVorticity g φ x v = deriv g v - deriv (deriv φ) x := rfl

/-- Total circulation integral over $[0, L_x] \times [-L_v, L_v]$ for a $C^2$ $L_x$-periodic
potential $\phi$ and velocity $g$ with continuous derivative $h$:
$\int_0^{L_x}\int_{-L_v}^{L_v} (\partial_v g(v) - \partial_{xx}\phi(x))\,\mathrm{d}v\,\mathrm{d}x
= L_x \int_{-L_v}^{L_v} h(v)\,\mathrm{d}v$. -/
theorem integral_periodizedVorticity {Lx Lv : ℝ}
    {g h φ : ℝ → ℝ} (hh : Continuous h) (hg : ∀ v, HasDerivAt g (h v) v)
    (hφ_per : Function.Periodic φ Lx) (hφ_c2 : ContDiff ℝ 2 φ) :
    ∫ x in 0..Lx, ∫ v in (-Lv)..Lv, periodizedVorticity g φ x v =
      Lx * ∫ v in (-Lv)..Lv, h v := by
  have hderiv_g : deriv g = h := funext fun v ↦ (hg v).deriv
  have hφ'_c1 : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) φ from hφ_c2)).2.2
  have hφ'_diff : Differentiable ℝ (deriv φ) := hφ'_c1.differentiable one_ne_zero
  have hφ''_cont : Continuous (deriv (deriv φ)) := hφ'_c1.continuous_deriv le_rfl
  have hφ'_per : Function.Periodic (deriv φ) Lx := fun x ↦ by
    have hshift : (fun y ↦ φ (y + Lx)) = φ := funext hφ_per
    rw [← deriv_comp_add_const, hshift]
  have hint_φ'' : ∫ x in 0..Lx, deriv (deriv φ) x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (hφ'_diff x).hasDerivAt)
      (hφ''_cont.intervalIntegrable 0 Lx)]
    have hL : deriv φ Lx = deriv φ 0 := by simpa only [zero_add] using hφ'_per 0
    rw [hL, sub_self]
  have hinner : ∀ x, ∫ v in (-Lv)..Lv, periodizedVorticity g φ x v =
      (∫ v in (-Lv)..Lv, h v) - (Lv - -Lv) * deriv (deriv φ) x := fun x ↦ by
    simp only [periodizedVorticity_apply, hderiv_g]
    rw [intervalIntegral.integral_sub (hh.intervalIntegrable (-Lv) Lv)
      (continuous_const.intervalIntegrable (-Lv) Lv), intervalIntegral.integral_const, smul_eq_mul]
  simp_rw [hinner]
  rw [intervalIntegral.integral_sub (f := fun _ ↦ ∫ v in (-Lv)..Lv, h v)
    (g := fun x ↦ (Lv - -Lv) * deriv (deriv φ) x) (continuous_const.intervalIntegrable 0 Lx)
    ((continuous_const.mul hφ''_cont).intervalIntegrable 0 Lx),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    hint_φ'', mul_zero, sub_zero, sub_zero]

/-- Vanishing of the integral $\int_{-L_v}^{L_v} h(v)\,\mathrm{d}v = 0$ is equivalent to the
velocity boundary condition $g(L_v) = g(-L_v)$. -/
theorem integral_eq_zero_iff_boundary {Lv : ℝ} {g h : ℝ → ℝ}
    (hh : Continuous h) (hg : ∀ v, HasDerivAt g (h v) v) :
    ∫ v in (-Lv)..Lv, h v = 0 ↔ g Lv = g (-Lv) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hg v)
    (hh.intervalIntegrable (-Lv) Lv), sub_eq_zero]

/-- Total circulation vanishing condition: for $L_x > 0$ and a
$C^2$ $L_x$-periodic potential $\phi$, the total circulation vanishes if and only if
$\int_{-L_v}^{L_v} h(v)\,\mathrm{d}v = 0$. -/
theorem totalCirculation_eq_zero_iff {Lx Lv : ℝ} (hLx : 0 < Lx)
    {g h φ : ℝ → ℝ} (hh : Continuous h) (hg : ∀ v, HasDerivAt g (h v) v)
    (hφ_per : Function.Periodic φ Lx) (hφ_c2 : ContDiff ℝ 2 φ) :
    (∫ x in 0..Lx, ∫ v in (-Lv)..Lv, periodizedVorticity g φ x v = 0) ↔
      ∫ v in (-Lv)..Lv, h v = 0 := by
  rw [integral_periodizedVorticity hh hg hφ_per hφ_c2, mul_eq_zero, or_iff_right hLx.ne']

/-- Total circulation vanishes if and only if $g(L_v) = g(-L_v)$. -/
theorem totalCirculation_eq_zero_iff_boundary {Lx Lv : ℝ} (hLx : 0 < Lx)
    {g h φ : ℝ → ℝ} (hh : Continuous h) (hg : ∀ v, HasDerivAt g (h v) v)
    (hφ_per : Function.Periodic φ Lx) (hφ_c2 : ContDiff ℝ 2 φ) :
    (∫ x in 0..Lx, ∫ v in (-Lv)..Lv, periodizedVorticity g φ x v = 0) ↔ g Lv = g (-Lv) :=
  (totalCirculation_eq_zero_iff hLx hh hg hφ_per hφ_c2).trans (integral_eq_zero_iff_boundary hh hg)
end CirculationCondition

/-! ### Section 3: Unscaled Profile, Discrepancy 2, and Smooth Periodic Extension -/

section PeriodicVelocityConstruction
/-- Unscaled velocity-derivative profile
$\sigma(v) = 1 - \frac{L_v}{a^2} \eta\left(\frac{|v| - L_v}{a}\right)$ from eq. (8). -/
def unscaledSigma (Lv a v : ℝ) : ℝ := 1 - (Lv / a ^ 2) * stdMollifier ((|v| - Lv) / a)

/-- Unfolding identity for `unscaledSigma`. -/
theorem unscaledSigma_def (Lv a : ℝ) :
    unscaledSigma Lv a = fun v ↦ 1 - (Lv / a ^ 2) * stdMollifier ((|v| - Lv) / a) := rfl

@[simp, grind =] theorem unscaledSigma_apply (Lv a v : ℝ) :
    unscaledSigma Lv a v = 1 - (Lv / a ^ 2) * stdMollifier ((|v| - Lv) / a) := rfl

/-- Evenness $\sigma(-v) = \sigma(v)$ of `unscaledSigma`. -/
theorem unscaledSigma_neg (Lv a v : ℝ) :
    unscaledSigma Lv a (-v) = unscaledSigma Lv a v := by simp [unscaledSigma_apply]

/-- On the active interior velocity strip $\Omega_{v^*} = [-(L_v - a), L_v - a]$ ($a > 0$),
$\sigma(v) = 1$. -/
theorem unscaledSigma_eq_one_of_mem_Icc {Lv a v : ℝ} (ha : 0 < a)
    (hv : v ∈ Set.Icc (-(Lv - a)) (Lv - a)) : unscaledSigma Lv a v = 1 := by
  have hle : |v| ≤ Lv - a := abs_le.mpr hv
  have harg : 1 ≤ |(|v| - Lv) / a| := by
    rw [abs_div, abs_of_pos ha, one_le_div ha]
    exact le_trans (by linarith) (neg_le_abs (|v| - Lv))
  rw [unscaledSigma_apply, stdMollifier_of_one_le_abs harg, mul_zero, sub_zero]

/-- Upper bound $\sigma(v) \le 1$ whenever $0 \le L_v$. -/
theorem unscaledSigma_le_one {Lv a : ℝ} (hLv : 0 ≤ Lv) (v : ℝ) : unscaledSigma Lv a v ≤ 1 := by
  have hnonneg : 0 ≤ (Lv / a ^ 2) * stdMollifier ((|v| - Lv) / a) :=
    mul_nonneg (div_nonneg hLv (sq_nonneg a)) (stdMollifier_nonneg _)
  rw [unscaledSigma_apply]; linarith

/-- Continuity of `unscaledSigma Lv a` for $a \ne 0$. -/
theorem continuous_unscaledSigma (Lv a : ℝ) : Continuous (unscaledSigma Lv a) := by
  rw [unscaledSigma_def]
  exact continuous_const.sub (continuous_const.mul
    (contDiff_stdMollifier.continuous.comp ((continuous_abs.sub continuous_const).div_const a)))

private lemma intervalIntegral_stdMollifier_shifted {Lv a : ℝ} (ha : 0 < a) (haLv : a < Lv) :
    ∫ v in (-Lv)..Lv, stdMollifier ((|v| - Lv) / a) = a := by
  have hcont_abs : Continuous fun v : ℝ ↦ stdMollifier ((|v| - Lv) / a) :=
    contDiff_stdMollifier.continuous.comp ((continuous_abs.sub continuous_const).div_const a)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont_abs.intervalIntegrable (-Lv) 0) (hcont_abs.intervalIntegrable 0 Lv)
  have hpos_half : ∫ v in (0 : ℝ)..Lv, stdMollifier ((|v| - Lv) / a) = a / 2 := by
    have hcongr : ∫ v in (0 : ℝ)..Lv, stdMollifier ((|v| - Lv) / a) =
        ∫ v in (0 : ℝ)..Lv, stdMollifier ((v - Lv) / a) := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le (ha.trans haLv).le] at hv; rw [abs_of_nonneg hv.1]
    have hsub : ∫ v in (0 : ℝ)..Lv, stdMollifier ((v - Lv) / a) =
        a * ∫ u in (-Lv / a)..0, stdMollifier u := by
      have h := intervalIntegral.integral_comp_div_add stdMollifier ha.ne' (-Lv / a)
        (a := (0 : ℝ)) (b := Lv)
      have hfn : (fun v ↦ stdMollifier (v / a + -Lv / a)) =
          fun v ↦ stdMollifier ((v - Lv) / a) := by ext v; ring_nf
      rw [hfn, show (0 : ℝ) / a + -Lv / a = -Lv / a by ring,
        show Lv / a + -Lv / a = 0 by ring] at h
      simpa [smul_eq_mul] using h
    have hcontη := contDiff_stdMollifier.continuous
    have hsplitη := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcontη.intervalIntegrable (-Lv / a) (-1 : ℝ)) (hcontη.intervalIntegrable (-1 : ℝ) 0)
    have hzero_tail : ∫ u in (-Lv / a)..(-1 : ℝ), stdMollifier u = 0 := by
      have hlt : -Lv / a < -1 := by rw [div_lt_iff₀ ha]; linarith
      have hcongr' : ∫ u in (-Lv / a)..(-1 : ℝ), stdMollifier u =
          ∫ _ in (-Lv / a)..(-1 : ℝ), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le hlt.le] at hu
        exact stdMollifier_of_one_le_abs (le_trans (by linarith [hu.2]) (neg_le_abs u))
      rw [hcongr', intervalIntegral.integral_zero]
    rw [hzero_tail, zero_add, intervalIntegral_stdMollifier_left_half] at hsplitη
    rw [hcongr, hsub, ← hsplitη]; ring
  have hneg_half : ∫ v in (-Lv)..0, stdMollifier ((|v| - Lv) / a) = a / 2 := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun v ↦ stdMollifier ((|v| - Lv) / a)) (a := (0 : ℝ)) (b := Lv)
    simp only [abs_neg, neg_zero] at hcomp; exact hcomp.symm.trans hpos_half
  rw [← hsplit, hneg_half, hpos_half]; ring

/-- Exact integral of the unscaled profile $\sigma$ over $[-L_v, L_v]$ ($0 < a < L_v$):
$\int_{-L_v}^{L_v} \sigma(v)\,\mathrm{d}v = L_v \left(2 - \frac{1}{a}\right)$. -/
theorem intervalIntegral_unscaledSigma {Lv a : ℝ} (ha : 0 < a) (haLv : a < Lv) :
    ∫ v in (-Lv)..Lv, unscaledSigma Lv a v = Lv * (2 - 1 / a) := by
  have hcont : Continuous fun v ↦ (Lv / a ^ 2) * stdMollifier ((|v| - Lv) / a) :=
    continuous_const.mul
      (contDiff_stdMollifier.continuous.comp ((continuous_abs.sub continuous_const).div_const a))
  simp_rw [unscaledSigma_apply]
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable (-Lv) Lv)
    (hcont.intervalIntegrable (-Lv) Lv), intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral_stdMollifier_shifted ha haLv]
  field_simp [ha.ne']; ring

/-- Literal unnormalized-shift rescaling formula (eq. (11)) from
the paper, subtracting the domain integral $\int_{-L_v}^{L_v}\sigma(w)\,\mathrm{d}w$ rather than
the domain average $\frac{1}{2L_v}\int_{-L_v}^{L_v}\sigma(w)\,\mathrm{d}w$. -/
def paperRescaledHeaviside (Lv a v : ℝ) : ℝ :=
  (unscaledSigma Lv a v - ∫ w in (-Lv)..Lv, unscaledSigma Lv a w) /
    (1 - ∫ w in (-Lv)..Lv, unscaledSigma Lv a w)

/-- Unfolding identity for `paperRescaledHeaviside`. -/
theorem paperRescaledHeaviside_def (Lv a : ℝ) : paperRescaledHeaviside Lv a = fun v ↦
    (unscaledSigma Lv a v - ∫ w in (-Lv)..Lv, unscaledSigma Lv a w) /
      (1 - ∫ w in (-Lv)..Lv, unscaledSigma Lv a w) := rfl

@[simp, grind =] theorem paperRescaledHeaviside_apply (Lv a v : ℝ) :
    paperRescaledHeaviside Lv a v =
      (unscaledSigma Lv a v - ∫ w in (-Lv)..Lv, unscaledSigma Lv a w) /
        (1 - ∫ w in (-Lv)..Lv, unscaledSigma Lv a w) := rfl

/-- Discrepancy 2 counterexample: for the paper's Landau damping parameters $L_v = 4\pi$ and
$a = 0.1\,L_v$, the denominator $1 - \int_{-L_v}^{L_v}\sigma$ is nonzero and the literal
unnormalized-shift formula (`paperRescaledHeaviside`) has nonzero circulation integral, violating
`\label{eq:h_circ_condition}`. -/
theorem integral_paperRescaledHeaviside_ne_zero_landau :
    1 - ∫ w in (-(4 * Real.pi))..(4 * Real.pi),
        unscaledSigma (4 * Real.pi) (0.1 * (4 * Real.pi)) w ≠ 0 ∧
      ∫ v in (-(4 * Real.pi))..(4 * Real.pi),
        paperRescaledHeaviside (4 * Real.pi) (0.1 * (4 * Real.pi)) v ≠ 0 := by
  let Lv : ℝ := 4 * Real.pi
  let a : ℝ := 0.1 * (4 * Real.pi)
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have ha : 0 < a := by dsimp only [a]; positivity
  have haLv : a < Lv := by dsimp only [a, Lv]; linarith
  have hC : ∫ w in (-Lv)..Lv, unscaledSigma Lv a w = 8 * Real.pi - 10 := by
    rw [intervalIntegral_unscaledSigma ha haLv]; dsimp only [Lv, a]; field_simp; ring
  have hden : 1 - ∫ w in (-Lv)..Lv, unscaledSigma Lv a w ≠ 0 := by rw [hC]; linarith
  have hint_num : ∫ v in (-Lv)..Lv, (unscaledSigma Lv a v - (8 * Real.pi - 10)) =
      (8 * Real.pi - 10) * (1 - 8 * Real.pi) := by
    rw [intervalIntegral.integral_sub ((continuous_unscaledSigma Lv a).intervalIntegrable (-Lv) Lv)
      (continuous_const.intervalIntegrable (-Lv) Lv), hC, intervalIntegral.integral_const,
      smul_eq_mul]
    dsimp only [Lv]; ring
  refine ⟨hden, ?_⟩
  have hcongr : ∫ v in (-Lv)..Lv, paperRescaledHeaviside Lv a v =
      (∫ v in (-Lv)..Lv, (unscaledSigma Lv a v - (8 * Real.pi - 10))) /
        (1 - (8 * Real.pi - 10)) := by
    simp_rw [paperRescaledHeaviside_apply, hC, div_eq_mul_inv, intervalIntegral.integral_mul_const]
  rw [hcongr, hint_num]
  exact div_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)

/-- Repaired mean-subtracted rescaled smooth Heaviside function $h(v)$ on $[-L_v, L_v]$,
subtracting the domain average $\bar{\sigma} = \frac{1}{2L_v}\int_{-L_v}^{L_v}\sigma(w)\,
\mathrm{d}w$ before normalizing the maximum value on $\Omega_{v^*}$ to $1$. -/
def rescaledHeaviside (Lv a v : ℝ) : ℝ :=
  (unscaledSigma Lv a v - (1 / (2 * Lv)) * ∫ w in (-Lv)..Lv, unscaledSigma Lv a w) /
    (1 - (1 / (2 * Lv)) * ∫ w in (-Lv)..Lv, unscaledSigma Lv a w)

/-- Unfolding identity for `rescaledHeaviside`. -/
theorem rescaledHeaviside_def (Lv a : ℝ) : rescaledHeaviside Lv a = fun v ↦
    (unscaledSigma Lv a v - (1 / (2 * Lv)) * ∫ w in (-Lv)..Lv, unscaledSigma Lv a w) /
      (1 - (1 / (2 * Lv)) * ∫ w in (-Lv)..Lv, unscaledSigma Lv a w) := rfl

@[simp, grind =] theorem rescaledHeaviside_apply (Lv a v : ℝ) :
    rescaledHeaviside Lv a v =
      (unscaledSigma Lv a v - (1 / (2 * Lv)) * ∫ w in (-Lv)..Lv, unscaledSigma Lv a w) /
        (1 - (1 / (2 * Lv)) * ∫ w in (-Lv)..Lv, unscaledSigma Lv a w) := rfl

/-- Explicit closed form $h(v) = 1 - \frac{2L_v}{a}\eta\left(\frac{|v| - L_v}{a}\right)$ for
$0 < a < L_v$. -/
theorem rescaledHeaviside_eq {Lv a : ℝ} (ha : 0 < a) (haLv : a < Lv) (v : ℝ) :
    rescaledHeaviside Lv a v = 1 - (2 * Lv / a) * stdMollifier ((|v| - Lv) / a) := by
  have hLv : 0 < Lv := ha.trans haLv
  rw [rescaledHeaviside_apply, intervalIntegral_unscaledSigma ha haLv, unscaledSigma_apply]
  field_simp [ha.ne', hLv.ne']; ring

/-- On $\Omega_{v^*} = [-(L_v - a), L_v - a]$ ($0 < a < L_v$), `rescaledHeaviside Lv a v = 1`. -/
theorem rescaledHeaviside_eq_one_of_mem_Icc {Lv a v : ℝ} (ha : 0 < a) (haLv : a < Lv)
    (hv : v ∈ Set.Icc (-(Lv - a)) (Lv - a)) : rescaledHeaviside Lv a v = 1 := by
  have hle : |v| ≤ Lv - a := abs_le.mpr hv
  have harg : 1 ≤ |(|v| - Lv) / a| := by
    rw [abs_div, abs_of_pos ha, one_le_div ha]
    exact le_trans (by linarith) (neg_le_abs (|v| - Lv))
  rw [rescaledHeaviside_eq ha haLv, stdMollifier_of_one_le_abs harg, mul_zero, sub_zero]

/-- Exact vanishing circulation $\int_{-L_v}^{L_v} h(v)\,\mathrm{d}v = 0$ for the repaired
mean-subtracted `rescaledHeaviside` ($0 < a < L_v$). -/
theorem intervalIntegral_rescaledHeaviside {Lv a : ℝ} (ha : 0 < a) (haLv : a < Lv) :
    ∫ v in (-Lv)..Lv, rescaledHeaviside Lv a v = 0 := by
  have hcongr : ∫ v in (-Lv)..Lv, rescaledHeaviside Lv a v =
      ∫ v in (-Lv)..Lv, (1 - (2 * Lv / a) * stdMollifier ((|v| - Lv) / a)) :=
    intervalIntegral.integral_congr fun v _ ↦ rescaledHeaviside_eq ha haLv v
  have hcont : Continuous fun v ↦ (2 * Lv / a) * stdMollifier ((|v| - Lv) / a) :=
    continuous_const.mul
      (contDiff_stdMollifier.continuous.comp ((continuous_abs.sub continuous_const).div_const a))
  rw [hcongr, intervalIntegral.integral_sub (continuous_const.intervalIntegrable (-Lv) Lv)
    (hcont.intervalIntegrable (-Lv) Lv), intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral_stdMollifier_shifted ha haLv]
  field_simp [ha.ne']; ring

/-- Smooth $2L_v$-periodic extension of the repaired rescaled Heaviside function via the locally
finite lattice sum $1 - \frac{2L_v}{a} \sum_{k \in \mathbb{Z}} \eta\left(\frac{v - (2k + 1)L_v}{a}
\right)$. -/
def periodicHeaviside (Lv a v : ℝ) : ℝ :=
  1 - (2 * Lv / a) * ∑' k : ℤ, stdMollifier ((v - (2 * (k : ℝ) + 1) * Lv) / a)

/-- Unfolding identity for `periodicHeaviside`. -/
theorem periodicHeaviside_def (Lv a : ℝ) : periodicHeaviside Lv a = fun v ↦
    1 - (2 * Lv / a) * ∑' k : ℤ, stdMollifier ((v - (2 * (k : ℝ) + 1) * Lv) / a) := rfl

@[simp, grind =] theorem periodicHeaviside_apply (Lv a v : ℝ) : periodicHeaviside Lv a v =
    1 - (2 * Lv / a) * ∑' k : ℤ, stdMollifier ((v - (2 * (k : ℝ) + 1) * Lv) / a) := rfl

/-- Exact $2L_v$-periodicity of `periodicHeaviside Lv a` on $\mathbb{R}$. -/
theorem periodicHeaviside_periodic (Lv a : ℝ) :
    Function.Periodic (periodicHeaviside Lv a) (2 * Lv) := fun v ↦ by
  simp only [periodicHeaviside_apply]; congr 2
  let e : ℤ ≃ ℤ := ⟨fun k ↦ k + 1, fun k ↦ k - 1, fun _ ↦ by ring, fun _ ↦ by ring⟩
  rw [← e.tsum_eq (fun k : ℤ ↦ stdMollifier ((v + 2 * Lv - (2 * (k : ℝ) + 1) * Lv) / a))]
  refine tsum_congr fun k ↦ ?_; dsimp only [e, Equiv.coe_fn_mk]; push_cast; ring_nf

/-- Evenness of `periodicHeaviside Lv a` on $\mathbb{R}$. -/
theorem periodicHeaviside_neg (Lv a v : ℝ) :
    periodicHeaviside Lv a (-v) = periodicHeaviside Lv a v := by
  simp only [periodicHeaviside_apply]; congr 2
  let e : ℤ ≃ ℤ := ⟨fun k ↦ -k - 1, fun k ↦ -k - 1, fun _ ↦ by ring, fun _ ↦ by ring⟩
  rw [← e.tsum_eq (fun k : ℤ ↦ stdMollifier ((-v - (2 * (k : ℝ) + 1) * Lv) / a))]
  refine tsum_congr fun k ↦ ?_; dsimp only [e, Equiv.coe_fn_mk]
  rw [← stdMollifier_neg]; push_cast; ring_nf

private lemma abs_sub_lattice_ge_two_Lv {Lv : ℝ} (hLv : 0 < Lv) {k₁ k₂ : ℤ} (hne : k₁ ≠ k₂) :
    2 * Lv ≤ |(2 * (k₁ : ℝ) + 1) * Lv - (2 * (k₂ : ℝ) + 1) * Lv| := by
  have h1 : (1 : ℝ) ≤ |((k₁ - k₂ : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
  have heq : (2 * (k₁ : ℝ) + 1) * Lv - (2 * (k₂ : ℝ) + 1) * Lv =
      2 * ((k₁ - k₂ : ℤ) : ℝ) * Lv := by push_cast; ring
  rw [heq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hLv]; nlinarith

private lemma periodicHeaviside_eq_single_on_ball {Lv a : ℝ} (ha : 0 < a) (haLv : a < Lv)
    (v₀ : ℝ) : ∃ k₀ : ℤ, ∀ v ∈ Metric.ball v₀ (Lv - a), periodicHeaviside Lv a v =
      1 - (2 * Lv / a) * stdMollifier ((v - (2 * (k₀ : ℝ) + 1) * Lv) / a) := by
  by_cases hex : ∃ k₀ : ℤ, ∃ v₁ ∈ Metric.ball v₀ (Lv - a), |v₁ - (2 * (k₀ : ℝ) + 1) * Lv| < a
  · rcases hex with ⟨k₀, v₁, hv₁, hlt₁⟩
    refine ⟨k₀, fun v hv ↦ ?_⟩
    rw [periodicHeaviside_apply]; congr 2
    refine tsum_eq_single k₀ fun k hk ↦ ?_
    apply stdMollifier_of_one_le_abs; rw [abs_div, abs_of_pos ha, one_le_div ha]
    have hlat := abs_sub_lattice_ge_two_Lv (ha.trans haLv) hk
    rw [abs_sub_comm] at hlat
    have hv₁' : |v₁ - v₀| < Lv - a := by simpa [Real.dist_eq] using hv₁
    have hv' : |v - v₀| < Lv - a := by simpa [Real.dist_eq] using hv
    have htri : |(2 * (k₀ : ℝ) + 1) * Lv - (2 * (k : ℝ) + 1) * Lv| ≤
        |v₁ - (2 * (k₀ : ℝ) + 1) * Lv| + |v₁ - v₀| + |v - v₀| + |v - (2 * (k : ℝ) + 1) * Lv| := by
      have h1 := abs_sub_le ((2 * (k₀ : ℝ) + 1) * Lv) v₁ ((2 * (k : ℝ) + 1) * Lv)
      have h2 := abs_sub_le v₁ v₀ v
      have h3 := abs_sub_le v₁ v ((2 * (k : ℝ) + 1) * Lv)
      rw [abs_sub_comm ((2 * (k₀ : ℝ) + 1) * Lv) v₁] at h1; rw [abs_sub_comm v₀ v] at h2; linarith
    linarith
  · push Not at hex; refine ⟨0, fun v hv ↦ ?_⟩
    have hzero : ∀ k : ℤ, stdMollifier ((v - (2 * (k : ℝ) + 1) * Lv) / a) = 0 := fun k ↦ by
      apply stdMollifier_of_one_le_abs; rw [abs_div, abs_of_pos ha, one_le_div ha]; exact hex k v hv
    rw [periodicHeaviside_apply, tsum_congr hzero, tsum_zero, mul_zero, sub_zero,
      hzero 0, mul_zero, sub_zero]

/-- Smoothness (`C^∞`) of `periodicHeaviside Lv a` on $\mathbb{R}$ when $0 < a < L_v$. -/
theorem contDiff_periodicHeaviside {Lv a : ℝ} (ha : 0 < a) (haLv : a < Lv) :
    ContDiff ℝ ∞ (periodicHeaviside Lv a) := by
  rw [contDiff_iff_contDiffAt]; intro v₀
  obtain ⟨k₀, hk₀⟩ := periodicHeaviside_eq_single_on_ball ha haLv v₀
  have hsmooth : ContDiff ℝ ∞
      (fun v : ℝ ↦ 1 - (2 * Lv / a) * stdMollifier ((v - (2 * (k₀ : ℝ) + 1) * Lv) / a)) :=
    contDiff_const.sub (contDiff_const.mul
      (contDiff_stdMollifier.comp ((contDiff_id.sub contDiff_const).div_const a)))
  refine hsmooth.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds v₀ (sub_pos.mpr haLv)] with v hv
  exact hk₀ v hv

/-- On $[-L_v, L_v]$, `periodicHeaviside Lv a` agrees identically with `rescaledHeaviside Lv a`
whenever $0 < a < L_v$. -/
theorem periodicHeaviside_eq_rescaledHeaviside_of_mem_Icc {Lv a v : ℝ} (ha : 0 < a) (haLv : a < Lv)
    (hv : v ∈ Set.Icc (-Lv) Lv) : periodicHeaviside Lv a v = rescaledHeaviside Lv a v := by
  rw [periodicHeaviside_apply, rescaledHeaviside_eq ha haLv]; congr 2
  rcases le_total 0 v with hv0 | hv0
  · have hsum : ∑' k : ℤ, stdMollifier ((v - (2 * (k : ℝ) + 1) * Lv) / a) =
        stdMollifier ((v - (2 * ((0 : ℤ) : ℝ) + 1) * Lv) / a) := by
      refine tsum_eq_single 0 fun k hk ↦ ?_
      apply stdMollifier_of_one_le_abs; rw [abs_div, abs_of_pos ha, one_le_div ha]
      rcases lt_or_gt_of_ne hk with hneg | hpos
      · have hkR : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        have h1 : 2 * (k : ℝ) + 1 ≤ -1 := by linarith
        exact le_trans (by nlinarith [haLv, hv0] : a ≤ v - (2 * (k : ℝ) + 1) * Lv) (le_abs_self _)
      · have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hpos
        have h1 : 3 ≤ 2 * (k : ℝ) + 1 := by linarith
        exact le_trans (by nlinarith [haLv, hv.2] : a ≤ (2 * (k : ℝ) + 1) * Lv - v)
          (by rw [abs_sub_comm]; exact le_abs_self _)
    simpa [abs_of_nonneg hv0] using hsum
  · have hsum : ∑' k : ℤ, stdMollifier ((v - (2 * (k : ℝ) + 1) * Lv) / a) =
        stdMollifier ((v - (2 * ((-1 : ℤ) : ℝ) + 1) * Lv) / a) := by
      refine tsum_eq_single (-1) fun k hk ↦ ?_
      apply stdMollifier_of_one_le_abs; rw [abs_div, abs_of_pos ha, one_le_div ha]
      rcases lt_or_gt_of_ne hk with hneg | hpos
      · have hkR : (k : ℝ) ≤ -2 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        have h1 : 2 * (k : ℝ) + 1 ≤ -3 := by linarith
        exact le_trans (by nlinarith [haLv, hv.1] : a ≤ v - (2 * (k : ℝ) + 1) * Lv) (le_abs_self _)
      · have hkR : (0 : ℝ) ≤ k := by exact_mod_cast Int.le_of_lt_add_one (by omega)
        have h1 : 1 ≤ 2 * (k : ℝ) + 1 := by linarith
        exact le_trans (by nlinarith [haLv, hv0] : a ≤ (2 * (k : ℝ) + 1) * Lv - v)
          (by rw [abs_sub_comm]; exact le_abs_self _)
    rw [hsum, abs_of_nonpos hv0, ← stdMollifier_neg]; congr 1; push_cast; ring

/-- On $\Omega_{v^*} = [-(L_v - a), L_v - a]$ ($0 < a < L_v$), `periodicHeaviside Lv a v = 1`. -/
theorem periodicHeaviside_eq_one_of_mem_Icc {Lv a v : ℝ} (ha : 0 < a) (haLv : a < Lv)
    (hv : v ∈ Set.Icc (-(Lv - a)) (Lv - a)) : periodicHeaviside Lv a v = 1 := by
  have hv_box : v ∈ Set.Icc (-Lv) Lv := ⟨by linarith [hv.1, ha], by linarith [hv.2, ha]⟩
  rw [periodicHeaviside_eq_rescaledHeaviside_of_mem_Icc ha haLv hv_box,
    rescaledHeaviside_eq_one_of_mem_Icc ha haLv hv]

/-- Exact vanishing integral $\int_{-L_v}^{L_v} h_{\mathrm{per}}(v)\,\mathrm{d}v = 0$
($0 < a < L_v$). -/
theorem intervalIntegral_periodicHeaviside {Lv a : ℝ} (ha : 0 < a) (haLv : a < Lv) :
    ∫ v in (-Lv)..Lv, periodicHeaviside Lv a v = 0 := by
  have hcongr : ∫ v in (-Lv)..Lv, periodicHeaviside Lv a v =
      ∫ v in (-Lv)..Lv, rescaledHeaviside Lv a v := by
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [Set.uIcc_of_le (by linarith [ha.trans haLv])] at hv
    exact periodicHeaviside_eq_rescaledHeaviside_of_mem_Icc ha haLv hv
  rw [hcongr, intervalIntegral_rescaledHeaviside ha haLv]

/-- Smooth $2L_v$-periodic velocity extension $g(v) = \int_0^v h_{\mathrm{per}}(w)\,\mathrm{d}w$
agreeing with $g(v) = v$ on $\Omega_{v^*} = [-(L_v - a), L_v - a]$. -/
def periodizedVelocity (Lv a v : ℝ) : ℝ := ∫ w in (0 : ℝ)..v, periodicHeaviside Lv a w

/-- Unfolding identity for `periodizedVelocity`. -/
theorem periodizedVelocity_def (Lv a : ℝ) :
    periodizedVelocity Lv a = fun v ↦ ∫ w in (0 : ℝ)..v, periodicHeaviside Lv a w := rfl

@[simp, grind =] theorem periodizedVelocity_apply (Lv a v : ℝ) :
    periodizedVelocity Lv a v = ∫ w in (0 : ℝ)..v, periodicHeaviside Lv a w := rfl

/-- Exact derivative `HasDerivAt (periodizedVelocity Lv a) (periodicHeaviside Lv a v) v` for
$0 < a < L_v$. -/
theorem hasDerivAt_periodizedVelocity {Lv a : ℝ} (ha : 0 < a) (haLv : a < Lv) (v : ℝ) :
    HasDerivAt (periodizedVelocity Lv a) (periodicHeaviside Lv a v) v := by
  have hcont : Continuous (periodicHeaviside Lv a) :=
    (contDiff_periodicHeaviside ha haLv).continuous
  rw [periodizedVelocity_def]
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 v) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

/-- Derivative identity `deriv (periodizedVelocity Lv a) = periodicHeaviside Lv a` for
$0 < a < L_v$. -/
theorem deriv_periodizedVelocity {Lv a : ℝ} (ha : 0 < a) (haLv : a < Lv) :
    deriv (periodizedVelocity Lv a) = periodicHeaviside Lv a :=
  funext fun v ↦ (hasDerivAt_periodizedVelocity ha haLv v).deriv

/-- Smoothness (`C^∞`) of `periodizedVelocity Lv a` on $\mathbb{R}$ when $0 < a < L_v$. -/
theorem contDiff_periodizedVelocity {Lv a : ℝ} (ha : 0 < a) (haLv : a < Lv) :
    ContDiff ℝ ∞ (periodizedVelocity Lv a) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun v ↦ (hasDerivAt_periodizedVelocity ha haLv v).differentiableAt, ?_⟩
  rw [deriv_periodizedVelocity ha haLv]
  exact contDiff_periodicHeaviside ha haLv

/-- Exact $2L_v$-periodicity of `periodizedVelocity Lv a` on $\mathbb{R}$ when $0 < a < L_v$. -/
theorem periodizedVelocity_periodic {Lv a : ℝ} (ha : 0 < a) (haLv : a < Lv) :
    Function.Periodic (periodizedVelocity Lv a) (2 * Lv) := fun v ↦ by
  have hcont : Continuous (periodicHeaviside Lv a) :=
    (contDiff_periodicHeaviside ha haLv).continuous
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 v) (hcont.intervalIntegrable v (v + 2 * Lv))
  have hper_int : ∫ w in v..(v + 2 * Lv), periodicHeaviside Lv a w =
      ∫ w in (-Lv)..(-Lv + 2 * Lv), periodicHeaviside Lv a w :=
    (periodicHeaviside_periodic Lv a).intervalIntegral_add_eq v (-Lv)
  have hzero : ∫ w in (-Lv)..(-Lv + 2 * Lv), periodicHeaviside Lv a w = 0 := by
    rw [show -Lv + 2 * Lv = Lv by ring, intervalIntegral_periodicHeaviside ha haLv]
  rw [periodizedVelocity_apply, periodizedVelocity_apply, ← hadd, hper_int, hzero, add_zero]

/-- Oddness $g(-v) = -g(v)$ of `periodizedVelocity Lv a` ($0 < a < L_v$). -/
theorem periodizedVelocity_neg {Lv a : ℝ} (ha : 0 < a) (haLv : a < Lv) (v : ℝ) :
    periodizedVelocity Lv a (-v) = -periodizedVelocity Lv a v := by
  have hcont : Continuous (periodicHeaviside Lv a) :=
    (contDiff_periodicHeaviside ha haLv).continuous
  have hcomp := intervalIntegral.integral_comp_neg (periodicHeaviside Lv a) (a := (0 : ℝ)) (b := v)
  simp only [periodicHeaviside_neg, neg_zero] at hcomp
  rw [periodizedVelocity_apply, periodizedVelocity_apply, hcomp, intervalIntegral.integral_symm]

/-- Boundary vanishing $g(L_v) = 0$ of `periodizedVelocity Lv a` ($0 < a < L_v$). -/
theorem periodizedVelocity_at_pos_bdry {Lv a : ℝ} (ha : 0 < a) (haLv : a < Lv) :
    periodizedVelocity Lv a Lv = 0 := by
  have hper : periodizedVelocity Lv a (-Lv + 2 * Lv) = periodizedVelocity Lv a (-Lv) :=
    periodizedVelocity_periodic ha haLv (-Lv)
  rw [show -Lv + 2 * Lv = Lv by ring, periodizedVelocity_neg ha haLv Lv] at hper
  linarith

/-- Boundary vanishing $g(-L_v) = 0$ of `periodizedVelocity Lv a` ($0 < a < L_v$). -/
theorem periodizedVelocity_at_neg_bdry {Lv a : ℝ} (ha : 0 < a) (haLv : a < Lv) :
    periodizedVelocity Lv a (-Lv) = 0 := by
  rw [periodizedVelocity_neg ha haLv Lv, periodizedVelocity_at_pos_bdry ha haLv, neg_zero]

/-- Exact agreement $g(v) = v$ on the active strip $\Omega_{v^*} = [-(L_v - a), L_v - a]$
($0 < a < L_v$). -/
theorem periodizedVelocity_eq_id_of_mem_Icc {Lv a v : ℝ} (ha : 0 < a) (haLv : a < Lv)
    (hv : v ∈ Set.Icc (-(Lv - a)) (Lv - a)) : periodizedVelocity Lv a v = v := by
  rw [periodizedVelocity_apply]
  have hcongr : ∫ w in (0 : ℝ)..v, periodicHeaviside Lv a w = ∫ _ in (0 : ℝ)..v, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun w hw ↦ periodicHeaviside_eq_one_of_mem_Icc ha haLv ?_
    rw [Set.mem_uIcc] at hw
    rcases hw with ⟨hw0, hwv⟩ | ⟨hwv, hw0⟩
    · exact ⟨by linarith [hv.1, ha, haLv], le_trans hwv hv.2⟩
    · exact ⟨le_trans hv.1 hwv, by linarith [hv.2, ha, haLv]⟩
  rw [hcongr]; simp
end PeriodicVelocityConstruction

/-! ### Section 4: Advection Error Bounds and Exact Strip-Containment Theorem -/

section AdvectionError
/-- Repaired union-of-supports advection error bound (`LipschitzWith` version): for any
$K$-Lipschitz initial datum $f_0$ with support $R_0 = \mathrm{supp}(f_0)$, exact support
$R_t = \Phi^{-1}(R_0)$, and periodized support $\tilde{R}_t = X^{-1}(R_0)$, every phase-space
point $z \in \mathbb{R} \times \mathbb{R}$ satisfies
$|f_0(X(z)) - f_0(\Phi(z))| \le K \mathbf{1}_{R_t \cup \tilde{R}_t}(z) \|X(z) - \Phi(z)\|$. -/
theorem advection_error_le_union_support_of_lipschitz {f₀ : ℝ × ℝ → ℝ} {K : NNReal}
    (hf₀ : LipschitzWith K f₀) (X Φ : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    |f₀ (X z) - f₀ (Φ z)| ≤
      (K : ℝ) * Set.indicator (Φ ⁻¹' Function.support f₀ ∪ X ⁻¹' Function.support f₀)
        (fun w ↦ ‖X w - Φ w‖) z := by
  by_cases hz : z ∈ Φ ⁻¹' Function.support f₀ ∪ X ⁻¹' Function.support f₀
  · rw [Set.indicator_of_mem hz]
    simpa [Real.dist_eq, dist_eq_norm] using hf₀.dist_le_mul (X z) (Φ z)
  · rw [Set.indicator_of_notMem hz, mul_zero]
    simp [show f₀ (Φ z) = 0 from by_contra fun h ↦ hz (Or.inl h),
      show f₀ (X z) = 0 from by_contra fun h ↦ hz (Or.inr h)]

/-- Repaired union-of-supports advection error bound (bounded-gradient version): for any
differentiable $f_0 : \mathbb{R}^2 \to \mathbb{R}$ with $\|\nabla f_0(w)\| \le L$ everywhere,
every $z \in \mathbb{R} \times \mathbb{R}$ satisfies
$|f_0(X(z)) - f_0(\Phi(z))| \le L \mathbf{1}_{R_t \cup \tilde{R}_t}(z) \|X(z) - \Phi(z)\|$. -/
theorem advection_error_le_union_support_of_fderiv_le {f₀ : ℝ × ℝ → ℝ}
    (hf₀_diff : Differentiable ℝ f₀) {L : ℝ}
    (hf₀_bound : ∀ w, ‖fderiv ℝ f₀ w‖ ≤ L) (X Φ : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    |f₀ (X z) - f₀ (Φ z)| ≤
      L * Set.indicator (Φ ⁻¹' Function.support f₀ ∪ X ⁻¹' Function.support f₀)
        (fun w ↦ ‖X w - Φ w‖) z := by
  by_cases hz : z ∈ Φ ⁻¹' Function.support f₀ ∪ X ⁻¹' Function.support f₀
  · rw [Set.indicator_of_mem hz]
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ hf₀_diff w) (fun w _ ↦ hf₀_bound w) (Set.mem_univ (Φ z)) (Set.mem_univ (X z))
  · rw [Set.indicator_of_notMem hz, mul_zero]
    simp [show f₀ (Φ z) = 0 from by_contra fun h ↦ hz (Or.inl h),
      show f₀ (X z) = 0 from by_contra fun h ↦ hz (Or.inr h)]

/-- Exact zero pullback error under velocity periodization on $[0, T]$ (`0 ≤ T`): if
$u_{\mathrm{exact}}(t, z) = (v, \partial_x \phi(x, t))$ and
$u_{\mathrm{per}}(t, z) = (g(v), \partial_x \phi(x, t))$ agree on the strip
$S = \mathbb{R} \times [-v^*, v^*]$ ($v^* = L_v - a$), $\Phi_{\mathrm{back}}, X_{\mathrm{back}}$
are backward characteristic maps with inverse forward flows $\Phi_{\mathrm{fwd}}, X_{\mathrm{fwd}}$,
and all forward trajectories starting in $\mathrm{supp}(f_0)$ remain inside $[-v^*, v^*]$ for
$s \in [0, T]$, then $f_0(X_{\mathrm{back}}(t, z)) = f_0(\Phi_{\mathrm{back}}(t, z))$ for all
$t \in [0, T]$ and all $z \in \mathbb{R} \times \mathbb{R}$. -/
theorem periodized_pullback_eq_exact_of_support_subset_strip
    {Lv a T : ℝ} (ha : 0 < a) (haLv : a < Lv) (hT : 0 ≤ T)
    (φ : ℝ → ℝ → ℝ) (f₀ : ℝ × ℝ → ℝ) (Φ_back X_back Φ_fwd X_fwd : ℝ → ℝ × ℝ → ℝ × ℝ)
    (hΦ_back : IsBackwardCharMapOn (vlasovPhaseVelocity φ) (Set.Icc 0 T) Φ_back)
    (hX_back : IsBackwardCharMapOn
      (fun t z ↦ (periodizedVelocity Lv a z.2, deriv (fun y ↦ φ y t) z.1))
      (Set.Icc 0 T) X_back)
    (hΦ_fwd_ode : ∀ z₀,
      IsCharacteristicCurve2DOn (vlasovPhaseVelocity φ) (Set.Icc 0 T) 0 z₀ (fun s ↦ Φ_fwd s z₀))
    (hΦ_inv : ∀ t ∈ Set.Icc 0 T, ∀ w, Φ_fwd t (Φ_back t w) = w)
    (hX_inv : ∀ t ∈ Set.Icc 0 T, ∀ w, X_fwd t (X_back t w) = w)
    (hstrip : ∀ s ∈ Set.Icc 0 T, ∀ z₀ ∈ Function.support f₀,
      (Φ_fwd s z₀).2 ∈ Set.Icc (-(Lv - a)) (Lv - a)) :
    ∀ t ∈ Set.Icc 0 T, ∀ z : ℝ × ℝ, f₀ (X_back t z) = f₀ (Φ_back t z) := by
  intro t ht z
  let S : Set (ℝ × ℝ) := {w | w.2 ∈ Set.Icc (-(Lv - a)) (Lv - a)}
  let uPer : ℝ → ℝ × ℝ → ℝ × ℝ :=
    fun t w ↦ (periodizedVelocity Lv a w.2, deriv (fun y ↦ φ y t) w.1)
  have heq : ∀ s ∈ Set.Icc 0 T, ∀ w ∈ S, uPer s w = vlasovPhaseVelocity φ s w := fun s _ w hw ↦ by
    rw [vlasovPhaseVelocity_def]
    exact Prod.ext (periodizedVelocity_eq_id_of_mem_Icc ha haLv hw) rfl
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  by_cases hzΦ : Φ_back t z ∈ Function.support f₀
  · exact pullback_eq_of_velocity_eqOn_support hX_back hΦ_back heq (convex_Icc 0 T) h0 ht
      (Or.inl ⟨Φ_back t z, fun s ↦ Φ_fwd s (Φ_back t z), hΦ_fwd_ode (Φ_back t z),
        fun s hs ↦ hstrip s hs (Φ_back t z) hzΦ, hΦ_inv t ht z⟩)
  · have hzX : X_back t z ∉ Function.support f₀ := fun hzX_mem ↦ by
      let z₀' := X_back t z
      have hγ_exact := hΦ_fwd_ode z₀'
      have hγ_per : IsCharacteristicCurve2DOn uPer (Set.Icc 0 T) 0 z₀' (fun s ↦ Φ_fwd s z₀') := by
        rw [isCharacteristicCurve2DOn_iff] at hγ_exact ⊢
        refine ⟨hγ_exact.1, fun s hs ↦ ?_⟩
        rw [heq s hs (Φ_fwd s z₀') (hstrip s hs z₀' hzX_mem)]; exact hγ_exact.2 s hs
      have hXb := backwardCharMap_apply_characteristic2D hX_back hγ_per (convex_Icc 0 T) h0 ht
      have hΦb := backwardCharMap_apply_characteristic2D hΦ_back hγ_exact (convex_Icc 0 T) h0 ht
      have hz_eq : z = Φ_fwd t z₀' := by
        calc z = X_fwd t (X_back t z) := (hX_inv t ht z).symm
          _ = X_fwd t (X_back t (Φ_fwd t z₀')) := by rw [hXb]
          _ = Φ_fwd t z₀' := hX_inv t ht (Φ_fwd t z₀')
      exact hzΦ (by rw [hz_eq, hΦb]; exact hzX_mem)
    rw [Function.notMem_support.mp hzX, Function.notMem_support.mp hzΦ]

private def counterBump (p : ℝ × ℝ) : ℝ :=
  (stdMollifier 0 * stdMollifier (3 / 4 : ℝ))⁻¹ * stdMollifier p.1 * stdMollifier ((p.2 - 1) / 2)

private def counterVelIntegral (v : ℝ) : ℝ := ∫ s in (0 : ℝ)..v, periodizedVelocity 4 1 s

private def counterXFlow (t : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (w.1 - (2 / 5 : ℝ) * (counterVelIntegral w.2 - counterVelIntegral (w.2 - (5 / 2 : ℝ) * t)),
    w.2 - (5 / 2 : ℝ) * t)

private def counterPhiFlow (t : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (w.1 - w.2 * t + (5 / 4 : ℝ) * t ^ 2, w.2 - (5 / 2 : ℝ) * t)

private lemma hasDerivAt_counterVelIntegral (v : ℝ) :
    HasDerivAt counterVelIntegral (periodizedVelocity 4 1 v) v := by
  have hc :=
    (contDiff_periodizedVelocity (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 4)).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 v)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private lemma contDiff_counterVelIntegral : ContDiff ℝ ∞ counterVelIntegral := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun v ↦ (hasDerivAt_counterVelIntegral v).differentiableAt, ?_⟩
  rw [show deriv counterVelIntegral = periodizedVelocity 4 1 from
    funext fun v ↦ (hasDerivAt_counterVelIntegral v).deriv]
  exact contDiff_periodizedVelocity (by norm_num) (by norm_num)

private lemma counterBump_support :
    Function.support counterBump = Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 3 := by
  have hc₀ : 0 < (stdMollifier 0 * stdMollifier (3 / 4 : ℝ))⁻¹ :=
    inv_pos.mpr (mul_pos (stdMollifier_pos_of_abs_lt_one (by norm_num))
      (stdMollifier_pos_of_abs_lt_one (by norm_num)))
  ext ⟨x, v⟩
  simp only [Function.mem_support, ne_eq, counterBump, mul_eq_zero, hc₀.ne', false_or,
    Set.mem_prod, Set.mem_Ioo]
  refine ⟨fun h ↦ ?_, fun ⟨hx, hv⟩ ↦ ?_⟩
  · have hx : x ∈ Function.support stdMollifier := fun hx0 ↦ h (Or.inl hx0)
    have hv : (v - 1) / 2 ∈ Function.support stdMollifier := fun hv0 ↦ h (Or.inr hv0)
    rw [support_stdMollifier, Set.mem_Ioo] at hx hv; exact ⟨hx, by linarith, by linarith⟩
  · have hx' : stdMollifier x ≠ 0 := (support_stdMollifier ▸ hx : x ∈ Function.support stdMollifier)
    have hv' : stdMollifier ((v - 1) / 2) ≠ 0 := by
      rw [← Function.mem_support, support_stdMollifier]; exact ⟨by linarith, by linarith⟩
    exact fun h ↦ h.elim hx' hv'

private lemma integral_id_eq (a b : ℝ) : ∫ s in a..b, s = (b ^ 2 - a ^ 2) / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ s ^ 2 / 2)
    (f' := fun s : ℝ ↦ s) (fun s _ ↦ ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring))
    (continuous_id.intervalIntegrable a b)
  linarith

private lemma counterVelIntegral_five_sub :
    counterVelIntegral 5 - counterVelIntegral (5 / 2) = 11 / 8 := by
  have ha : (0 : ℝ) < 1 := by norm_num
  have haLv : (1 : ℝ) < 4 := by norm_num
  have hg_cont : Continuous (periodizedVelocity 4 1) :=
    (contDiff_periodizedVelocity ha haLv).continuous
  have hsymm : ∫ s in (3 : ℝ)..5, periodizedVelocity 4 1 s = 0 := by
    have hshift : ∫ s in (3 : ℝ)..5, periodizedVelocity 4 1 s =
        ∫ u in (-1 : ℝ)..1, periodizedVelocity 4 1 (4 + u) := by
      have h := intervalIntegral.integral_comp_add_left (periodizedVelocity 4 1) (4 : ℝ)
        (a := (-1 : ℝ)) (b := 1)
      rw [show (4 : ℝ) + -1 = 3 by norm_num, show (4 : ℝ) + 1 = 5 by norm_num] at h; exact h.symm
    have hodd : ∀ u : ℝ, periodizedVelocity 4 1 (4 + u) = -periodizedVelocity 4 1 (4 - u) :=
      fun u ↦ by
        have hper : periodizedVelocity 4 1 (4 + u) = periodizedVelocity 4 1 (u - 4) := by
          simpa [show (u - 4) + 2 * 4 = 4 + u by ring] using
            periodizedVelocity_periodic ha haLv (u - 4)
        rw [hper, show u - 4 = -(4 - u) by ring, periodizedVelocity_neg ha haLv]
    have hneg : ∫ u in (-1 : ℝ)..1, periodizedVelocity 4 1 (4 + u) =
        -∫ u in (-1 : ℝ)..1, periodizedVelocity 4 1 (4 + u) := by
      calc ∫ u in (-1 : ℝ)..1, periodizedVelocity 4 1 (4 + u)
            = ∫ u in (-1 : ℝ)..1, (-periodizedVelocity 4 1 (4 - u)) :=
              intervalIntegral.integral_congr fun u _ ↦ hodd u
        _ = -∫ u in (-1 : ℝ)..1, periodizedVelocity 4 1 (4 + (-u)) := by
              rw [intervalIntegral.integral_neg]; simp only [sub_eq_add_neg]
        _ = -∫ u in (-1 : ℝ)..1, periodizedVelocity 4 1 (4 + u) := by
              rw [intervalIntegral.integral_comp_neg (fun u ↦ periodizedVelocity 4 1 (4 + u))
                (a := (-1 : ℝ)) (b := 1)]; norm_num
    linarith
  have hint1 : counterVelIntegral 5 - counterVelIntegral (5 / 2) =
      ∫ s in (5 / 2 : ℝ)..5, periodizedVelocity 4 1 s := by
    rw [counterVelIntegral, counterVelIntegral, sub_eq_iff_eq_add, add_comm]
    exact (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable 0 (5 / 2)) (hg_cont.intervalIntegrable (5 / 2) 5)).symm
  have hint2 : ∫ s in (5 / 2 : ℝ)..5, periodizedVelocity 4 1 s =
      (∫ s in (5 / 2 : ℝ)..3, periodizedVelocity 4 1 s) +
        ∫ s in (3 : ℝ)..5, periodizedVelocity 4 1 s :=
    (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable (5 / 2) 3) (hg_cont.intervalIntegrable 3 5)).symm
  have hint3 : ∫ s in (5 / 2 : ℝ)..3, periodizedVelocity 4 1 s = ∫ s in (5 / 2 : ℝ)..3, s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hs
    exact periodizedVelocity_eq_id_of_mem_Icc ha haLv ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [hint1, hint2, hint3, integral_id_eq, hsymm]; norm_num

private lemma isBackwardCharMapOn_counterXFlow :
    IsBackwardCharMapOn (fun _ w ↦ (periodizedVelocity 4 1 w.2, (5 / 2 : ℝ)))
      Set.univ counterXFlow := by
  have hX_cd : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ counterXFlow p.1 p.2) :=
    (contDiff_snd.fst.sub (contDiff_const.mul
      ((contDiff_counterVelIntegral.comp contDiff_snd.snd).sub
        (contDiff_counterVelIntegral.comp
          (contDiff_snd.snd.sub (contDiff_const.mul contDiff_fst)))))).prodMk
      (contDiff_snd.snd.sub (contDiff_const.mul contDiff_fst))
  rw [isBackwardCharMapOn_iff, isScalarAdvectionOn_iff, isScalarAdvectionOn_iff]
  refine ⟨⟨fun w ↦ by simp [counterXFlow],
      fun t _ w ↦ ⟨(hX_cd.contDiffAt.differentiableAt (by simp)).fst, ?_⟩⟩,
    ⟨fun w ↦ by simp [counterXFlow],
      fun t _ w ↦ ⟨(hX_cd.contDiffAt.differentiableAt (by simp)).snd, ?_⟩⟩⟩
  · have h1 : HasDerivAt (fun s ↦ w.2 - (5 / 2 : ℝ) * s) (-(5 / 2 : ℝ)) t := by
      simpa using ((hasDerivAt_id' t).const_mul (5 / 2 : ℝ)).const_sub w.2
    have hdt : HasDerivAt (fun s ↦ (counterXFlow s w).1)
        (-periodizedVelocity 4 1 (w.2 - (5 / 2 : ℝ) * t)) t :=
      ((hasDerivAt_const t w.1).sub (((hasDerivAt_const t (counterVelIntegral w.2)).sub
        ((hasDerivAt_counterVelIntegral _).comp t h1)).const_mul (2 / 5 : ℝ))).congr_deriv (by ring)
    have hdx : HasDerivAt (fun x ↦ (counterXFlow t (x, w.2)).1) 1 w.1 :=
      (hasDerivAt_id' w.1).sub_const
        ((2 / 5 : ℝ) * (counterVelIntegral w.2 - counterVelIntegral (w.2 - (5 / 2 : ℝ) * t)))
    have h2 : HasDerivAt (fun v ↦ counterVelIntegral (v - (5 / 2 : ℝ) * t))
        (periodizedVelocity 4 1 (w.2 - (5 / 2 : ℝ) * t)) w.2 := by
      simpa [Function.comp_def] using
        (hasDerivAt_counterVelIntegral (w.2 - (5 / 2 : ℝ) * t)).comp w.2
          ((hasDerivAt_id' w.2).sub_const ((5 / 2 : ℝ) * t))
    have hdv : HasDerivAt (fun v ↦ (counterXFlow t (w.1, v)).1)
        (-(2 / 5 : ℝ) * (periodizedVelocity 4 1 w.2 -
          periodizedVelocity 4 1 (w.2 - (5 / 2 : ℝ) * t))) w.2 :=
      ((hasDerivAt_const w.2 w.1).sub (((hasDerivAt_counterVelIntegral w.2).sub h2).const_mul
        (2 / 5 : ℝ))).congr_deriv (by ring)
    simp only [phaseDot_def, phaseGrad_fst, phaseGrad_snd, hdt.deriv, hdx.deriv, hdv.deriv]; ring
  · have hdt : HasDerivAt (fun s ↦ (counterXFlow s w).2) (-(5 / 2 : ℝ)) t := by
      simpa [counterXFlow] using ((hasDerivAt_id' t).const_mul (5 / 2 : ℝ)).const_sub w.2
    have hdx : HasDerivAt (fun x ↦ (counterXFlow t (x, w.2)).2) 0 w.1 :=
      hasDerivAt_const w.1 (w.2 - (5 / 2 : ℝ) * t)
    have hdv : HasDerivAt (fun v ↦ (counterXFlow t (w.1, v)).2) 1 w.2 :=
      (hasDerivAt_id' w.2).sub_const ((5 / 2 : ℝ) * t)
    simp only [phaseDot_def, phaseGrad_fst, phaseGrad_snd, hdt.deriv, hdx.deriv, hdv.deriv]; ring

private lemma isBackwardCharMapOn_counterPhiFlow :
    IsBackwardCharMapOn (fun _ w ↦ (w.2, (5 / 2 : ℝ))) Set.univ counterPhiFlow := by
  have hΦ_cd : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ counterPhiFlow p.1 p.2) :=
    ((contDiff_snd.fst.sub (contDiff_snd.snd.mul contDiff_fst)).add
      (contDiff_const.mul (contDiff_fst.pow 2))).prodMk
      (contDiff_snd.snd.sub (contDiff_const.mul contDiff_fst))
  rw [isBackwardCharMapOn_iff, isScalarAdvectionOn_iff, isScalarAdvectionOn_iff]
  refine ⟨⟨fun w ↦ by simp [counterPhiFlow],
      fun t _ w ↦ ⟨(hΦ_cd.contDiffAt.differentiableAt (by simp)).fst, ?_⟩⟩,
    ⟨fun w ↦ by simp [counterPhiFlow],
      fun t _ w ↦ ⟨(hΦ_cd.contDiffAt.differentiableAt (by simp)).snd, ?_⟩⟩⟩
  · have hdt : HasDerivAt (fun s ↦ (counterPhiFlow s w).1) (-w.2 + (5 / 2 : ℝ) * t) t :=
      (((hasDerivAt_const t w.1).sub ((hasDerivAt_id' t).const_mul w.2)).add
        ((hasDerivAt_pow 2 t).const_mul (5 / 4 : ℝ))).congr_deriv (by ring)
    have hdx : HasDerivAt (fun x ↦ (counterPhiFlow t (x, w.2)).1) 1 w.1 :=
      ((hasDerivAt_id' w.1).sub_const (w.2 * t)).add_const ((5 / 4 : ℝ) * t ^ 2)
    have hdv : HasDerivAt (fun v ↦ (counterPhiFlow t (w.1, v)).1) (-t) w.2 :=
      (((hasDerivAt_const w.2 w.1).sub ((hasDerivAt_id' w.2).mul_const t)).add_const
        ((5 / 4 : ℝ) * t ^ 2)).congr_deriv (by ring)
    simp only [phaseDot_def, phaseGrad_fst, phaseGrad_snd, hdt.deriv, hdx.deriv, hdv.deriv]; ring
  · have hdt : HasDerivAt (fun s ↦ (counterPhiFlow s w).2) (-(5 / 2 : ℝ)) t := by
      simpa [counterPhiFlow] using ((hasDerivAt_id' t).const_mul (5 / 2 : ℝ)).const_sub w.2
    have hdx : HasDerivAt (fun x ↦ (counterPhiFlow t (x, w.2)).2) 0 w.1 :=
      hasDerivAt_const w.1 (w.2 - (5 / 2 : ℝ) * t)
    have hdv : HasDerivAt (fun v ↦ (counterPhiFlow t (w.1, v)).2) 1 w.2 :=
      (hasDerivAt_id' w.2).sub_const ((5 / 2 : ℝ) * t)
    simp only [phaseDot_def, phaseGrad_fst, phaseGrad_snd, hdt.deriv, hdx.deriv, hdv.deriv]; ring

private lemma counterFlows_det (w : ℝ × ℝ) :
    jacobianDet2D (counterXFlow 1) w = 1 ∧ jacobianDet2D (counterPhiFlow 1) w = 1 := by
  have hX1 : DifferentiableAt ℝ (counterXFlow 1) w :=
    (isBackwardCharMapOn_counterXFlow.differentiableAt trivial w).comp w
      ((differentiableAt_const (1 : ℝ)).prodMk differentiableAt_id)
  have hΦ1 : DifferentiableAt ℝ (counterPhiFlow 1) w :=
    (isBackwardCharMapOn_counterPhiFlow.differentiableAt trivial w).comp w
      ((differentiableAt_const (1 : ℝ)).prodMk differentiableAt_id)
  refine ⟨?_, ?_⟩
  · rw [jacobianDet2D_eq_deriv hX1]; dsimp only [counterXFlow]
    rw [((hasDerivAt_id' w.1).sub_const _).deriv,
      ((hasDerivAt_id' w.2).sub_const ((5 / 2 : ℝ) * 1)).deriv,
      (hasDerivAt_const w.1 (w.2 - (5 / 2 : ℝ) * 1)).deriv]; ring
  · rw [jacobianDet2D_eq_deriv hΦ1]; dsimp only [counterPhiFlow]
    rw [(((hasDerivAt_id' w.1).sub_const (w.2 * 1)).add_const ((5 / 4 : ℝ) * 1 ^ 2)).deriv,
      ((hasDerivAt_id' w.2).sub_const ((5 / 2 : ℝ) * 1)).deriv,
      (hasDerivAt_const w.1 (w.2 - (5 / 2 : ℝ) * 1)).deriv]; ring

/-- Discrepancy 3 counterexample: for $L_v = 4$, $a = 1$ ($v^* = 3$), explicit smooth
compactly-supported $f_0 \ge 0$ supported inside $\Omega_{v^*}$ with global gradient bound $L > 0$,
and explicit smooth volume-preserving backward characteristic maps $X, \Phi$ at $t = 1$ of the
divergence-free fields $(g(v), 5/2)$ and $(v, 5/2)$ when $R_t = \Phi^{-1}(\mathrm{supp}(f_0))$
exits $\Omega_{v^*}$:
1. $R_t$ both intersects and exits the computational strip $\Omega_{v^*} = \mathbb{R} \times
   [-v^*, v^*]$;
2. On the strip intersection $R_t \cap \Omega_{v^*}$, $X$ and $\Phi$ agree identically, so
   $\sup_{w \in R_t \cap \Omega_{v^*}} \|X w - \Phi w\| = 0$;
3. At the explicit point $z = (11/20, 5) \in \tilde{R}_t \setminus R_t$,
   $|f_0(X z) - f_0(\Phi z)| = 1$ strictly exceeds both the pointwise one-sided bound
   $L\,\mathbf{1}_{R_t}(z)\|X z - \Phi z\| = 0$ and the computational-strip supremum bound
   $L \sup_{w \in R_t \cap \Omega_{v^*}} \|X w - \Phi w\| = 0$, as well as
   $C \|\nabla f_0(\Phi z)(X z - \Phi z)\| = 0$ for every $C \in \mathbb{R}$. -/
theorem advection_error_gt_one_side_support_bound :
    ∃ (f₀ : ℝ × ℝ → ℝ) (uPer uExact : ℝ → ℝ × ℝ → ℝ × ℝ)
      (X_flow Φ_flow : ℝ → ℝ × ℝ → ℝ × ℝ) (L : ℝ) (z : ℝ × ℝ),
      ContDiff ℝ ∞ f₀ ∧ (∀ w, 0 ≤ f₀ w) ∧ HasCompactSupport f₀ ∧ 0 < L ∧
      (∀ w, ‖fderiv ℝ f₀ w‖ ≤ L) ∧
      Function.support f₀ ⊆ (Set.univ : Set ℝ) ×ˢ Set.Icc (-3 : ℝ) 3 ∧
      (∀ t w, uPer t w = (periodizedVelocity 4 1 w.2, (5 / 2 : ℝ))) ∧
      (∀ t w, uExact t w = (w.2, (5 / 2 : ℝ))) ∧
      (∀ t w, phaseDiv (uPer t) w = 0 ∧ phaseDiv (uExact t) w = 0) ∧
      IsBackwardCharMapOn uPer Set.univ X_flow ∧ IsBackwardCharMapOn uExact Set.univ Φ_flow ∧
      (∀ w, jacobianDet2D (X_flow 1) w = 1 ∧ jacobianDet2D (Φ_flow 1) w = 1) ∧
      (Φ_flow 1 ⁻¹' Function.support f₀ ∩ (Set.univ ×ˢ Set.Icc (-3 : ℝ) 3)).Nonempty ∧
      (∃ w ∈ Φ_flow 1 ⁻¹' Function.support f₀, w.2 ∉ Set.Icc (-3 : ℝ) 3) ∧
      sSup ((fun w ↦ ‖X_flow 1 w - Φ_flow 1 w‖) ''
        (Φ_flow 1 ⁻¹' Function.support f₀ ∩ (Set.univ ×ˢ Set.Icc (-3 : ℝ) 3))) = 0 ∧
      z ∈ X_flow 1 ⁻¹' Function.support f₀ \ Φ_flow 1 ⁻¹' Function.support f₀ ∧
      f₀ (X_flow 1 z) = 1 ∧ f₀ (Φ_flow 1 z) = 0 ∧
      |f₀ (X_flow 1 z) - f₀ (Φ_flow 1 z)| >
        L * Set.indicator (Φ_flow 1 ⁻¹' Function.support f₀)
          (fun w ↦ ‖X_flow 1 w - Φ_flow 1 w‖) z ∧
      |f₀ (X_flow 1 z) - f₀ (Φ_flow 1 z)| >
        L * sSup ((fun w ↦ ‖X_flow 1 w - Φ_flow 1 w‖) ''
          (Φ_flow 1 ⁻¹' Function.support f₀ ∩ (Set.univ ×ˢ Set.Icc (-3 : ℝ) 3))) ∧
      (∀ C : ℝ, |f₀ (X_flow 1 z) - f₀ (Φ_flow 1 z)| >
        C * ‖fderiv ℝ f₀ (Φ_flow 1 z) (X_flow 1 z - Φ_flow 1 z)‖) := by
  have ha : (0 : ℝ) < 1 := by norm_num
  have haLv : (1 : ℝ) < 4 := by norm_num
  have hc₀_pos : 0 < (stdMollifier 0 * stdMollifier (3 / 4 : ℝ))⁻¹ :=
    inv_pos.mpr (mul_pos (stdMollifier_pos_of_abs_lt_one (by norm_num))
      (stdMollifier_pos_of_abs_lt_one (by norm_num)))
  have hf₀_cd : ContDiff ℝ ∞ counterBump :=
    (contDiff_const.mul (contDiff_stdMollifier.comp contDiff_fst)).mul
      (contDiff_stdMollifier.comp ((contDiff_snd.sub contDiff_const).div_const 2))
  have hK_compact : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 3) :=
    isCompact_Icc.prod isCompact_Icc
  have htsupp_sub : tsupport counterBump ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 3 := by
    rw [tsupport, counterBump_support]
    exact closure_minimal (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
      (isClosed_Icc.prod isClosed_Icc)
  have hfd_cont : Continuous (fderiv ℝ counterBump) := hf₀_cd.continuous_fderiv (by simp)
  obtain ⟨L₀, hL₀⟩ := hK_compact.exists_bound_of_continuousOn
    (fun w _ ↦ hfd_cont.norm.continuousWithinAt)
  let L : ℝ := max L₀ 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfd_bound : ∀ w, ‖fderiv ℝ counterBump w‖ ≤ L := fun w ↦ by
    by_cases hw : w ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 3
    · exact le_trans (by simpa using hL₀ w hw) (le_max_left L₀ 1)
    · have hev : counterBump =ᶠ[nhds w] fun _ ↦ (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hw (htsupp_sub h)
      have hfd0 : fderiv ℝ counterBump w = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
      rw [hfd0, norm_zero]; exact hL_pos.le
  let uPer : ℝ → ℝ × ℝ → ℝ × ℝ := fun _ w ↦ (periodizedVelocity 4 1 w.2, (5 / 2 : ℝ))
  let uExact : ℝ → ℝ × ℝ → ℝ × ℝ := fun _ w ↦ (w.2, (5 / 2 : ℝ))
  have hstrip_inter : (counterPhiFlow 1 ⁻¹' Function.support counterBump ∩
      (Set.univ ×ˢ Set.Icc (-3 : ℝ) 3)).Nonempty := by
    refine ⟨((29 / 20 : ℝ), (27 / 10 : ℝ)), ?_, ⟨trivial, by norm_num, by norm_num⟩⟩
    rw [Set.mem_preimage, counterBump_support, Set.mem_prod, Set.mem_Ioo, Set.mem_Ioo]
    dsimp only [counterPhiFlow]; constructor <;> constructor <;> norm_num
  have hX_eq_Φ_strip : ∀ w ∈ counterPhiFlow 1 ⁻¹' Function.support counterBump ∩
      (Set.univ ×ˢ Set.Icc (-3 : ℝ) 3), counterXFlow 1 w = counterPhiFlow 1 w := by
    rintro ⟨x, v⟩ ⟨hw_supp, -, hv_strip⟩
    rw [Set.mem_preimage, counterBump_support, Set.mem_prod, Set.mem_Ioo, Set.mem_Ioo] at hw_supp
    dsimp only [counterPhiFlow] at hw_supp
    have hg_cont := (contDiff_periodizedVelocity ha haLv).continuous
    have hG_diff : counterVelIntegral v - counterVelIntegral (v - 5 / 2) =
        (5 / 2 : ℝ) * v - 25 / 8 := by
      have hint : counterVelIntegral v - counterVelIntegral (v - 5 / 2) =
          ∫ s in (v - 5 / 2)..v, periodizedVelocity 4 1 s := by
        rw [counterVelIntegral, counterVelIntegral, sub_eq_iff_eq_add, add_comm]
        exact (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hg_cont.intervalIntegrable 0 (v - 5 / 2))
          (hg_cont.intervalIntegrable (v - 5 / 2) v)).symm
      have hcongr : ∫ s in (v - 5 / 2)..v, periodizedVelocity 4 1 s =
          ∫ s in (v - 5 / 2)..v, s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hs
        exact periodizedVelocity_eq_id_of_mem_Icc ha haLv
          ⟨by linarith [hs.1, hw_supp.2.1], by linarith [hs.2, hv_strip.2]⟩
      rw [hint, hcongr, integral_id_eq]; ring
    dsimp only [counterXFlow, counterPhiFlow]; ext <;> [linarith [hG_diff]; ring]
  have hsSup_zero : sSup ((fun w ↦ ‖counterXFlow 1 w - counterPhiFlow 1 w‖) ''
      (counterPhiFlow 1 ⁻¹' Function.support counterBump ∩
        (Set.univ ×ˢ Set.Icc (-3 : ℝ) 3))) = 0 := by
    have himg : ((fun w ↦ ‖counterXFlow 1 w - counterPhiFlow 1 w‖) ''
        (counterPhiFlow 1 ⁻¹' Function.support counterBump ∩
          (Set.univ ×ˢ Set.Icc (-3 : ℝ) 3))) = {0} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨w, hw, hy⟩ ↦ by rw [← hy, hX_eq_Φ_strip w hw, sub_self, norm_zero],
        fun hy ↦ by
          obtain ⟨w, hw⟩ := hstrip_inter
          exact ⟨w, hw, by rw [hy, hX_eq_Φ_strip w hw, sub_self, norm_zero]⟩⟩
    rw [himg, csSup_singleton]
  let z : ℝ × ℝ := (11 / 20, 5)
  have hz_X : counterXFlow 1 z = (0, 5 / 2) := by
    dsimp only [counterXFlow, z]; ext <;> [linarith [counterVelIntegral_five_sub]; norm_num]
  have hz_Φ : counterPhiFlow 1 z = (-16 / 5, 5 / 2) := by
    dsimp only [counterPhiFlow, z]; ext <;> norm_num
  have hf₀_X : counterBump (counterXFlow 1 z) = 1 := by
    rw [hz_X, counterBump, show ((5 / 2 : ℝ) - 1) / 2 = 3 / 4 by norm_num, mul_assoc]
    exact inv_mul_cancel₀ (mul_ne_zero (stdMollifier_pos_of_abs_lt_one (by norm_num)).ne'
      (stdMollifier_pos_of_abs_lt_one (by norm_num)).ne')
  have hf₀_Φ : counterBump (counterPhiFlow 1 z) = 0 := by
    rw [hz_Φ, counterBump, stdMollifier_of_one_le_abs (v := (-16 / 5 : ℝ)) (by norm_num),
      mul_zero, zero_mul]
  have hz_mem : z ∈ counterXFlow 1 ⁻¹' Function.support counterBump \
      counterPhiFlow 1 ⁻¹' Function.support counterBump :=
    ⟨by rw [Set.mem_preimage, Function.mem_support, hf₀_X]; norm_num,
     by rw [Set.mem_preimage, Function.mem_support, hf₀_Φ]; simp⟩
  have hfd_z : fderiv ℝ counterBump (counterPhiFlow 1 z) = 0 := by
    have hnot : counterPhiFlow 1 z ∉ tsupport counterBump := fun h ↦ by
      have hmem := htsupp_sub h; rw [hz_Φ, Set.mem_prod, Set.mem_Icc] at hmem; linarith [hmem.1.1]
    have hev : counterBump =ᶠ[nhds (counterPhiFlow 1 z)] fun _ ↦ (0 : ℝ) :=
      notMem_tsupport_iff_eventuallyEq.mp hnot
    rw [hev.fderiv_eq, fderiv_const_apply]
  refine ⟨counterBump, uPer, uExact, counterXFlow, counterPhiFlow, L, z, hf₀_cd,
    fun w ↦ mul_nonneg (mul_nonneg hc₀_pos.le (stdMollifier_nonneg _)) (stdMollifier_nonneg _),
    HasCompactSupport.of_support_subset_isCompact hK_compact (by
      rw [counterBump_support]
      exact Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self),
    hL_pos, hfd_bound, by
      rw [counterBump_support]; rintro ⟨x, v⟩ ⟨_, hv⟩
      exact ⟨trivial, by linarith [hv.1], by linarith [hv.2]⟩,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun t w ↦ by rw [phaseDiv_def, phaseDiv_def]; simp [uPer, uExact],
    isBackwardCharMapOn_counterXFlow, isBackwardCharMapOn_counterPhiFlow, counterFlows_det,
    hstrip_inter, ⟨(15 / 4, 5), by
      rw [Set.mem_preimage, counterBump_support, Set.mem_prod, Set.mem_Ioo, Set.mem_Ioo]
      dsimp only [counterPhiFlow]; constructor <;> constructor <;> norm_num, by norm_num⟩,
    hsSup_zero, hz_mem, hf₀_X, hf₀_Φ, ?_, ?_, ?_⟩
  · rw [hf₀_X, hf₀_Φ, Set.indicator_of_notMem hz_mem.2, sub_zero, abs_one, mul_zero]
    exact zero_lt_one
  · rw [hf₀_X, hf₀_Φ, hsSup_zero, sub_zero, abs_one, mul_zero]; exact zero_lt_one
  · intro C
    rw [hf₀_X, hf₀_Φ, hfd_z, zero_apply, norm_zero, mul_zero, sub_zero, abs_one]; exact zero_lt_one
end AdvectionError

/-! ### Section 5: Appendix A — Box Extension, Analytic Impossibility, and Eq. (38) -/

section AppendixA
/-- Generic discontinuous box vorticity extension
$B(v) = 1 - \frac{L_v}{L_v - v^*} \mathbf{1}_{|v| \in [v^*, L_v]}$ from Appendix A. -/
def boxVorticity (Lv vStar v : ℝ) : ℝ :=
  1 - (Lv / (Lv - vStar)) * Set.indicator {w : ℝ | |w| ∈ Set.Icc vStar Lv} 1 v

/-- Unfolding identity for `boxVorticity`. -/
theorem boxVorticity_def (Lv vStar : ℝ) : boxVorticity Lv vStar =
    fun v ↦ 1 - (Lv / (Lv - vStar)) * Set.indicator {w : ℝ | |w| ∈ Set.Icc vStar Lv} 1 v := rfl

@[simp, grind =] theorem boxVorticity_apply (Lv vStar v : ℝ) : boxVorticity Lv vStar v =
    1 - (Lv / (Lv - vStar)) * Set.indicator {w : ℝ | |w| ∈ Set.Icc vStar Lv} 1 v := rfl

/-- On the open strip $(-v^*, v^*)$, `boxVorticity Lv vStar v = 1`. -/
theorem boxVorticity_eq_one_of_mem_Ioo {Lv vStar v : ℝ} (hv : v ∈ Set.Ioo (-vStar) vStar) :
    boxVorticity Lv vStar v = 1 := by
  have hnot : v ∉ {w : ℝ | |w| ∈ Set.Icc vStar Lv} := fun h ↦ by
    have h1 : |v| < vStar := abs_lt.mpr hv; linarith [h.1]
  rw [boxVorticity_apply, Set.indicator_of_notMem hnot, mul_zero, sub_zero]

/-- Exact vanishing integral $\int_{-L_v}^{L_v} B(v)\,\mathrm{d}v = 0$ of the box vorticity
extension when $0 \le v^* < L_v$. -/
theorem intervalIntegral_boxVorticity {Lv vStar : ℝ} (hv0 : 0 ≤ vStar) (hvLv : vStar < Lv) :
    ∫ v in (-Lv)..Lv, boxVorticity Lv vStar v = 0 := by
  let S : Set ℝ := {w : ℝ | |w| ∈ Set.Icc vStar Lv}
  have hS_meas : MeasurableSet S := measurableSet_Icc.preimage continuous_abs.measurable
  have hint_ind : IntervalIntegrable (Set.indicator S (fun _ ↦ (1 : ℝ))) volume (-Lv) Lv :=
    (continuousOn_const.integrableOn_Icc.indicator hS_meas).intervalIntegrable
  have hint_box : ∀ {a b : ℝ}, -Lv ≤ a → a ≤ b → b ≤ Lv →
      IntervalIntegrable (boxVorticity Lv vStar) volume a b := fun {a b} ha hab hb ↦ by
    have hfull : IntervalIntegrable (boxVorticity Lv vStar) volume (-Lv) Lv := by
      rw [boxVorticity_def]
      exact (continuous_const.intervalIntegrable (-Lv) Lv).sub (hint_ind.const_mul _)
    refine hfull.mono_set ?_
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc ha hb
  have h1 : ∫ v in (-Lv)..(-vStar), boxVorticity Lv vStar v =
      (-vStar - (-Lv)) * (1 - Lv / (Lv - vStar)) := by
    have hcongr : ∫ v in (-Lv)..(-vStar), boxVorticity Lv vStar v =
        ∫ _ in (-Lv)..(-vStar), (1 - Lv / (Lv - vStar)) := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hv
      have hmem : v ∈ S := by
        change |v| ∈ Set.Icc vStar Lv; rw [abs_of_nonpos (by linarith [hv.2, hv0])]
        exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
      rw [boxVorticity_apply, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  have h2 : ∫ v in (-vStar)..vStar, boxVorticity Lv vStar v = 2 * vStar := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (fun v hv ↦ boxVorticity_eq_one_of_mem_Ioo hv),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_const, smul_eq_mul]; ring
  have h3 : ∫ v in vStar..Lv, boxVorticity Lv vStar v =
      (Lv - vStar) * (1 - Lv / (Lv - vStar)) := by
    have hcongr : ∫ v in vStar..Lv, boxVorticity Lv vStar v =
        ∫ _ in vStar..Lv, (1 - Lv / (Lv - vStar)) := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le hvLv.le] at hv
      have hmem : v ∈ S := by
        change |v| ∈ Set.Icc vStar Lv; rw [abs_of_nonneg (hv0.trans hv.1)]; exact hv
      rw [boxVorticity_apply, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  have hadd1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := -Lv) (b := -vStar) (c := vStar)
    (hint_box le_rfl (by linarith) (by linarith))
    (hint_box (by linarith) (by linarith) (by linarith))
  have hadd2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := -Lv) (b := vStar) (c := Lv)
    (hint_box le_rfl (by linarith) (by linarith)) (hint_box (by linarith) hvLv.le le_rfl)
  rw [← hadd2, ← hadd1, h1, h2, h3]
  have hden : Lv - vStar ≠ 0 := sub_ne_zero.mpr hvLv.ne'; field_simp [hden]; ring

/-- Real-analytic impossibility theorem (Appendix A, line 1005): for $0 < v^* < L_v$, no
real-analytic function $B$ on $(-L_v, L_v)$ can be identically $1$ on $(-v^*, v^*)$ while
having zero integral $\int_{-L_v}^{L_v} B(v)\,\mathrm{d}v = 0$. -/
theorem no_analyticOnNhd_periodic_vorticity_extension {Lv vStar : ℝ}
    (hv0 : 0 < vStar) (hvLv : vStar < Lv) :
    ¬ ∃ B : ℝ → ℝ, AnalyticOnNhd ℝ B (Set.Ioo (-Lv) Lv) ∧
      (∀ v ∈ Set.Ioo (-vStar) vStar, B v = 1) ∧ ∫ v in (-Lv)..Lv, B v = 0 := by
  rintro ⟨B, hB_ana, hB_one, hB_int⟩
  have heq : Set.EqOn B (fun _ ↦ (1 : ℝ)) (Set.Ioo (-Lv) Lv) :=
    hB_ana.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const isPreconnected_Ioo
      ⟨by linarith, by linarith⟩
      (((Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) hv0) hB_one).filter_mono
        nhdsWithin_le_nhds).frequently)
  have hval : ∫ v in (-Lv)..Lv, B v = 2 * Lv := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo heq, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith

/-- Corollary on the closed interval $[-L_v, L_v]$: no function analytic on $[-L_v, L_v]$ can
equal $1$ on $(-v^*, v^*)$ with zero mean over $[-L_v, L_v]$. -/
theorem no_analyticOnNhd_Icc_periodic_vorticity_extension {Lv vStar : ℝ}
    (hv0 : 0 < vStar) (hvLv : vStar < Lv) :
    ¬ ∃ B : ℝ → ℝ, AnalyticOnNhd ℝ B (Set.Icc (-Lv) Lv) ∧
      (∀ v ∈ Set.Ioo (-vStar) vStar, B v = 1) ∧ ∫ v in (-Lv)..Lv, B v = 0 := by
  rintro ⟨B, hB_ana, hB_one, hB_int⟩
  exact no_analyticOnNhd_periodic_vorticity_extension hv0 hvLv
    ⟨B, hB_ana.mono Set.Ioo_subset_Icc_self, hB_one, hB_int⟩

/-- Number of wasted grid points $N_a = \frac{a N}{a + v^*}$ in the boundary-layer extension. -/
def wastedGridPoints (N vStar a : ℝ) : ℝ := a * N / (a + vStar)

/-- Unfolding identity for `wastedGridPoints`. -/
theorem wastedGridPoints_def (N vStar : ℝ) :
    wastedGridPoints N vStar = fun a ↦ a * N / (a + vStar) := rfl

@[simp, grind =] theorem wastedGridPoints_apply (N vStar a : ℝ) :
    wastedGridPoints N vStar a = a * N / (a + vStar) := rfl

/-- Fourth-order Hermite cubic spatial truncation error model
$\mathcal{D}(N / (v^* + a)) = ((a + v^*) / N)^4$ from Appendix A. -/
def spatialTruncErrorModel (N vStar a : ℝ) : ℝ := ((a + vStar) / N) ^ 4

/-- Unfolding identity for `spatialTruncErrorModel`. -/
theorem spatialTruncErrorModel_def (N vStar : ℝ) :
    spatialTruncErrorModel N vStar = fun a ↦ ((a + vStar) / N) ^ 4 := rfl

@[simp, grind =] theorem spatialTruncErrorModel_apply (N vStar a : ℝ) :
    spatialTruncErrorModel N vStar a = ((a + vStar) / N) ^ 4 := rfl

/-- Boundary-layer mollifier extension error model
$\mathcal{C}(a, N) = (a + v^*) N_a^{-7/4} \exp(-\sqrt{N_a})$ from Appendix A. -/
def extensionErrorModel (N vStar a : ℝ) : ℝ :=
  (a + vStar) * (wastedGridPoints N vStar a) ^ (-(7 : ℝ) / 4) *
    Real.exp (-Real.sqrt (wastedGridPoints N vStar a))

/-- Unfolding identity for `extensionErrorModel`. -/
theorem extensionErrorModel_def (N vStar : ℝ) : extensionErrorModel N vStar = fun a ↦
    (a + vStar) * (wastedGridPoints N vStar a) ^ (-(7 : ℝ) / 4) *
      Real.exp (-Real.sqrt (wastedGridPoints N vStar a)) := rfl

@[simp, grind =] theorem extensionErrorModel_apply (N vStar a : ℝ) : extensionErrorModel N vStar a =
    (a + vStar) * (wastedGridPoints N vStar a) ^ (-(7 : ℝ) / 4) *
      Real.exp (-Real.sqrt (wastedGridPoints N vStar a)) := rfl

/-- Total boundary-layer numerical error model $\mathcal{E}(N, a) = \mathcal{D} + \mathcal{C}$
from Appendix A. -/
def totalExtensionErrorModel (N vStar a : ℝ) : ℝ :=
  spatialTruncErrorModel N vStar a + extensionErrorModel N vStar a

/-- Unfolding identity for `totalExtensionErrorModel`. -/
theorem totalExtensionErrorModel_def (N vStar : ℝ) : totalExtensionErrorModel N vStar =
    fun a ↦ spatialTruncErrorModel N vStar a + extensionErrorModel N vStar a := rfl

@[simp, grind =] theorem totalExtensionErrorModel_apply (N vStar a : ℝ) :
    totalExtensionErrorModel N vStar a =
      spatialTruncErrorModel N vStar a + extensionErrorModel N vStar a := rfl

/-- Computational efficiency $\frac{v^*}{a + v^*}$ of the periodic velocity extension. -/
def extensionEfficiency (vStar a : ℝ) : ℝ := vStar / (a + vStar)

/-- Unfolding identity for `extensionEfficiency`. -/
theorem extensionEfficiency_def (vStar : ℝ) :
    extensionEfficiency vStar = fun a ↦ vStar / (a + vStar) := rfl

@[simp, grind =] theorem extensionEfficiency_apply (vStar a : ℝ) :
    extensionEfficiency vStar a = vStar / (a + vStar) := rfl

/-- Exact optimality residual from eq. (38):
$\frac{4(a + v^*)^3}{N^4} - N_a^{-7/4}\exp(-\sqrt{N_a})\left(\frac{v^*}{4a}(2\sqrt{N_a} + 7)
- 1\right)$. -/
def extensionOptimalityResidual (N vStar a : ℝ) : ℝ :=
  4 * (a + vStar) ^ 3 / N ^ 4 - (wastedGridPoints N vStar a) ^ (-(7 : ℝ) / 4) *
    Real.exp (-Real.sqrt (wastedGridPoints N vStar a)) *
      ((vStar / (4 * a)) * (2 * Real.sqrt (wastedGridPoints N vStar a) + 7) - 1)

/-- Unfolding identity for `extensionOptimalityResidual`. -/
theorem extensionOptimalityResidual_def (N vStar : ℝ) :
    extensionOptimalityResidual N vStar = fun a ↦ 4 * (a + vStar) ^ 3 / N ^ 4 -
      (wastedGridPoints N vStar a) ^ (-(7 : ℝ) / 4) *
        Real.exp (-Real.sqrt (wastedGridPoints N vStar a)) *
          ((vStar / (4 * a)) * (2 * Real.sqrt (wastedGridPoints N vStar a) + 7) - 1) := rfl

@[simp, grind =] theorem extensionOptimalityResidual_apply (N vStar a : ℝ) :
    extensionOptimalityResidual N vStar a = 4 * (a + vStar) ^ 3 / N ^ 4 -
      (wastedGridPoints N vStar a) ^ (-(7 : ℝ) / 4) *
        Real.exp (-Real.sqrt (wastedGridPoints N vStar a)) *
          ((vStar / (4 * a)) * (2 * Real.sqrt (wastedGridPoints N vStar a) + 7) - 1) := rfl

private lemma wastedGridPoints_pos {N vStar a : ℝ} (hN : 0 < N) (hv : 0 < vStar) (ha : 0 < a) :
    0 < wastedGridPoints N vStar a := by rw [wastedGridPoints_apply]; positivity

private lemma hasDerivAt_wastedGridPoints {N vStar a : ℝ} (hv : 0 < vStar) (ha : 0 < a) :
    HasDerivAt (wastedGridPoints N vStar) (vStar * N / (a + vStar) ^ 2) a := by
  have hden : a + vStar ≠ 0 := (add_pos ha hv).ne'
  rw [wastedGridPoints_def]
  have hd := (((hasDerivAt_id a).mul_const N).div ((hasDerivAt_id a).add_const vStar) hden)
  refine hd.congr_deriv ?_
  simp only [id_eq, one_mul]; field_simp [hden]; ring

/-- Exact derivative identity $\frac{\mathrm{d}}{\mathrm{d}a} \mathcal{E}(N, a) =
\mathrm{extensionOptimalityResidual}(N, v^*, a)$ for $N, v^*, a > 0$. -/
theorem hasDerivAt_totalExtensionErrorModel {N vStar a : ℝ}
    (hN : 0 < N) (hv : 0 < vStar) (ha : 0 < a) :
    HasDerivAt (totalExtensionErrorModel N vStar) (extensionOptimalityResidual N vStar a) a := by
  have hden : 0 < a + vStar := add_pos ha hv
  have hNa_pos : 0 < wastedGridPoints N vStar a := wastedGridPoints_pos hN hv ha
  have hNa_deriv := hasDerivAt_wastedGridPoints (N := N) hv ha
  have hD_deriv : HasDerivAt (spatialTruncErrorModel N vStar) (4 * (a + vStar) ^ 3 / N ^ 4) a := by
    rw [spatialTruncErrorModel_def]
    refine ((((hasDerivAt_id' a).add_const vStar).div_const N).pow 4).congr_deriv ?_
    simp only [Nat.cast_ofNat, div_pow]; field_simp [hN.ne']
  have hp_deriv : HasDerivAt (fun x ↦ (wastedGridPoints N vStar x) ^ (-(7 : ℝ) / 4))
      ((vStar * N / (a + vStar) ^ 2) * (-(7 : ℝ) / 4) *
        ((wastedGridPoints N vStar a) ^ (-(7 : ℝ) / 4) / wastedGridPoints N vStar a)) a := by
    refine (hNa_deriv.rpow_const (p := -(7 : ℝ) / 4) (Or.inl hNa_pos.ne')).congr_deriv ?_
    rw [Real.rpow_sub hNa_pos, Real.rpow_one]
  have hsq_deriv : HasDerivAt (fun x ↦ Real.exp (-Real.sqrt (wastedGridPoints N vStar x)))
      (Real.exp (-Real.sqrt (wastedGridPoints N vStar a)) *
        (-((vStar * N / (a + vStar) ^ 2) / (2 * Real.sqrt (wastedGridPoints N vStar a))))) a :=
    (hNa_deriv.sqrt hNa_pos.ne').neg.exp
  have hC_deriv : HasDerivAt (extensionErrorModel N vStar)
      (-((wastedGridPoints N vStar a) ^ (-(7 : ℝ) / 4) *
        Real.exp (-Real.sqrt (wastedGridPoints N vStar a)) *
          ((vStar / (4 * a)) * (2 * Real.sqrt (wastedGridPoints N vStar a) + 7) - 1))) a := by
    have hprod := (((hasDerivAt_id' a).add_const vStar).mul (hp_deriv.mul hsq_deriv))
    have hfun : extensionErrorModel N vStar = (fun x ↦ x + vStar) *
        ((fun x ↦ (wastedGridPoints N vStar x) ^ (-(7 : ℝ) / 4)) *
          (fun x ↦ Real.exp (-Real.sqrt (wastedGridPoints N vStar x)))) := by
      ext x; rw [extensionErrorModel_apply]; dsimp [Pi.mul_apply]; ring
    rw [← hfun] at hprod; refine hprod.congr_deriv ?_
    set Na := wastedGridPoints N vStar a; set R := Real.sqrt Na
    set P := Na ^ (-(7 : ℝ) / 4); set E := Real.exp (-R)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr hNa_pos
    have hR_sq : R ^ 2 = Na := Real.sq_sqrt hNa_pos.le
    have hNa_val : Na = a * N / (a + vStar) := wastedGridPoints_apply N vStar a
    have hNa_prime_div_Na : (vStar * N / (a + vStar) ^ 2) / Na = vStar / (a * (a + vStar)) := by
      rw [hNa_val]; field_simp [hN.ne', ha.ne', hden.ne']
    have hNa_prime_div_R : (vStar * N / (a + vStar) ^ 2) / (2 * R) =
        R * vStar / (2 * a * (a + vStar)) := by
      have h1 : vStar * N / (a + vStar) ^ 2 = Na * vStar / (a * (a + vStar)) := by
        rw [hNa_val]; field_simp [ha.ne', hden.ne']
      rw [h1, ← hR_sq]; field_simp [hR_pos.ne', ha.ne', hden.ne']
    simp only [one_mul]
    calc P * E + (a + vStar) *
          ((vStar * N / (a + vStar) ^ 2 * (-(7 : ℝ) / 4) * (P / Na)) * E +
            P * (E * (-((vStar * N / (a + vStar) ^ 2) / (2 * R)))))
        = P * E + (a + vStar) *
            ((-(7 : ℝ) / 4) * ((vStar * N / (a + vStar) ^ 2) / Na) * (P * E) -
              ((vStar * N / (a + vStar) ^ 2) / (2 * R)) * (P * E)) := by ring
      _ = P * E + (a + vStar) *
            ((-(7 : ℝ) / 4) * (vStar / (a * (a + vStar))) * (P * E) -
              (R * vStar / (2 * a * (a + vStar))) * (P * E)) := by
          rw [hNa_prime_div_Na, hNa_prime_div_R]
      _ = -(P * E * ((vStar / (4 * a)) * (2 * R + 7) - 1)) := by
          field_simp [ha.ne', hden.ne']; ring
  rw [totalExtensionErrorModel_def]; refine (hD_deriv.add hC_deriv).congr_deriv ?_
  rw [extensionOptimalityResidual_apply]; ring

/-- Critical-point optimality condition (eq. (38)): any positive local minimum $a > 0$ of
`totalExtensionErrorModel N vStar` satisfies `extensionOptimalityResidual N vStar a = 0`. -/
theorem extensionOptimalityResidual_eq_zero_of_isLocalMin {N vStar a : ℝ}
    (hN : 0 < N) (hv : 0 < vStar) (ha : 0 < a)
    (hmin : IsLocalMin (totalExtensionErrorModel N vStar) a) :
    extensionOptimalityResidual N vStar a = 0 :=
  hmin.hasDerivAt_eq_zero (hasDerivAt_totalExtensionErrorModel hN hv ha)

private lemma continuousOn_totalExtensionErrorModel {N vStar : ℝ} (hN : 0 < N) (hv : 0 < vStar) :
    ContinuousOn (totalExtensionErrorModel N vStar) (Set.Ioi 0) :=
  fun _ ha ↦ (hasDerivAt_totalExtensionErrorModel hN hv ha).continuousAt.continuousWithinAt

/-- Divergence $\mathcal{E}(N, a) \to +\infty$ as $a \to 0^+$. -/
theorem tendsto_totalExtensionErrorModel_nhdsGT_zero {N vStar : ℝ}
    (hN : 0 < N) (hv : 0 < vStar) :
    Tendsto (totalExtensionErrorModel N vStar) (𝓝[>] 0) atTop := by
  have hNa_tend : Tendsto (wastedGridPoints N vStar) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : ContinuousAt (wastedGridPoints N vStar) 0 := by
        rw [wastedGridPoints_def]
        exact (continuousAt_id.mul continuousAt_const).div
          (continuousAt_id.add continuousAt_const) (by linarith)
      simpa [wastedGridPoints_apply] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha; exact wastedGridPoints_pos hN hv ha
  have hpow : Tendsto (fun a ↦ (wastedGridPoints N vStar a) ^ (-(7 : ℝ) / 4)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(7 : ℝ) / 4 < 0)).comp hNa_tend
  have hexp : Tendsto (fun a ↦ Real.exp (-Real.sqrt (wastedGridPoints N vStar a)))
      (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun a ↦ -Real.sqrt (wastedGridPoints N vStar a)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp
        (hNa_tend.mono_right nhdsWithin_le_nhds)).neg
    simpa [Function.comp_def, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp h1
  have hlin : Tendsto (fun a : ℝ ↦ a + vStar) (𝓝[>] 0) (𝓝 vStar) := by
    simpa [Pi.add_def] using
      (continuousAt_id.add (continuousAt_const (y := vStar))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)) (a := (0 : ℝ)))
  have hC : Tendsto (extensionErrorModel N vStar) (𝓝[>] 0) atTop := by
    rw [extensionErrorModel_def]
    exact Tendsto.atTop_mul_pos zero_lt_one (Tendsto.pos_mul_atTop hv hlin hpow) hexp
  refine tendsto_atTop_mono (fun a ↦ ?_) hC
  rw [totalExtensionErrorModel_apply, spatialTruncErrorModel_apply]
  linarith [show (0 : ℝ) ≤ ((a + vStar) / N) ^ 4 from by positivity]

/-- Divergence $\mathcal{E}(N, a) \to +\infty$ as $a \to +\infty$. -/
theorem tendsto_totalExtensionErrorModel_atTop {N vStar : ℝ}
    (hN : 0 < N) (hv : 0 < vStar) :
    Tendsto (totalExtensionErrorModel N vStar) atTop atTop := by
  have hD : Tendsto (spatialTruncErrorModel N vStar) atTop atTop := by
    rw [spatialTruncErrorModel_def]
    exact (tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp
      ((tendsto_id.atTop_add (tendsto_const_nhds (x := vStar))).atTop_div_const hN)
  refine tendsto_atTop_mono' atTop ?_ hD
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  rw [totalExtensionErrorModel_apply, extensionErrorModel_apply]
  have hC_nonneg : 0 ≤ (a + vStar) * (wastedGridPoints N vStar a) ^ (-(7 : ℝ) / 4) *
      Real.exp (-Real.sqrt (wastedGridPoints N vStar a)) :=
    mul_nonneg (mul_nonneg (add_pos ha hv).le
      (Real.rpow_pos_of_pos (wastedGridPoints_pos hN hv ha) _).le) (Real.exp_pos _).le
  linarith

/-- Existence of a global optimal extension thickness $a^* > 0$ minimizing
`totalExtensionErrorModel N vStar` over $(0, +\infty)$ and solving eq. (38)
`extensionOptimalityResidual N vStar a^* = 0`. -/
theorem exists_globalMin_totalExtensionErrorModel {N vStar : ℝ}
    (hN : 0 < N) (hv : 0 < vStar) :
    ∃ aStar > 0,
      (∀ a > 0, totalExtensionErrorModel N vStar aStar ≤ totalExtensionErrorModel N vStar a) ∧
      extensionOptimalityResidual N vStar aStar = 0 := by
  let M : ℝ := totalExtensionErrorModel N vStar 1
  obtain ⟨δ, hδ_pos, hδ_mem⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((tendsto_totalExtensionErrorModel_nhdsGT_zero hN hv).eventually_gt_atTop M)
  let δ' : ℝ := min (δ / 2) (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (by norm_num)
  have hδ'_lt : ∀ a, 0 < a → a < δ' → M < totalExtensionErrorModel N vStar a := fun a ha0 haδ ↦
    hδ_mem ⟨ha0, haδ.trans_le (min_le_left _ _) |>.trans (half_lt_self hδ_pos)⟩
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    ((tendsto_totalExtensionErrorModel_atTop hN hv).eventually_gt_atTop M)
  let R : ℝ := max R₀ 2
  have hcont : ContinuousOn (totalExtensionErrorModel N vStar) (Set.Icc δ' R) :=
    (continuousOn_totalExtensionErrorModel hN hv).mono fun _ ha ↦ hδ'_pos.trans_le ha.1
  obtain ⟨aStar, haStar_mem, haStar_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨1, ⟨((min_le_right _ _).trans_lt (by norm_num : (1 / 2 : ℝ) < 1)).le,
      (lt_of_lt_of_le (by norm_num) (le_max_right R₀ 2)).le⟩⟩ hcont
  have haStar_pos : 0 < aStar := hδ'_pos.trans_le haStar_mem.1
  have hglob : ∀ a > 0, totalExtensionErrorModel N vStar aStar ≤
      totalExtensionErrorModel N vStar a := fun a ha0 ↦ by
    have hle_M : totalExtensionErrorModel N vStar aStar ≤ M :=
      haStar_min ⟨((min_le_right _ _).trans_lt (by norm_num : (1 / 2 : ℝ) < 1)).le,
        (lt_of_lt_of_le (by norm_num) (le_max_right R₀ 2)).le⟩
    rcases lt_or_ge a δ' with hlt | hge_lo
    · exact hle_M.trans (hδ'_lt a ha0 hlt).le
    · rcases le_or_gt a R with hle_hi | hgt
      · exact haStar_min ⟨hge_lo, hle_hi⟩
      · exact hle_M.trans (hR₀ a ((le_max_left R₀ 2).trans hgt.le)).le
  refine ⟨aStar, haStar_pos, hglob, ?_⟩
  have hloc : IsLocalMin (totalExtensionErrorModel N vStar) aStar := by
    rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem]
    exact ⟨Set.Ioi (0 : ℝ), Ioi_mem_nhds haStar_pos, fun a ha ↦ hglob a ha⟩
  exact extensionOptimalityResidual_eq_zero_of_isLocalMin hN hv haStar_pos hloc
end AppendixA
end Papers.arxiv_2311_09379

end
end
