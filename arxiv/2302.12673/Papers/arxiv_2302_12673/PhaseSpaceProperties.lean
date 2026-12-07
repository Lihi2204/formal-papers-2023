module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Nagiyev, A. M. Jafarova, E. I.
   Jafarov, "The Wigner function of a semiconfined harmonic oscillator model with a
   position-dependent effective mass", arXiv:2302.12673, https://arxiv.org/abs/2302.12673v5, DOI:
   https://doi.org/10.1063/5.0160514. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.BesselDebyeAsymptotics
public import Papers.arxiv_2302_12673.SemiconfinedGroundWigner

import PaperLib.Analysis.SpecialFunctions.BesselBetaTransform
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Phase-Space Qualitative Properties and Boundary Regimes of the Semiconfined Oscillator

This module establishes the qualitative phase-space properties, zero-momentum closed form,
central-lobe strict positivity, position asymmetry, oscillatory sign-changing witnesses, complex
principal-branch momentum evaluation, and large-confinement Debye Bessel asymptotics for the
ground-state Wigner quasiprobability distribution of the semiconfined harmonic oscillator with a
position-dependent effective mass from S. M. Nagiyev, A. M. Jafarova, and E. I. Jafarov,
*The Wigner function of a semiconfined harmonic oscillator model with a position-dependent
effective mass*, J. Math. Phys. **65** (2024), `arXiv:2302.12673v5`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_12673.semiconfinedWigner_zero_at_zero_p_eq`,
  `semiconfinedWigner_zero_re_pos_of_abs_p_lt`,
  `semiconfinedWigner_zero_re_pos_at_zero_p`,
  `semiconfinedWigner_zero_neg_x_ne`:
  exact `p = 0` evaluation, strict positivity on the central phase-space lobe
  `-a < x` with `2 * (|p| / ħ) * (x + a) < π / 2` (including `p = 0`), and position asymmetry
  across the impenetrable barrier (`W_0^g(p, -x) ≠ W_0^g(p, x)` for `a ≤ x`).
* `Papers.arxiv_2302_12673.semiconfinedFieldFactor_zero_eq_one_and_wigner_ne_zero`:
  at zero external field `g = 0`, `g₀ = 1 ≠ 0` and `W_0^0(0, 0) ≠ 0`.
* `Papers.arxiv_2302_12673.semiconfinedWigner_zero_complex_branch_neg_quarter`:
  at `m₀ = ω = ħ = 1`, `a = 2`, `g = 0`, `x = 0`, and `p = -1 / 4 < 0`, the ground-state Wigner
  distribution has strictly positive real part, whereas evaluating the un-absoluted `((x + a) / p)`
  and `J_{ν + 1/2}(2 (p / ħ) (x + a))` factors on the principal complex branch reverses the sign to
  `-W_0^0(-1 / 4, 0) ≠ W_0^0(-1 / 4, 0)`.
* `Papers.arxiv_2302_12673.semiconfinedWigner_zero_re_neg_at_three_pi_div_four`:
  at `m₀ = ω = ħ = 1`, `a = 2`, `g = 0`, `x = 0`, and `p = 3 * π / 4 > 0`, both
  `(W_0^0(3 * π / 4, 0)).re < 0` and `J_{9/2}(3 * π) < 0`.
* `Papers.arxiv_2302_12673.tendsto_semiconfined_bessel_div_debyeApprox`,
  `tendsto_semiconfined_bessel_div_pi_sqrt_two_debye`,
  `not_tendsto_semiconfined_bessel_div_pi_sqrt_two_debye`:
  as `a → ∞` with `p ≠ 0`, the ground-state Bessel factor `J_{ν(a) + 1/2}(2 (|p| / ħ) (x + a))` is
  asymptotically equivalent (ratio `→ 1`) to Debye's formula with prefactor `(√(2π))⁻¹`, whereas
  replacing `(√(2π))⁻¹` by `(π √2)⁻¹` shifts the asymptotic ratio to `√π ≠ 1`.

## Source correspondence

* `smn_amj_eij_wigner_jmp_v2.tex` (`arXiv:2302.12673v5`,
  Sections 3–4, lines 313–446):
  * `\label{wigfg0-2}` (line 314), zero-field prose (line 325), `\label{wigf00-2}` (line 328),
    `\label{wigf-7}` (line 358), and `\label{wigf-8}` (line 366) —
    `semiconfinedWigner_zero_at_zero_p_eq`,
    `semiconfinedFieldFactor_zero_eq_one_and_wigner_ne_zero`,
    `semiconfinedWigner_zero_complex_branch_neg_quarter`.
  * `\label{fig.1}` and qualitative phase-space discussion (lines 375–412) —
    `semiconfinedWigner_zero_re_pos_of_abs_p_lt`,
    `semiconfinedWigner_zero_re_pos_at_zero_p`,
    `semiconfinedWigner_zero_neg_x_ne`,
    `semiconfinedWigner_zero_re_neg_at_three_pi_div_four`.
  * Large-order Bessel asymptotic prefactor in the `a → ∞` derivation (line 421 vs. line 444) —
    `tendsto_semiconfined_bessel_div_debyeApprox`,
    `tendsto_semiconfined_bessel_div_pi_sqrt_two_debye`,
    `not_tendsto_semiconfined_bessel_div_pi_sqrt_two_debye`.

## Formalization Notes

* Section 3, line 325 of `arXiv:2302.12673v5` writes in prose that in the absence of the external
  field ($g = 0$), "the parameter $g_0$ becomes zero"; by definition $g_0 = \sqrt{1 + 2 x_0 / a}$
  equals $1$ when $g = 0$ (as used in `\label{wigf00-2}` on line 329 and noted on lines 185 and
  363), verified by `semiconfinedFieldFactor_zero_eq_one_and_wigner_ne_zero`.
* Section 3, `\label{wigfg0-2}` (line 315), `\label{wigf00-2}` (line 329), `\label{wigf-7}` (line
  360), and `\label{wigf-8}` (line 368) write fractional powers $((x + a) / p)^{\nu + 1/2}$ and
  $J_{\nu + 1/2}(2 (p / \hbar)(x + a))$ without $|p|$ (and have a removable $0 / 0$ singularity at
  $p = 0$, resolved by `semiconfinedWigner_zero_at_zero_p_eq`); for $p < 0$, principal-branch
  complex evaluation flips sign at $\nu = 4$, verified by
  `semiconfinedWigner_zero_complex_branch_neg_quarter`.
* Section 4, line 411 states that the ground-state Wigner functions `\label{wigfg0-2}` and
  `\label{wigf00-2}` "are definitely positive"; while strictly positive on the central lobe
  $2 (|p| / \hbar)(x + a) < \pi / 2$ (`semiconfinedWigner_zero_re_pos_of_abs_p_lt`), $J_{\nu + 1/2}$
  oscillates and takes strictly negative values in the outer phase-space rings, verified at the
  plot parameters $m_0 = \omega = \hbar = 1$, $a = 2$, $g = 0$, $x = 0$, $p = 3\pi / 4$ by
  `semiconfinedWigner_zero_re_neg_at_three_pi_div_four`.
* Section 4, line 421 writes the large-order Debye Bessel prefactor with $1 / (\pi \sqrt{2})$
  instead of $1 / \sqrt{2\pi}$ (whereas line 444 uses the $1 / \sqrt{2\pi}$ normalization);
  `tendsto_semiconfined_bessel_div_debyeApprox` and
  `not_tendsto_semiconfined_bessel_div_pi_sqrt_two_debye` verify that $1 / \sqrt{2\pi}$ gives unit
  asymptotic ratio along the semiconfined oscillator family while $1 / (\pi \sqrt{2})$ gives ratio
  $\sqrt{\pi} \neq 1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_12673

open MeasureTheory Complex Real Set Filter
open scoped Nat Topology ENNReal

/-! ### Central-Lobe Positivity, Zero-Momentum Limit, and Position Asymmetry -/

/-- Real-part cosine interval-integral representation of the ground-state semiconfined Wigner
distribution on `-a < x`. -/
private lemma re_semiconfinedWigner_zero_eq_intervalIntegral {m₀ ω ħ a : ℝ} (hm₀ : 0 < m₀)
    (hω : 0 < ω) (hħ : 0 < ħ) (ha : 0 < a) (g p : ℝ) {x : ℝ} (hx : -a < x) :
    (semiconfinedWigner m₀ ω ħ a g 0 p x).re =
      ((semiconfinedFieldNorm m₀ ω ħ a g 0) ^ 2 / (Real.pi * ħ) *
          (x + a) ^ (2 * semiconfinedNu m₀ ω ħ a + 1) *
          Real.exp (-2 * semiconfinedFieldFactor m₀ ω a g *
            semiconfinedScale m₀ ω ħ a * (x + a))) *
        ∫ t in (-1 : ℝ)..1,
          Real.cos (2 * (p / ħ) * (x + a) * t) * (1 - t ^ 2) ^ semiconfinedNu m₀ ω ħ a := by
  have hν := semiconfinedNu_pos hm₀ hω hħ ha
  set ν := semiconfinedNu m₀ ω ħ a
  let f : ℝ → ℂ := fun t ↦
    Complex.exp (-2 * Complex.I * ((p : ℂ) / (ħ : ℂ)) * ((x + a : ℝ) : ℂ) * (t : ℂ)) *
      (((1 - t ^ 2) ^ ν : ℝ) : ℂ)
  have hf_cont : ContinuousOn f (uIcc (-1) 1) := by
    refine Continuous.continuousOn ?_
    refine Continuous.mul (by fun_prop) (Complex.continuous_ofReal.comp ?_)
    exact (by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2).rpow_const fun _ ↦ Or.inr hν.le
  have hf_int : IntervalIntegrable f volume (-1) 1 := hf_cont.intervalIntegrable
  rw [semiconfinedWigner_zero_eq_intervalIntegral hm₀ hω hħ ha g p hx, Complex.re_ofReal_mul]
  congr 1
  change Complex.reCLM (∫ t in (-1 : ℝ)..1, f t) = _
  rw [← Complex.reCLM.intervalIntegral_comp_comm hf_int]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only [Complex.reCLM_apply, f]
  have hexp : -2 * Complex.I * ((p : ℂ) / (ħ : ℂ)) * ((x + a : ℝ) : ℂ) * (t : ℂ) =
      ((-2 * (p / ħ) * (x + a) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re,
    show -2 * (p / ħ) * (x + a) * t = -(2 * (p / ħ) * (x + a) * t) by ring, Real.cos_neg]

/-- Strict positivity of the ground-state Wigner normalization prefactor for `-a < x` under the
external-field stability condition `0 < 1 + 2 * (g / (m₀ * ω ^ 2)) / a`. -/
private lemma semiconfinedWigner_zero_prefactor_pos {m₀ ω ħ a g x : ℝ} (hm₀ : 0 < m₀)
    (hω : 0 < ω) (hħ : 0 < ħ) (ha : 0 < a) (hg : 0 < 1 + 2 * (g / (m₀ * ω ^ 2)) / a)
    (hx : -a < x) :
    0 < (semiconfinedFieldNorm m₀ ω ħ a g 0) ^ 2 / (Real.pi * ħ) *
        (x + a) ^ (2 * semiconfinedNu m₀ ω ħ a + 1) *
        Real.exp (-2 * semiconfinedFieldFactor m₀ ω a g *
          semiconfinedScale m₀ ω ħ a * (x + a)) := by
  have hν := semiconfinedNu_pos hm₀ hω hħ ha
  have hs := semiconfinedScale_pos hm₀ hω hħ ha
  have hg₀ := semiconfinedFieldFactor_pos hg
  have hxa : 0 < x + a := by linarith
  have hΓ : 0 < Real.Gamma ((0 : ℕ) + 2 * semiconfinedNu m₀ ω ħ a + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hC : 0 < (semiconfinedFieldNorm m₀ ω ħ a g 0) ^ 2 := by
    rw [sq_semiconfinedFieldNorm hm₀ hω hħ ha g 0]
    positivity
  positivity

/-- Closed-form evaluation of the ground-state semiconfined Wigner distribution at zero momentum
`p = 0` for `-a < x`, resolving the removable `0 / 0` indeterminacy of the Bessel representation. -/
theorem semiconfinedWigner_zero_at_zero_p_eq {m₀ ω ħ a : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hħ : 0 < ħ) (ha : 0 < a) (g : ℝ) {x : ℝ} (hx : -a < x) :
    semiconfinedWigner m₀ ω ħ a g 0 0 x =
      ((2 / ħ * ((semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a) ^
          (2 * semiconfinedNu m₀ ω ħ a + 1) /
          (Real.Gamma (semiconfinedNu m₀ ω ħ a + 3 / 2) *
            Real.Gamma (semiconfinedNu m₀ ω ħ a + 1 / 2))) *
          (x + a) ^ (2 * semiconfinedNu m₀ ω ħ a + 1) *
          Real.exp (-2 * semiconfinedFieldFactor m₀ ω a g *
            semiconfinedScale m₀ ω ħ a * (x + a)) : ℝ) : ℂ) := by
  rw [semiconfinedWigner_zero_eq_hgf_tsum hm₀ hω hħ ha g 0 hx]
  have htsum : (∑' m : ℕ, (-((0 : ℝ) * (x + a) / ħ) ^ 2) ^ m /
      ((ascPochhammer ℝ m).eval (semiconfinedNu m₀ ω ħ a + 3 / 2) * (m.factorial : ℝ))) = 1 := by
    have hterm : (fun m : ℕ ↦ (-((0 : ℝ) * (x + a) / ħ) ^ 2) ^ m /
        ((ascPochhammer ℝ m).eval (semiconfinedNu m₀ ω ħ a + 3 / 2) * (m.factorial : ℝ))) =
        fun m : ℕ ↦ if m = 0 then (1 : ℝ) else 0 := by
      ext m
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · simp [hm, zero_pow hm]
    rw [hterm, tsum_ite_eq]
  rw [htsum, Complex.ofReal_one, mul_one]

/-- On the central phase-space lobe `-a < x` and `2 * (|p| / ħ) * (x + a) < π / 2`, the real part
of the ground-state semiconfined Wigner distribution is strictly positive. -/
theorem semiconfinedWigner_zero_re_pos_of_abs_p_lt {m₀ ω ħ a g : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hħ : 0 < ħ) (ha : 0 < a) (hg : 0 < 1 + 2 * (g / (m₀ * ω ^ 2)) / a) {p x : ℝ}
    (hx : -a < x) (hp : 2 * (|p| / ħ) * (x + a) < Real.pi / 2) :
    0 < (semiconfinedWigner m₀ ω ħ a g 0 p x).re := by
  have hν := semiconfinedNu_pos hm₀ hω hħ ha
  have hxa : 0 < x + a := by linarith
  set ν := semiconfinedNu m₀ ω ħ a
  let B : ℝ := 2 * (|p| / ħ) * (x + a)
  have hB_nonneg : 0 ≤ B := by positivity
  have hcosB_pos : 0 < Real.cos B :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hp⟩
  have hcont_lhs : ContinuousOn (fun t : ℝ ↦ Real.cos B * (1 - t ^ 2) ^ ν) (uIcc (-1) 1) := by
    refine Continuous.continuousOn ( continuous_const.mul ?_ )
    exact (by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2).rpow_const fun _ ↦ Or.inr hν.le
  have hcont_rhs : ContinuousOn
      (fun t : ℝ ↦ Real.cos (2 * (p / ħ) * (x + a) * t) * (1 - t ^ 2) ^ ν) (uIcc (-1) 1) := by
    refine Continuous.continuousOn ((by fun_prop : Continuous fun t : ℝ ↦
      Real.cos (2 * (p / ħ) * (x + a) * t)).mul ?_)
    exact (by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2).rpow_const fun _ ↦ Or.inr hν.le
  have hint_le :
      ∫ t in (-1 : ℝ)..1, Real.cos B * (1 - t ^ 2) ^ ν ≤
        ∫ t in (-1 : ℝ)..1, Real.cos (2 * (p / ħ) * (x + a) * t) * (1 - t ^ 2) ^ ν := by
    refine intervalIntegral.integral_mono_on (by norm_num) hcont_lhs.intervalIntegrable
      hcont_rhs.intervalIntegrable fun t ht ↦ ?_
    have h1t : 0 ≤ (1 - t ^ 2) ^ ν := Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
    have ht_abs : |t| ≤ 1 := abs_le.mpr ht
    have harg_le : |2 * (p / ħ) * (x + a) * t| ≤ B := by
      have habs : |2 * (p / ħ) * (x + a) * t| = B * |t| := by
        dsimp only [B]
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_div, abs_of_pos hħ, abs_of_pos hxa]
      rw [habs]
      exact mul_le_of_le_one_right hB_nonneg ht_abs
    have hcos_le : Real.cos B ≤ Real.cos (2 * (p / ħ) * (x + a) * t) := by
      rw [← Real.cos_abs (2 * (p / ħ) * (x + a) * t)]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩ ⟨hB_nonneg, by linarith [Real.pi_pos]⟩ harg_le
    exact mul_le_mul_of_nonneg_right hcos_le h1t
  have hbeta := Real.integral_one_sub_sq_rpow_mul_pow (by linarith : -1 < ν) 0
  simp only [pow_zero, mul_one, Nat.cast_zero, zero_add] at hbeta
  have h1 : (1 + (1 : ℝ)) / 2 = 1 := by norm_num
  rw [h1, one_mul] at hbeta
  have hint_pos : 0 < ∫ t in (-1 : ℝ)..1, Real.cos B * (1 - t ^ 2) ^ ν := by
    rw [intervalIntegral.integral_const_mul, hbeta]
    have hG1 : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hG2 : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hG3 : 0 < Real.Gamma (ν + 3 / 2) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  rw [re_semiconfinedWigner_zero_eq_intervalIntegral hm₀ hω hħ ha g p hx]
  exact mul_pos (semiconfinedWigner_zero_prefactor_pos hm₀ hω hħ ha hg hx)
    (lt_of_lt_of_le hint_pos hint_le)

/-- At zero momentum `p = 0`, the real part of the ground-state semiconfined Wigner distribution is
strictly positive throughout the allowed region `-a < x`. -/
theorem semiconfinedWigner_zero_re_pos_at_zero_p {m₀ ω ħ a g : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hħ : 0 < ħ) (ha : 0 < a) (hg : 0 < 1 + 2 * (g / (m₀ * ω ^ 2)) / a) {x : ℝ} (hx : -a < x) :
    0 < (semiconfinedWigner m₀ ω ħ a g 0 0 x).re := by
  refine semiconfinedWigner_zero_re_pos_of_abs_p_lt hm₀ hω hħ ha hg hx ?_
  simp [div_pos Real.pi_pos two_pos]

/-- Position asymmetry induced by the semiconfinement barrier: whereas `semiconfinedWigner` is even
in momentum `p`, for every `a ≤ x` and central-lobe momentum `2 * (|p| / ħ) * (x + a) < π / 2` we
have `semiconfinedWigner m₀ ω ħ a g 0 p (-x) ≠ semiconfinedWigner m₀ ω ħ a g 0 p x`. -/
theorem semiconfinedWigner_zero_neg_x_ne {m₀ ω ħ a g : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hħ : 0 < ħ) (ha : 0 < a) (hg : 0 < 1 + 2 * (g / (m₀ * ω ^ 2)) / a) {p x : ℝ}
    (hx : a ≤ x) (hp : 2 * (|p| / ħ) * (x + a) < Real.pi / 2) :
    semiconfinedWigner m₀ ω ħ a g 0 p (-x) ≠ semiconfinedWigner m₀ ω ħ a g 0 p x := by
  rw [semiconfinedWigner_of_le m₀ ω ħ a g 0 p (x := -x) (by linarith)]
  have hpos := semiconfinedWigner_zero_re_pos_of_abs_p_lt hm₀ hω hħ ha hg (by linarith) hp
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.zero_re] at hre
  linarith

/-! ### Zero-Field Coupling Identity, Negative-Momentum Branch Sign, and Oscillatory Sign Change -/

/-- At zero external homogeneous field `g = 0`, the coupling factor `semiconfinedFieldFactor`
equals `1` (hence is nonzero), and `semiconfinedWigner m₀ ω ħ a 0 0 0 0 ≠ 0` for `m₀, ω, ħ, a > 0`.
-/
theorem semiconfinedFieldFactor_zero_eq_one_and_wigner_ne_zero {m₀ ω ħ a : ℝ} (hm₀ : 0 < m₀)
    (hω : 0 < ω) (hħ : 0 < ħ) (ha : 0 < a) :
    semiconfinedFieldFactor m₀ ω a 0 = 1 ∧
      semiconfinedFieldFactor m₀ ω a 0 ≠ 0 ∧
      semiconfinedWigner m₀ ω ħ a 0 0 0 0 ≠ 0 := by
  refine ⟨semiconfinedFieldFactor_zero m₀ ω a, by simp, ?_⟩
  have hpos := semiconfinedWigner_zero_re_pos_at_zero_p hm₀ hω hħ ha (g := 0) (by norm_num)
    (x := 0) (by linarith)
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.zero_re] at hre
  linarith

/-- Principal-branch sign reversal at negative momentum `p = -1 / 4 < 0` for `m₀ = ω = ħ = 1`,
`a = 2`, `g = 0`, and `x = 0`: the ground-state Wigner distribution has strictly positive real
part, while evaluating `((x + a) / p) ^ (9 / 2)` and `Complex.besselJ (9 / 2)` on the principal
complex branch produces `-semiconfinedWigner 1 1 1 2 0 0 (-1 / 4) 0`, which is strictly distinct
from `semiconfinedWigner 1 1 1 2 0 0 (-1 / 4) 0`. -/
theorem semiconfinedWigner_zero_complex_branch_neg_quarter :
    0 < (semiconfinedWigner 1 1 1 2 0 0 (-1 / 4) 0).re ∧
      (2 : ℂ) * ((2 : ℂ) ^ (9 : ℂ) / (Real.Gamma (9 / 2) : ℂ)) * Complex.exp (-8) *
          (((0 + 2 : ℂ) / (-1 / 4 : ℂ)) ^ (9 / 2 : ℂ)) *
          Complex.besselJ (9 / 2) (2 * ((-1 / 4 : ℂ) / 1) * (0 + 2)) =
        -semiconfinedWigner 1 1 1 2 0 0 (-1 / 4) 0 ∧
      (2 : ℂ) * ((2 : ℂ) ^ (9 : ℂ) / (Real.Gamma (9 / 2) : ℂ)) * Complex.exp (-8) *
          (((0 + 2 : ℂ) / (-1 / 4 : ℂ)) ^ (9 / 2 : ℂ)) *
          Complex.besselJ (9 / 2) (2 * ((-1 / 4 : ℂ) / 1) * (0 + 2)) ≠
        semiconfinedWigner 1 1 1 2 0 0 (-1 / 4) 0 := by
  have hpos : 0 < (semiconfinedWigner 1 1 1 2 0 0 (-1 / 4) 0).re := by
    refine semiconfinedWigner_zero_re_pos_of_abs_p_lt one_pos one_pos one_pos two_pos
      (by norm_num) (by norm_num) ?_
    have hpi : 3 < Real.pi := Real.pi_gt_three
    rw [abs_of_neg (by norm_num : (-1 / 4 : ℝ) < 0)]
    linarith
  have hcpow_neg (r : ℝ) (hr : 0 ≤ r) :
      ((-r : ℝ) : ℂ) ^ (9 / 2 : ℂ) = Complex.I * ((r : ℂ) ^ (9 / 2 : ℂ)) := by
    rw [Complex.ofReal_cpow_of_nonpos (by linarith), Complex.ofReal_neg, neg_neg,
      show (Real.pi : ℂ) * Complex.I * (9 / 2 : ℂ) =
        ((2 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) / 2 * Complex.I by
        push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul,
      Complex.exp_pi_div_two_mul_I, mul_comm]
  have h8 : (((0 + 2 : ℂ) / (-1 / 4 : ℂ)) ^ (9 / 2 : ℂ)) =
      Complex.I * (((8 : ℝ) ^ (9 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [show ((0 + 2 : ℂ) / (-1 / 4 : ℂ)) = ((-8 : ℝ) : ℂ) by push_cast; norm_num,
      hcpow_neg 8 (by positivity),
      show (9 / 2 : ℂ) = ((9 / 2 : ℝ) : ℂ) by push_cast; norm_num,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 8)]
  have hbes : Complex.besselJ (9 / 2) (2 * ((-1 / 4 : ℂ) / 1) * (0 + 2)) =
      Complex.I * (Real.besselJ (9 / 2) 1 : ℂ) := by
    rw [show (2 : ℂ) * ((-1 / 4 : ℂ) / 1) * (0 + 2) = (-1 : ℂ) by norm_num]
    have h1 := Real.ofReal_besselJ_of_pos (9 / 2) one_pos
    rw [show ((9 / 2 : ℝ) : ℂ) = (9 / 2 : ℂ) by push_cast; norm_num, Complex.ofReal_one] at h1
    rw [h1, Complex.besselJ_def]
    dsimp only
    rw [show (-1 : ℂ) / 2 = ((-(1 / 2) : ℝ) : ℂ) by push_cast; norm_num,
      hcpow_neg (1 / 2) (by positivity),
      show ((1 / 2 : ℝ) : ℂ) = (1 : ℂ) / 2 by push_cast; norm_num,
      show -((((-(1 / 2) : ℝ) : ℂ)) ^ 2) = -(((1 : ℂ) / 2) ^ 2) by push_cast; norm_num,
      mul_assoc]
  have hw_even : semiconfinedWigner 1 1 1 2 0 0 (-1 / 4) 0 =
      semiconfinedWigner 1 1 1 2 0 0 (1 / 4) 0 := by
    simpa [neg_div] using semiconfinedWigner_neg_p 1 1 1 2 0 0 (1 / 4) 0
  have hw_pos := (semiconfinedWigner_witness_zero (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (-2 : ℝ) < 0)).1
  rw [show (0 : ℝ) + 2 = 2 by norm_num, show (-4 : ℝ) * 2 = -8 by norm_num,
    show (2 : ℝ) / (1 / 4) = 8 by norm_num, show 2 * (1 / 4 : ℝ) * 2 = 1 by norm_num] at hw_pos
  have h2pow : (2 : ℂ) ^ (9 : ℂ) = (((2 : ℝ) ^ (9 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ofNat, show (9 : ℂ) = ((9 : ℝ) : ℂ) by push_cast; norm_num,
      ← Complex.ofReal_cpow zero_le_two]
  have hexp8 : Complex.exp (-8 : ℂ) = ((Real.exp (-8) : ℝ) : ℂ) := by
    rw [show (-8 : ℂ) = ((-8 : ℝ) : ℂ) by norm_num, Complex.ofReal_exp]
  have hbranch :
      (2 : ℂ) * ((2 : ℂ) ^ (9 : ℂ) / (Real.Gamma (9 / 2) : ℂ)) * Complex.exp (-8) *
          (((0 + 2 : ℂ) / (-1 / 4 : ℂ)) ^ (9 / 2 : ℂ)) *
          Complex.besselJ (9 / 2) (2 * ((-1 / 4 : ℂ) / 1) * (0 + 2)) =
        -semiconfinedWigner 1 1 1 2 0 0 (-1 / 4) 0 := by
    rw [hw_even, hw_pos, h2pow, hexp8, h8, hbes]
    calc (2 : ℂ) * ((((2 : ℝ) ^ (9 : ℝ) : ℝ) : ℂ) / (Real.Gamma (9 / 2) : ℂ)) *
            ((Real.exp (-8) : ℝ) : ℂ) * (Complex.I * (((8 : ℝ) ^ (9 / 2 : ℝ) : ℝ) : ℂ)) *
            (Complex.I * (Real.besselJ (9 / 2) 1 : ℂ))
        = Complex.I ^ 2 * ((2 * ((2 : ℝ) ^ (9 : ℝ) / Real.Gamma (9 / 2)) * Real.exp (-8) *
            (8 : ℝ) ^ (9 / 2 : ℝ) * Real.besselJ (9 / 2) 1 : ℝ) : ℂ) := by push_cast; ring
      _ = -((2 * ((2 : ℝ) ^ (9 : ℝ) / Real.Gamma (9 / 2)) * Real.exp (-8) *
            (8 : ℝ) ^ (9 / 2 : ℝ) * Real.besselJ (9 / 2) 1 : ℝ) : ℂ) := by
          rw [Complex.I_sq]; ring
  refine ⟨hpos, hbranch, ?_⟩
  rw [hbranch]
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.neg_re] at hre
  linarith

/-- Oscillatory negativity of the ground-state semiconfined Wigner distribution at `m₀ = ω = ħ = 1`,
`a = 2`, `g = 0`, `x = 0`, and `p = 3 * π / 4 > 0`: both `(W_0^0(3 * π / 4, 0)).re < 0` and
`Real.besselJ (9 / 2) (3 * π) < 0`. -/
theorem semiconfinedWigner_zero_re_neg_at_three_pi_div_four :
    (semiconfinedWigner 1 1 1 2 0 0 (3 * Real.pi / 4) 0).re < 0 ∧
      Real.besselJ (9 / 2) (3 * Real.pi) < 0 := by
  let z : ℝ := 3 * Real.pi
  have hz : 0 < z := mul_pos (by norm_num) Real.pi_pos
  let s : ℝ := Real.sqrt (2 / (Real.pi * z))
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hsin : Real.sin z = 0 := by
    dsimp only [z]
    rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_pi]
  have hcos : Real.cos z = -1 := by
    dsimp only [z]
    rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
  have hj_m1 : Real.besselJ (-1 / 2) z = -s := by
    rw [Real.besselJ_neg_one_half hz, hcos]; ring
  have hj_p1 : Real.besselJ (1 / 2) z = 0 := by
    rw [Real.besselJ_one_half hz, hsin, mul_zero]
  have hr1 := Real.two_mul_self_mul_besselJ (1 / 2) z
  have hr3 := Real.two_mul_self_mul_besselJ (3 / 2) z
  have hr5 := Real.two_mul_self_mul_besselJ (5 / 2) z
  have hr7 := Real.two_mul_self_mul_besselJ (7 / 2) z
  rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
    hj_m1, hj_p1] at hr1
  have hj3 : Real.besselJ (3 / 2) z = s := mul_left_cancel₀ hz.ne' (by linarith)
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num,
    hj_p1, hj3] at hr3
  have hj5 : z * Real.besselJ (5 / 2) z = 3 * s := by linarith
  rw [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num, show (5 / 2 : ℝ) + 1 = 7 / 2 by norm_num,
    hj3] at hr5
  have hj7 : z ^ 2 * Real.besselJ (7 / 2) z = (15 - z ^ 2) * s := by
    linear_combination -z * hr5 + 5 * hj5
  rw [show (7 / 2 : ℝ) - 1 = 5 / 2 by norm_num, show (7 / 2 : ℝ) + 1 = 9 / 2 by norm_num] at hr7
  have hj9 : z ^ 3 * Real.besselJ (9 / 2) z = (105 - 10 * z ^ 2) * s := by
    linear_combination -z ^ 2 * hr7 + 7 * hj7 - z ^ 2 * hj5
  have hz_gt : 9 < z := by dsimp only [z]; linarith [Real.pi_gt_three]
  have hrhs_neg : (105 - 10 * z ^ 2) * s < 0 := mul_neg_of_neg_of_pos (by nlinarith) hs
  have hj9_neg : Real.besselJ (9 / 2) (3 * Real.pi) < 0 := by
    have hprod_neg : z ^ 3 * Real.besselJ (9 / 2) z < 0 := hj9 ▸ hrhs_neg
    have hz3 : 0 < z ^ 3 := pow_pos hz 3
    nlinarith
  refine ⟨?_, hj9_neg⟩
  have hw := (semiconfinedWigner_witness_zero (by positivity : 0 < 3 * Real.pi / 4)
    (by norm_num : (-2 : ℝ) < 0)).1
  have harg : 2 * (3 * Real.pi / 4) * (0 + 2) = 3 * Real.pi := by ring
  rw [hw, Complex.ofReal_re, harg]
  have hG : 0 < Real.Gamma (9 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hpref : 0 < 2 * ((2 : ℝ) ^ (9 : ℝ) / Real.Gamma (9 / 2)) * Real.exp (-4 * (0 + 2)) *
      ((0 + 2) / (3 * Real.pi / 4)) ^ (9 / 2 : ℝ) := by positivity
  exact mul_neg_of_pos_of_neg hpref hj9_neg

/-! ### Large-Confinement Debye Bessel Asymptotics and Prefactor Sharpness -/

/-- Along the semiconfined oscillator parameter family `α(a) = semiconfinedNu m₀ ω ħ a + 1 / 2` and
`z(a) = 2 * (|p| / ħ) * (x + a)` with `p ≠ 0`, `α(a) → +∞`, eventually `0 < z(a)`, and
`z(a) ^ 2 / α(a) → 4 * (p ^ 2 / (m₀ * ω * ħ))`. -/
private lemma tendsto_semiconfined_order_and_arg {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hħ : 0 < ħ) {p : ℝ} (hp : p ≠ 0) (x : ℝ) :
    Tendsto (fun a : ℝ ↦ semiconfinedNu m₀ ω ħ a + 1 / 2) atTop atTop ∧
      (∀ᶠ a : ℝ in atTop, 0 < 2 * (|p| / ħ) * (x + a)) ∧
      Tendsto (fun a : ℝ ↦ (2 * (|p| / ħ) * (x + a)) ^ 2 / (semiconfinedNu m₀ ω ħ a + 1 / 2))
        atTop (𝓝 (4 * (p ^ 2 / (m₀ * ω * ħ)))) := by
  have hc_pos : 0 < m₀ * ω / ħ := by positivity
  have hp_pos : 0 < |p| := abs_pos.mpr hp
  have hsq : Tendsto (fun a : ℝ ↦ a ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hα : Tendsto (fun a : ℝ ↦ semiconfinedNu m₀ ω ħ a + 1 / 2) atTop atTop := by
    have h1 := (hsq.const_mul_atTop hc_pos).atTop_add (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    exact h1.congr fun a ↦ by simp [semiconfinedNu_def]
  have hz : ∀ᶠ a : ℝ in atTop, 0 < 2 * (|p| / ħ) * (x + a) := by
    filter_upwards [eventually_gt_atTop (-x)] with a ha
    have hxa : 0 < x + a := by linarith
    positivity
  have hxa_div : Tendsto (fun a : ℝ ↦ 1 + x / a) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := x)).div_atTop (tendsto_id (α := ℝ)))
  have hnum : Tendsto (fun a : ℝ ↦ 4 * (p ^ 2 / ħ ^ 2) * (1 + x / a) ^ 2)
      atTop (𝓝 (4 * (p ^ 2 / ħ ^ 2))) := by
    simpa using (hxa_div.pow 2).const_mul (4 * (p ^ 2 / ħ ^ 2))
  have hden : Tendsto (fun a : ℝ ↦ m₀ * ω / ħ + (1 / 2) / a ^ 2) atTop (𝓝 (m₀ * ω / ħ)) := by
    simpa using (tendsto_const_nhds (x := m₀ * ω / ħ)).add
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).div_atTop hsq)
  have hquot := hnum.div hden hc_pos.ne'
  rw [show 4 * (p ^ 2 / ħ ^ 2) / (m₀ * ω / ħ) = 4 * (p ^ 2 / (m₀ * ω * ħ)) by
    field_simp [hm₀.ne', hω.ne', hħ.ne']] at hquot
  refine ⟨hα, hz, hquot.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  dsimp only [Pi.div_apply]
  rw [semiconfinedNu_def]
  have hpsq : |p| ^ 2 = p ^ 2 := sq_abs p
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
  symm
  calc (2 * (|p| / ħ) * (x + a)) ^ 2 / (m₀ * ω / ħ * a ^ 2 + 1 / 2)
      = (4 * (|p| ^ 2 / ħ ^ 2) * (x + a) ^ 2 / a ^ 2) /
          ((m₀ * ω / ħ * a ^ 2 + 1 / 2) / a ^ 2) := by
        rw [div_div_div_cancel_right₀ ha2]; ring
    _ = 4 * (p ^ 2 / ħ ^ 2) * (1 + x / a) ^ 2 / (m₀ * ω / ħ + (1 / 2) / a ^ 2) := by
        rw [hpsq]
        congr 1
        · field_simp [ha.ne', hħ.ne']; ring
        · field_simp [ha2]

/-- Large-confinement Debye asymptotic equivalence for the semiconfined ground-state Bessel factor:
as `a → +∞` with `m₀, ω, ħ > 0` and `p ≠ 0`, the ratio of
`Real.besselJ (semiconfinedNu m₀ ω ħ a + 1 / 2) (2 * (|p| / ħ) * (x + a))` to
`Real.debyeBesselApprox (semiconfinedNu m₀ ω ħ a + 1 / 2) (2 * (|p| / ħ) * (x + a))` tends to `1`.
-/
theorem tendsto_semiconfined_bessel_div_debyeApprox {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hħ : 0 < ħ) {p : ℝ} (hp : p ≠ 0) (x : ℝ) :
    Tendsto
      (fun a : ℝ ↦
        Real.besselJ (semiconfinedNu m₀ ω ħ a + 1 / 2) (2 * (|p| / ħ) * (x + a)) /
          Real.debyeBesselApprox (semiconfinedNu m₀ ω ħ a + 1 / 2) (2 * (|p| / ħ) * (x + a)))
      atTop (𝓝 1) := by
  obtain ⟨hα, hz, hlim⟩ := tendsto_semiconfined_order_and_arg hm₀ hω hħ hp x
  exact Real.tendsto_besselJ_div_debyeApprox (p ^ 2 / (m₀ * ω * ħ)) hα hz hlim

/-- Along the semiconfined oscillator sequence `a → +∞` (`p ≠ 0`), replacing the Debye prefactor
`(√(2 * π))⁻¹` by `(π * √2)⁻¹` shifts the asymptotic ratio of the ground-state Bessel factor from
`1` to `√π`. -/
theorem tendsto_semiconfined_bessel_div_pi_sqrt_two_debye {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀)
    (hω : 0 < ω) (hħ : 0 < ħ) {p : ℝ} (hp : p ≠ 0) (x : ℝ) :
    Tendsto
      (fun a : ℝ ↦
        Real.besselJ (semiconfinedNu m₀ ω ħ a + 1 / 2) (2 * (|p| / ħ) * (x + a)) /
          ((Real.pi * Real.sqrt 2 *
              ((semiconfinedNu m₀ ω ħ a + 1 / 2) ^ 2 -
                (2 * (|p| / ħ) * (x + a)) ^ 2) ^ (1 / 4 : ℝ))⁻¹ *
            Real.exp
              (Real.sqrt ((semiconfinedNu m₀ ω ħ a + 1 / 2) ^ 2 -
                  (2 * (|p| / ħ) * (x + a)) ^ 2) -
                (semiconfinedNu m₀ ω ħ a + 1 / 2) *
                  Real.arcosh ((semiconfinedNu m₀ ω ħ a + 1 / 2) /
                    (2 * (|p| / ħ) * (x + a))))))
      atTop (𝓝 (Real.sqrt Real.pi)) := by
  obtain ⟨hα, hz, hlim⟩ := tendsto_semiconfined_order_and_arg hm₀ hω hħ hp x
  have h1 := (tendsto_semiconfined_bessel_div_debyeApprox hm₀ hω hħ hp x).mul_const
    (Real.sqrt Real.pi)
  rw [one_mul] at h1
  have hα_pos : ∀ᶠ a : ℝ in atTop, 0 < semiconfinedNu m₀ ω ħ a + 1 / 2 :=
    hα.eventually (eventually_gt_atTop 0)
  have hr_sq : Tendsto
      (fun a : ℝ ↦ ((2 * (|p| / ħ) * (x + a)) / (semiconfinedNu m₀ ω ħ a + 1 / 2)) ^ 2)
      atTop (𝓝 0) := by
    have hmul := hlim.mul (tendsto_inv_atTop_zero.comp hα)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [hα_pos] with a haα
    dsimp only [Function.comp_apply]
    field_simp [haα.ne']
  have hr_lt : ∀ᶠ a : ℝ in atTop,
      ((2 * (|p| / ħ) * (x + a)) / (semiconfinedNu m₀ ω ħ a + 1 / 2)) ^ 2 < 1 :=
    hr_sq.eventually (Iio_mem_nhds zero_lt_one)
  refine h1.congr' ?_
  filter_upwards [hα_pos, hz, hr_lt] with a haα haz hsq
  set α := semiconfinedNu m₀ ω ħ a + 1 / 2
  set z := 2 * (|p| / ħ) * (x + a)
  have hza : z < α := (div_lt_one haα).mp (by nlinarith [div_pos haz haα])
  have hdiff : 0 < α ^ 2 - z ^ 2 := by nlinarith
  have hpow : (α ^ 2 - z ^ 2) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hdiff (1 / 4 : ℝ)).ne'
  have hexp : Real.exp (Real.sqrt (α ^ 2 - z ^ 2) - α * Real.arcosh (α / z)) ≠ 0 :=
    (Real.exp_pos _).ne'
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul zero_le_two Real.pi
  rw [Real.debyeBesselApprox_def, h2pi]
  field_simp [hpow, hexp, h2, hpi, Real.pi_ne_zero]
  rw [Real.sq_sqrt Real.pi_pos.le]

/-- Along the semiconfined oscillator sequence `a → +∞` (`p ≠ 0`), replacing `(√(2 * π))⁻¹` by
`(π * √2)⁻¹` in Debye's Bessel formula breaks asymptotic equivalence (`¬ Tendsto ... (𝓝 1)`). -/
theorem not_tendsto_semiconfined_bessel_div_pi_sqrt_two_debye {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀)
    (hω : 0 < ω) (hħ : 0 < ħ) {p : ℝ} (hp : p ≠ 0) (x : ℝ) :
    ¬ Tendsto
      (fun a : ℝ ↦
        Real.besselJ (semiconfinedNu m₀ ω ħ a + 1 / 2) (2 * (|p| / ħ) * (x + a)) /
          ((Real.pi * Real.sqrt 2 *
              ((semiconfinedNu m₀ ω ħ a + 1 / 2) ^ 2 -
                (2 * (|p| / ħ) * (x + a)) ^ 2) ^ (1 / 4 : ℝ))⁻¹ *
            Real.exp
              (Real.sqrt ((semiconfinedNu m₀ ω ħ a + 1 / 2) ^ 2 -
                  (2 * (|p| / ħ) * (x + a)) ^ 2) -
                (semiconfinedNu m₀ ω ħ a + 1 / 2) *
                  Real.arcosh ((semiconfinedNu m₀ ω ħ a + 1 / 2) /
                    (2 * (|p| / ħ) * (x + a))))))
      atTop (𝓝 1) := by
  intro h
  have heq : Real.sqrt Real.pi = 1 :=
    tendsto_nhds_unique (tendsto_semiconfined_bessel_div_pi_sqrt_two_debye hm₀ hω hħ hp x) h
  have hlt : 1 < Real.sqrt Real.pi := by
    rw [Real.lt_sqrt zero_le_one]
    linarith [Real.pi_gt_three]
  exact hlt.ne' heq

end Papers.arxiv_2302_12673
