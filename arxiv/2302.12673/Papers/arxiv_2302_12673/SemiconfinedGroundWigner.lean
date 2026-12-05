module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Nagiyev, A. M. Jafarova, E. I.
   Jafarov, "The Wigner function of a semiconfined harmonic oscillator model with a
   position-dependent effective mass", arXiv:2302.12673, https://arxiv.org/abs/2302.12673v2, DOI:
   https://doi.org/10.1063/5.0160514. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Papers.arxiv_2302_12673.SemiconfinedWavefun
public import Papers.arxiv_2302_12673.WignerTransform
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

import PaperLib.Analysis.SpecialFunctions.BesselBetaTransform
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Semiconfined Harmonic Oscillator Ground-State Wigner Distribution

This module formalizes the phase-space Wigner quasiprobability distribution of the semiconfined
harmonic oscillator with position-dependent effective mass, the divergence of the formal
untruncated half-line kernel vs. the finite-support interval reductions, and the complete closed
chain of ground-state (`n = 0`) Maclaurin–Beta, Gamma, Pochhammer, regularized `₀F₁`, and Bessel
`J_{ν + 1/2}` representations from Section 3 of S. M. Nagiyev, A. M. Jafarova, and E. I. Jafarov,
*The Wigner function of a semiconfined harmonic oscillator model with a position-dependent
effective mass*, J. Math. Phys. **65** (2024), `arXiv:2302.12673v2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_12673.semiconfinedWigner` (`_def`, `_of_le`),
  `im_semiconfinedWigner_eq_zero`, `semiconfinedWigner_neg_p`, `norm_semiconfinedWigner_le`:
  semiconfined Wigner distribution, vanishing on `x ≤ -a`, reality, momentum parity, and uniform
  bound `‖W_n^g(p, x)‖ ≤ (π ħ)⁻¹`.
* `Papers.arxiv_2302_12673.not_integrableOn_untruncatedWignerKernel_Ioi`,
  `semiconfinedWigner_eq_integral_x'`, `semiconfinedWigner_eq_integral_y`,
  `semiconfinedWigner_eq_intervalIntegral_t`: divergence of the naive untruncated half-line
  integral on `(-a / 2, ∞)` and exact compact-interval reductions on `[-2(x + a), 2(x + a)]`,
  `[-(x + a), x + a]`, and `[-1, 1]`.
* `Papers.arxiv_2302_12673.semiconfinedWigner_zero_prefactor_mul_sqrt_pi`,
  `semiconfinedWigner_zero_eq_intervalIntegral`, `semiconfinedWigner_zero_eq_tsum_integral`,
  `semiconfinedWigner_zero_eq_tsum_gamma`, `semiconfinedWigner_zero_eq_tsum_pochhammer`,
  `semiconfinedWigner_zero_eq_regularizedHGFun`, `semiconfinedWigner_zero_eq_hgf_tsum`,
  `semiconfinedWigner_zero_eq_besselJ_abs`, `semiconfinedWigner_zero_eq_besselJ`,
  `semiconfinedWigner_zero_zeroField_eq_besselJ_abs`,
  `semiconfinedWigner_zero_zeroField_eq_besselJ`, `semiconfinedWigner_witness_zero`: Legendre
  duplication prefactor reduction and exact ground-state representations via `₀F₁` and
  `J_{ν + 1/2}`.

## Source correspondence

* `smn_amj_eij_wigner_jmp_v2.tex` (`arXiv:2302.12673v2`,
  Section 3, lines 192–331):
  * Naive half-line divergence prose (lines 192 & 210) —
    `not_integrableOn_untruncatedWignerKernel_Ioi`.
  * `\label{wigf-1}`–`\label{wigf-4}` (lines 197–228) — `semiconfinedWigner`,
    `semiconfinedWigner_def`, `semiconfinedWigner_of_le`, `im_semiconfinedWigner_eq_zero`,
    `semiconfinedWigner_neg_p`, `norm_semiconfinedWigner_le`,
    `semiconfinedWigner_eq_integral_x'`, `semiconfinedWigner_eq_integral_y`,
    `semiconfinedWigner_eq_intervalIntegral_t`.
  * `\label{wigfg0-1}` (line 235), `\label{wigfg0-11}`–`\label{wigfg0-14}` (lines 248–297),
    `\label{wigfg0-2}` (line 314), `\label{pbm1}` (line 321), and `\label{wigf00-2}` (line 328) —
    `semiconfinedWigner_zero_prefactor_mul_sqrt_pi`,
    `semiconfinedWigner_zero_eq_intervalIntegral`, `semiconfinedWigner_zero_eq_tsum_integral`,
    `semiconfinedWigner_zero_eq_tsum_gamma`, `semiconfinedWigner_zero_eq_tsum_pochhammer`,
    `semiconfinedWigner_zero_eq_regularizedHGFun`, `semiconfinedWigner_zero_eq_hgf_tsum`,
    `semiconfinedWigner_zero_eq_besselJ_abs`, `semiconfinedWigner_zero_eq_besselJ`,
    `semiconfinedWigner_zero_zeroField_eq_besselJ_abs`,
    `semiconfinedWigner_zero_zeroField_eq_besselJ`, `semiconfinedWigner_witness_zero`.

## Formalization Notes

* Line 325 of `smn_amj_eij_wigner_jmp_v2.tex` (`arXiv:2302.12673v2`)
  writes that for $g = 0$ "the parameter $g_0$ becomes zero". By line 182
  ($g_0 = \sqrt{1 + 2 x_0 / a}$, $x_0 = g / (m_0 \omega^2)$), $g = 0$ gives $g_0 = 1$
  (lines 185, 363), and `\label{wigf00-2}` (line 329) uses $g_0 = 1$, not $g_0 = 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_12673

open MeasureTheory Complex Real Set Filter
open scoped Nat Topology ENNReal

/-! ### Semiconfined Wigner Distribution and Bounded-Support Integral Reductions -/

/-- Wigner quasiprobability distribution `W_n^g(p, x)` of the `n`-th stationary state of the
semiconfined harmonic oscillator. -/
def semiconfinedWigner (m₀ ω ħ a g : ℝ) (n : ℕ) (p x : ℝ) : ℂ :=
  wignerFunction ħ (fun y ↦ (semiconfinedWavefun m₀ ω ħ a g n y : ℂ)) p x

/-- Unfolding formula for `semiconfinedWigner`. -/
theorem semiconfinedWigner_def (m₀ ω ħ a g : ℝ) (n : ℕ) (p x : ℝ) :
    semiconfinedWigner m₀ ω ħ a g n p x =
      wignerFunction ħ (fun y ↦ (semiconfinedWavefun m₀ ω ħ a g n y : ℂ)) p x := by rfl

/-- On the wall region `x ≤ -a`, `semiconfinedWigner m₀ ω ħ a g n p x` vanishes identically. -/
theorem semiconfinedWigner_of_le (m₀ ω ħ a g : ℝ) (n : ℕ) (p : ℝ) {x : ℝ} (hx : x ≤ -a) :
    semiconfinedWigner m₀ ω ħ a g n p x = 0 := by
  rw [semiconfinedWigner_def, wignerFunction_def]
  have hint (x' : ℝ) :
      starRingEnd ℂ ((semiconfinedWavefun m₀ ω ħ a g n (x - x' / 2) : ℝ) : ℂ) *
        ((semiconfinedWavefun m₀ ω ħ a g n (x + x' / 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((p : ℂ) * (x' : ℂ) / (ħ : ℂ))) = 0 := by
    rcases le_total 0 x' with hx' | hx' <;>
      [rw [semiconfinedWavefun_of_le m₀ ω ħ a g n (x := x - x' / 2) (by linarith)];
       rw [semiconfinedWavefun_of_le m₀ ω ħ a g n (x := x + x' / 2) (by linarith)]] <;> simp
  simp_rw [hint]; simp

/-- The semiconfined Wigner distribution is real-valued (`im = 0`). -/
theorem im_semiconfinedWigner_eq_zero (m₀ ω ħ a g : ℝ) (n : ℕ) (p x : ℝ) :
    (semiconfinedWigner m₀ ω ħ a g n p x).im = 0 :=
  im_wignerFunction_eq_zero ħ _ p x

/-- Evenness of `semiconfinedWigner` in momentum `p`. -/
theorem semiconfinedWigner_neg_p (m₀ ω ħ a g : ℝ) (n : ℕ) (p x : ℝ) :
    semiconfinedWigner m₀ ω ħ a g n (-p) x = semiconfinedWigner m₀ ω ħ a g n p x :=
  wignerFunction_neg_p_of_real ħ (fun _ ↦ Complex.ofReal_im _) p x

section PosWigner

variable {m₀ ω ħ a : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hħ : 0 < ħ) (ha : 0 < a)
include hm₀ hω hħ ha

/-- Uniform phase-space bound `‖W_n^g(p, x)‖ ≤ (π ħ)⁻¹`. -/
theorem norm_semiconfinedWigner_le {g : ℝ} (hg : 0 < 1 + 2 * (g / (m₀ * ω ^ 2)) / a) (n : ℕ)
    (p x : ℝ) : ‖semiconfinedWigner m₀ ω ħ a g n p x‖ ≤ (Real.pi * ħ)⁻¹ :=
  norm_wignerFunction_le_of_norm_sq_eq_one hħ
    (memLp_semiconfinedWavefun hm₀ hω hħ ha g n)
    (integral_norm_sq_semiconfinedWavefun hm₀ hω hħ ha hg n) p x

/-- On the half-line `(-a / 2, ∞)`, the formal untruncated ground-state Wigner kernel (omitting
the upper support cutoff `y ≤ x + a` forced by the vanishing of `ψ_0^{gSC}(x - y)` on
`x - y ≤ -a`) is not Lebesgue integrable for any `m₀, ω, ħ, a > 0`, `p : ℝ`, and `-a < x`. -/
theorem not_integrableOn_untruncatedWignerKernel_Ioi (p : ℝ) {x : ℝ} (hx : -a < x) :
    ¬ IntegrableOn
      (fun y : ℝ ↦
        Complex.exp (-2 * Complex.I * ((p : ℂ) / (ħ : ℂ)) * (y : ℂ)) *
          (((|(x + a) ^ 2 - y ^ 2| ^ semiconfinedNu m₀ ω ħ a : ℝ)) : ℂ))
      (Set.Ioi (-a / 2)) volume := by
  intro hint
  have hν := semiconfinedNu_pos hm₀ hω hħ ha
  have hxa : 0 < x + a := by linarith
  let B : ℝ := max (-a / 2) (x + a + 1)
  have hnorm := (hint.mono_set (Ioi_subset_Ioi (le_max_left (-a / 2) (x + a + 1)))).norm
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi B) volume := by
    refine Integrable.mono' hnorm aestronglyMeasurable_const ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_
    have hy_gt : x + a + 1 < y := lt_of_le_of_lt (le_max_right _ _) (mem_Ioi.mp hy)
    have hdiff : 1 ≤ y ^ 2 - (x + a) ^ 2 := by nlinarith
    have habs : 1 ≤ |(x + a) ^ 2 - y ^ 2| := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact hdiff
    have hrpow : 1 ≤ |(x + a) ^ 2 - y ^ 2| ^ semiconfinedNu m₀ ω ħ a :=
      Real.one_le_rpow habs hν.le
    have hexp : ‖Complex.exp (-2 * Complex.I * ((p : ℂ) / (ħ : ℂ)) * (y : ℂ))‖ = 1 := by
      rw [show -2 * Complex.I * ((p : ℂ) / (ħ : ℂ)) * (y : ℂ) =
        ((-2 * (p / ħ) * y : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [Real.norm_eq_abs, abs_one, norm_mul, hexp, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact hrpow
  rw [integrableOn_const_iff] at h1
  rcases h1 with hzero | hlt
  · simp at hzero
  · rw [Real.volume_Ioi] at hlt
    exact lt_irrefl ⊤ hlt

/-- Shifted-`x'` bounded-interval representation of `semiconfinedWigner` on `-a < x` over
`[-2 * (x + a), 2 * (x + a)]`. -/
theorem semiconfinedWigner_eq_integral_x' (g : ℝ) (n : ℕ) (p : ℝ) {x : ℝ} (hx : -a < x) :
    semiconfinedWigner m₀ ω ħ a g n p x =
      (((semiconfinedFieldNorm m₀ ω ħ a g n) ^ 2 / (2 * Real.pi * ħ) *
          Real.exp (-2 * semiconfinedFieldFactor m₀ ω a g *
            semiconfinedScale m₀ ω ħ a * (x + a)) : ℝ) : ℂ) *
        ∫ x' in (-2 * (x + a))..(2 * (x + a)),
          Complex.exp (-Complex.I * ((p : ℂ) / (ħ : ℂ)) * (x' : ℂ)) *
            (((((x + a) ^ 2 - x' ^ 2 / 4) ^ semiconfinedNu m₀ ω ħ a) *
              (Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a) n).eval
                (2 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a *
                  (x - x' / 2 + a)) *
              (Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a) n).eval
                (2 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a *
                  (x + x' / 2 + a)) : ℝ) : ℂ) := by
  have hν := semiconfinedNu_pos hm₀ hω hħ ha
  set ν := semiconfinedNu m₀ ω ħ a; set s := semiconfinedScale m₀ ω ħ a
  set g₀ := semiconfinedFieldFactor m₀ ω a g; set C := semiconfinedFieldNorm m₀ ω ħ a g n
  have hle : -2 * (x + a) ≤ 2 * (x + a) := by linarith
  have hsupp : ∀ x' ∉ Ioo (-2 * (x + a)) (2 * (x + a)),
      starRingEnd ℂ ((semiconfinedWavefun m₀ ω ħ a g n (x - x' / 2) : ℝ) : ℂ) *
        ((semiconfinedWavefun m₀ ω ħ a g n (x + x' / 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((p : ℂ) * (x' : ℂ) / (ħ : ℂ))) = 0 := by
    intro x' hx'; rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx'
    rcases hx' with h1 | h2 <;>
      [rw [semiconfinedWavefun_of_le m₀ ω ħ a g n (x := x + x' / 2) (by linarith)];
       rw [semiconfinedWavefun_of_le m₀ ω ħ a g n (x := x - x' / 2) (by linarith)]] <;> simp
  rw [semiconfinedWigner_def, wignerFunction_def,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hle]
  change _ = ((C ^ 2 / (2 * Real.pi * ħ) * Real.exp (-2 * g₀ * s * (x + a)) : ℝ) : ℂ) * _
  conv_rhs => rw [show ((C ^ 2 / (2 * Real.pi * ħ) * Real.exp (-2 * g₀ * s * (x + a)) : ℝ) :
      ℂ) = ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ * ((C ^ 2 * Real.exp (-2 * g₀ * s * (x + a)) : ℝ) :
      ℂ) by push_cast; ring, mul_assoc, ← intervalIntegral.integral_const_mul ((C ^ 2 *
      Real.exp (-2 * g₀ * s * (x + a)) : ℝ) : ℂ)]
  congr 1; refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x' hx' ↦ ?_)
  rw [uIoc_of_le hle] at hx'
  by_cases hright : x' = 2 * (x + a)
  · subst hright
    rw [semiconfinedWavefun_of_le m₀ ω ħ a g n (x := x - 2 * (x + a) / 2) (by linarith)]
    simp [ν, Real.zero_rpow hν.ne', show (x + a) ^ 2 - (2 * (x + a)) ^ 2 / 4 = 0 by ring]
  · have hm : -a < x - x' / 2 := by linarith [lt_of_le_of_ne hx'.2 hright]
    have hp : -a < x + x' / 2 := by linarith [hx'.1]
    rw [semiconfinedWavefun_of_gt n hm, semiconfinedWavefun_of_gt n hp, Complex.conj_ofReal,
      show -Complex.I * ((p : ℂ) * (x' : ℂ) / (ħ : ℂ)) =
        -Complex.I * ((p : ℂ) / (ħ : ℂ)) * (x' : ℂ) by ring]
    push_cast [← show (x - x' / 2 + a) ^ ν * (x + x' / 2 + a) ^ ν = ((x + a) ^ 2 - x' ^ 2 / 4) ^ ν
        by rw [← Real.mul_rpow (by linarith) (by linarith)]; congr 1; ring,
      ← show Real.exp (-s * g₀ * (x - x' / 2 + a)) * Real.exp (-s * g₀ * (x + x' / 2 + a)) =
        Real.exp (-2 * g₀ * s * (x + a)) by rw [← Real.exp_add]; congr 1; ring]
    simp only [ν, s, g₀, C]; ring_nf

/-- Half-shift `y = x' / 2` integral representation of `semiconfinedWigner` on `[-(x + a), x + a]`.
-/
theorem semiconfinedWigner_eq_integral_y (g : ℝ) (n : ℕ) (p : ℝ) {x : ℝ} (hx : -a < x) :
    semiconfinedWigner m₀ ω ħ a g n p x =
      (((semiconfinedFieldNorm m₀ ω ħ a g n) ^ 2 / (Real.pi * ħ) *
          Real.exp (-2 * semiconfinedFieldFactor m₀ ω a g *
            semiconfinedScale m₀ ω ħ a * (x + a)) : ℝ) : ℂ) *
        ∫ y in (-(x + a))..(x + a),
          Complex.exp (-2 * Complex.I * ((p : ℂ) / (ħ : ℂ)) * (y : ℂ)) *
            (((((x + a) ^ 2 - y ^ 2) ^ semiconfinedNu m₀ ω ħ a) *
              (Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a) n).eval
                (2 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a *
                  (x + a - y)) *
              (Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a) n).eval
                (2 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a *
                  (x + a + y)) : ℝ) : ℂ) := by
  rw [semiconfinedWigner_eq_integral_x' hm₀ hω hħ ha g n p hx]
  set ν := semiconfinedNu m₀ ω ħ a; set s := semiconfinedScale m₀ ω ħ a
  set g₀ := semiconfinedFieldFactor m₀ ω a g; set C := semiconfinedFieldNorm m₀ ω ħ a g n
  let F : ℝ → ℂ := fun x' ↦ Complex.exp (-Complex.I * ((p : ℂ) / (ħ : ℂ)) * (x' : ℂ)) *
    (((((x + a) ^ 2 - x' ^ 2 / 4) ^ ν) *
      (Polynomial.genLaguerre ℝ (2 * ν) n).eval (2 * g₀ * s * (x - x' / 2 + a)) *
      (Polynomial.genLaguerre ℝ (2 * ν) n).eval (2 * g₀ * s * (x + x' / 2 + a)) : ℝ) : ℂ)
  have hcov := congrArg ((2 : ℂ) * ·) (intervalIntegral.integral_comp_mul_left F
    (two_ne_zero : (2 : ℝ) ≠ 0) (a := -(x + a)) (b := x + a))
  rw [mul_neg, ← neg_mul, Complex.real_smul, ← mul_assoc,
    show (2 : ℂ) * (((2 : ℝ)⁻¹ : ℝ) : ℂ) = 1 by norm_num, one_mul] at hcov
  change ((C ^ 2 / (2 * Real.pi * ħ) * Real.exp (-2 * g₀ * s * (x + a)) : ℝ) : ℂ) *
    ∫ x' in (-2 * (x + a))..(2 * (x + a)), F x' = _
  rw [← hcov, ← mul_assoc, show ((C ^ 2 / (2 * Real.pi * ħ) *
    Real.exp (-2 * g₀ * s * (x + a)) : ℝ) : ℂ) * (2 : ℂ) =
      ((C ^ 2 / (Real.pi * ħ) * Real.exp (-2 * g₀ * s * (x + a)) : ℝ) : ℂ) by
    push_cast; field_simp [Real.pi_ne_zero, hħ.ne']]
  congr 1; refine intervalIntegral.integral_congr fun y _ ↦ ?_; dsimp only [F]
  rw [show (2 * y) ^ 2 / 4 = y ^ 2 by ring, show x - 2 * y / 2 + a = x + a - y by ring,
    show x + 2 * y / 2 + a = x + a + y by ring, show -Complex.I * ((p : ℂ) / (ħ : ℂ)) *
      ((2 * y : ℝ) : ℂ) = -2 * Complex.I * ((p : ℂ) / (ħ : ℂ)) * (y : ℂ) by push_cast; ring]

/-- Rescaled `t = y / (x + a)` interval integral representation of `semiconfinedWigner` on
`[-1, 1]`. -/
theorem semiconfinedWigner_eq_intervalIntegral_t (g : ℝ) (n : ℕ) (p : ℝ) {x : ℝ}
    (hx : -a < x) :
    semiconfinedWigner m₀ ω ħ a g n p x =
      (((semiconfinedFieldNorm m₀ ω ħ a g n) ^ 2 / (Real.pi * ħ) *
          (x + a) ^ (2 * semiconfinedNu m₀ ω ħ a + 1) *
          Real.exp (-2 * semiconfinedFieldFactor m₀ ω a g *
            semiconfinedScale m₀ ω ħ a * (x + a)) : ℝ) : ℂ) *
        ∫ t in (-1 : ℝ)..1,
          Complex.exp (-2 * Complex.I * ((p : ℂ) / (ħ : ℂ)) * ((x + a : ℝ) : ℂ) * (t : ℂ)) *
            ((((1 - t ^ 2) ^ semiconfinedNu m₀ ω ħ a) *
              (Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a) n).eval
                (2 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a *
                  (x + a) * (1 - t)) *
              (Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a) n).eval
                (2 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a *
                  (x + a) * (1 + t)) : ℝ) : ℂ) := by
  have hxa : 0 < x + a := by linarith
  rw [semiconfinedWigner_eq_integral_y hm₀ hω hħ ha g n p hx]
  set ν := semiconfinedNu m₀ ω ħ a; set s := semiconfinedScale m₀ ω ħ a
  set g₀ := semiconfinedFieldFactor m₀ ω a g; set C := semiconfinedFieldNorm m₀ ω ħ a g n
  let G : ℝ → ℂ := fun y ↦ Complex.exp (-2 * Complex.I * ((p : ℂ) / (ħ : ℂ)) * (y : ℂ)) *
    (((((x + a) ^ 2 - y ^ 2) ^ ν) *
      (Polynomial.genLaguerre ℝ (2 * ν) n).eval (2 * g₀ * s * (x + a - y)) *
      (Polynomial.genLaguerre ℝ (2 * ν) n).eval (2 * g₀ * s * (x + a + y)) : ℝ) : ℂ)
  have hcov := congrArg (((x + a : ℝ) : ℂ) * ·) (intervalIntegral.integral_comp_mul_left G
    hxa.ne' (a := -1) (b := 1))
  rw [mul_neg_one, mul_one, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hxa.ne', Complex.ofReal_one, one_mul] at hcov
  change ((C ^ 2 / (Real.pi * ħ) * Real.exp (-2 * g₀ * s * (x + a)) : ℝ) : ℂ) *
    ∫ y in (-(x + a))..(x + a), G y = _
  rw [← hcov]
  conv_lhs => rw [← intervalIntegral.integral_const_mul (((x + a : ℝ) : ℂ))]
  conv_rhs => rw [show ((C ^ 2 / (Real.pi * ħ) * (x + a) ^ (2 * ν + 1) * Real.exp (-2 * g₀ * s *
      (x + a)) : ℝ) : ℂ) = ((C ^ 2 / (Real.pi * ħ) * Real.exp (-2 * g₀ * s * (x + a)) : ℝ) : ℂ) *
      (((x + a) ^ (2 * ν + 1) : ℝ) : ℂ) by push_cast; ring, mul_assoc,
    ← intervalIntegral.integral_const_mul (((x + a) ^ (2 * ν + 1) : ℝ) : ℂ)]
  congr 1; refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  have hrpow : ((x + a) ^ 2 - ((x + a) * t) ^ 2) ^ ν = (x + a) ^ (2 * ν) * (1 - t ^ 2) ^ ν := by
    rw [show (x + a) ^ 2 - ((x + a) * t) ^ 2 = (x + a) ^ 2 * (1 - t ^ 2) by ring,
      Real.mul_rpow (sq_nonneg _) (by nlinarith [ht.1, ht.2]), ← Real.rpow_two (x + a),
      ← Real.rpow_mul hxa.le]
  dsimp only [G]
  rw [hrpow, show 2 * g₀ * s * (x + a - (x + a) * t) = 2 * g₀ * s * (x + a) * (1 - t) by ring,
    show 2 * g₀ * s * (x + a + (x + a) * t) = 2 * g₀ * s * (x + a) * (1 + t) by ring,
    show -2 * Complex.I * ((p : ℂ) / (ħ : ℂ)) * (((x + a) * t : ℝ) : ℂ) =
      -2 * Complex.I * ((p : ℂ) / (ħ : ℂ)) * ((x + a : ℝ) : ℂ) * (t : ℂ) by push_cast; ring,
    mul_left_comm ((x + a : ℝ) : ℂ), ← Complex.ofReal_mul (x + a), ← mul_assoc (x + a),
    ← mul_assoc (x + a), ← mul_assoc (x + a), show (x + a) * (x + a) ^ (2 * ν) =
      (x + a) ^ (2 * ν + 1) by nth_rw 1 [← Real.rpow_one (x + a)]; rw [← Real.rpow_add hxa,
        add_comm 1 _]]
  push_cast; ring

end PosWigner

/-! ### Ground-State Wigner Distribution: Series, Hypergeometric, and Bessel Forms -/

private lemma hasSum_intervalIntegral_cexp_mul_one_sub_sq_rpow {ν : ℝ} (hν : -1 < ν) (z : ℝ) :
    HasSum (fun k : ℕ ↦ ((Complex.I * (z : ℂ)) ^ k / (k.factorial : ℂ)) *
        ((∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ν * t ^ k : ℝ) : ℂ))
      (∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * (z : ℂ) * (t : ℂ)) *
        (((1 - t ^ 2) ^ ν : ℝ) : ℂ)) := by
  have hw : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ ν) (Ioo (-1) 1) := by
    simpa only [add_sub_cancel_right] using
      TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := ν + 1) (by linarith)
  have hw_uIoc : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ ν) (uIoc (-1) 1) :=
    (uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).symm ▸ hw.congr_set_ae Ioo_ae_eq_Ioc.symm
  let F : ℕ → ℝ → ℂ := fun k t ↦
    ((Complex.I * (z : ℂ) * (t : ℂ)) ^ k / (k.factorial : ℂ)) * (((1 - t ^ 2) ^ ν : ℝ) : ℂ)
  let bound : ℕ → ℝ → ℝ := fun k t ↦ (|z| ^ k / (k.factorial : ℝ)) * (1 - t ^ 2) ^ ν
  refine (intervalIntegral.hasSum_integral_of_dominated_convergence (F := F) bound
    (fun k ↦ ((by fun_prop : Continuous fun t : ℝ ↦ (Complex.I * (z : ℂ) * (t : ℂ)) ^ k /
      (k.factorial : ℂ)).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hw_uIoc.aestronglyMeasurable))
    (fun k ↦ ae_of_all _ fun t ht ↦ by
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have h1t : 0 ≤ (1 - t ^ 2) ^ ν := Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
      have hzt : (|z| * |t|) ^ k ≤ |z| ^ k := by
        rw [mul_pow]; exact mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ⟨ht.1.le, ht.2⟩))
      dsimp only [F, bound]; simp only [norm_mul, norm_div, norm_pow, Complex.norm_I, one_mul,
        Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs, abs_of_nonneg h1t]; gcongr)
    (ae_of_all _ fun _ _ ↦ (Real.summable_pow_div_factorial |z|).mul_right _)
    (by
      rw [show (fun t ↦ ∑' k, bound k t) = fun t ↦ (∑' k : ℕ, |z| ^ k / (k.factorial : ℝ)) *
        (1 - t ^ 2) ^ ν from funext fun _ ↦ tsum_mul_right]
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 hw).const_mul _)
    (ae_of_all _ fun t _ ↦ by
      simpa [Complex.exp_eq_exp_ℂ] using (NormedSpace.expSeries_div_hasSum_exp
        (Complex.I * (z : ℂ) * (t : ℂ))).mul_right (((1 - t ^ 2) ^ ν : ℝ) : ℂ))).congr_fun
    fun k ↦ ?_
  rw [show F k = fun t : ℝ ↦ ((Complex.I * (z : ℂ)) ^ k / (k.factorial : ℂ)) *
      ((((1 - t ^ 2) ^ ν * t ^ k : ℝ) : ℂ)) by ext t; dsimp only [F]; rw [mul_pow]; push_cast; ring,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]

private lemma intervalIntegral_cexp_neg_two_eq (ν p ħ x a : ℝ) :
    ∫ t in (-1 : ℝ)..1, Complex.exp (-2 * Complex.I * ((p : ℂ) / (ħ : ℂ)) *
        ((x + a : ℝ) : ℂ) * (t : ℂ)) * (((1 - t ^ 2) ^ ν : ℝ) : ℂ) =
      ∫ t in (-1 : ℝ)..1, ((((1 : ℝ) ^ 2 - t ^ 2) ^ (ν + 1 - 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-2 * (p / ħ) * (x + a) : ℝ) : ℂ) * (t : ℂ)) :=
  intervalIntegral.integral_congr fun t _ ↦ by
    rw [one_pow, add_sub_cancel_right, mul_comm]; congr 2; push_cast; ring

section GroundState

variable {m₀ ω ħ a : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hħ : 0 < ħ) (ha : 0 < a)
include hm₀ hω hħ ha

/-- Ground-state (`n = 0`) interval-integral formula on `[-1, 1]`. -/
theorem semiconfinedWigner_zero_eq_intervalIntegral (g p : ℝ) {x : ℝ} (hx : -a < x) :
    semiconfinedWigner m₀ ω ħ a g 0 p x =
      (((semiconfinedFieldNorm m₀ ω ħ a g 0) ^ 2 / (Real.pi * ħ) *
          (x + a) ^ (2 * semiconfinedNu m₀ ω ħ a + 1) *
          Real.exp (-2 * semiconfinedFieldFactor m₀ ω a g *
            semiconfinedScale m₀ ω ħ a * (x + a)) : ℝ) : ℂ) *
        ∫ t in (-1 : ℝ)..1,
          Complex.exp (-2 * Complex.I * ((p : ℂ) / (ħ : ℂ)) * ((x + a : ℝ) : ℂ) * (t : ℂ)) *
            (((1 - t ^ 2) ^ semiconfinedNu m₀ ω ħ a : ℝ) : ℂ) := by
  rw [semiconfinedWigner_eq_intervalIntegral_t hm₀ hω hħ ha g 0 p hx]
  simp only [Polynomial.genLaguerre_zero, Polynomial.eval_one, mul_one]

/-- Ground-state moment series obtained by Maclaurin expansion of the exponential on `[-1, 1]`. -/
theorem semiconfinedWigner_zero_eq_tsum_integral (g p : ℝ) {x : ℝ} (hx : -a < x) :
    semiconfinedWigner m₀ ω ħ a g 0 p x =
      (((semiconfinedFieldNorm m₀ ω ħ a g 0) ^ 2 / (Real.pi * ħ) *
          (x + a) ^ (2 * semiconfinedNu m₀ ω ħ a + 1) *
          Real.exp (-2 * semiconfinedFieldFactor m₀ ω a g *
            semiconfinedScale m₀ ω ħ a * (x + a)) : ℝ) : ℂ) *
        ∑' k : ℕ,
          ((-2 * Complex.I * ((p : ℂ) / (ħ : ℂ)) * ((x + a : ℝ) : ℂ)) ^ k /
            (k.factorial : ℂ)) *
            ((∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ semiconfinedNu m₀ ω ħ a * t ^ k : ℝ) : ℂ) := by
  have hν := semiconfinedNu_pos hm₀ hω hħ ha
  have hhas := hasSum_intervalIntegral_cexp_mul_one_sub_sq_rpow (by linarith : -1 <
    semiconfinedNu m₀ ω ħ a) (-2 * (p / ħ) * (x + a))
  have harg : Complex.I * ((-2 * (p / ħ) * (x + a) : ℝ) : ℂ) =
      -2 * Complex.I * ((p : ℂ) / (ħ : ℂ)) * ((x + a : ℝ) : ℂ) := by push_cast; ring
  rw [semiconfinedWigner_zero_eq_intervalIntegral hm₀ hω hħ ha g p hx,
    intervalIntegral.integral_congr fun t _ ↦ by rw [← harg], ← hhas.tsum_eq]
  congr 1; exact tsum_congr fun k ↦ by rw [harg]

/-- Ground-state even-moment Gamma series after eliminating odd moments. -/
theorem semiconfinedWigner_zero_eq_tsum_gamma (g p : ℝ) {x : ℝ} (hx : -a < x) :
    semiconfinedWigner m₀ ω ħ a g 0 p x =
      (((semiconfinedFieldNorm m₀ ω ħ a g 0) ^ 2 / (Real.pi * ħ) *
          Real.Gamma (semiconfinedNu m₀ ω ħ a + 1) *
          (x + a) ^ (2 * semiconfinedNu m₀ ω ħ a + 1) *
          Real.exp (-2 * semiconfinedFieldFactor m₀ ω a g *
            semiconfinedScale m₀ ω ħ a * (x + a)) : ℝ) : ℂ) *
        ∑' m : ℕ,
          ((-2 * Complex.I * ((p : ℂ) / (ħ : ℂ)) * ((x + a : ℝ) : ℂ)) ^ (2 * m) /
            ((2 * m).factorial : ℂ)) *
            ((Real.Gamma ((m : ℝ) + 1 / 2) /
              Real.Gamma (semiconfinedNu m₀ ω ħ a + (m : ℝ) + 3 / 2) : ℝ) : ℂ) := by
  have hν := semiconfinedNu_pos hm₀ hω hħ ha; set ν := semiconfinedNu m₀ ω ħ a
  have harg : Complex.I * ((-2 * (p / ħ) * (x + a) : ℝ) : ℂ) =
      -2 * Complex.I * ((p : ℂ) / (ħ : ℂ)) * ((x + a : ℝ) : ℂ) := by push_cast; ring
  have hodd : ∀ k ∉ range (fun m : ℕ ↦ 2 * m),
      ((Complex.I * ((-2 * (p / ħ) * (x + a) : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) *
        ((∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ν * t ^ k : ℝ) : ℂ) = 0 := by
    intro k hk; rw [Real.integral_one_sub_sq_rpow_mul_pow (by linarith)]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact absurd ⟨m, two_mul m⟩ hk
    · simp [show (1 + (-1 : ℝ) ^ (2 * m + 1)) / 2 = 0 by
        rw [pow_add, pow_mul, neg_one_sq, one_pow]; ring]
  have heven : HasSum (fun m : ℕ ↦ (Real.Gamma (ν + 1) : ℂ) *
      (((-2 * Complex.I * ((p : ℂ) / (ħ : ℂ)) * ((x + a : ℝ) : ℂ)) ^ (2 * m) /
          ((2 * m).factorial : ℂ)) *
        ((Real.Gamma ((m : ℝ) + 1 / 2) / Real.Gamma (ν + (m : ℝ) + 3 / 2) : ℝ) : ℂ)))
      (∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * ((-2 * (p / ħ) * (x + a) : ℝ) : ℂ) *
        (t : ℂ)) * (((1 - t ^ 2) ^ ν : ℝ) : ℂ)) :=
    (((mul_right_injective₀ two_ne_zero).hasSum_iff hodd).mpr
      (hasSum_intervalIntegral_cexp_mul_one_sub_sq_rpow (by linarith : -1 < ν)
        (-2 * (p / ħ) * (x + a)))).congr_fun fun m ↦ by
      dsimp only [Function.comp_apply]
      rw [Real.integral_one_sub_sq_rpow_mul_pow (by linarith),
        show (-1 : ℝ) ^ (2 * m) = 1 by rw [pow_mul, neg_one_sq, one_pow],
        show (1 + (1 : ℝ)) / 2 = 1 by norm_num, one_mul,
        show (↑(2 * m) + 1 : ℝ) / 2 = (m : ℝ) + 1 / 2 by push_cast; ring,
        show ν + (↑(2 * m) + 3 : ℝ) / 2 = ν + (m : ℝ) + 3 / 2 by push_cast; ring, harg]
      push_cast; ring
  rw [semiconfinedWigner_zero_eq_intervalIntegral hm₀ hω hħ ha g p hx,
    intervalIntegral.integral_congr fun t _ ↦ by rw [← harg], ← heven.tsum_eq, tsum_mul_left,
    ← mul_assoc]; congr 1; push_cast; ring

/-- Ground-state Pochhammer series representation. -/
theorem semiconfinedWigner_zero_eq_tsum_pochhammer (g p : ℝ) {x : ℝ} (hx : -a < x) :
    semiconfinedWigner m₀ ω ħ a g 0 p x =
      (((semiconfinedFieldNorm m₀ ω ħ a g 0) ^ 2 / (Real.sqrt Real.pi * ħ) *
          (Real.Gamma (semiconfinedNu m₀ ω ħ a + 1) /
            Real.Gamma (semiconfinedNu m₀ ω ħ a + 3 / 2)) *
          (x + a) ^ (2 * semiconfinedNu m₀ ω ħ a + 1) *
          Real.exp (-2 * semiconfinedFieldFactor m₀ ω a g *
            semiconfinedScale m₀ ω ħ a * (x + a)) : ℝ) : ℂ) *
        ∑' m : ℕ,
          (((ascPochhammer ℝ m).eval (1 / 2) /
            (ascPochhammer ℝ m).eval (semiconfinedNu m₀ ω ħ a + 3 / 2) : ℝ) : ℂ) *
            ((-2 * Complex.I * ((p : ℂ) / (ħ : ℂ)) * ((x + a : ℝ) : ℂ)) ^ (2 * m) /
              ((2 * m).factorial : ℂ)) := by
  have hν := semiconfinedNu_pos hm₀ hω hħ ha
  rw [semiconfinedWigner_zero_eq_tsum_gamma hm₀ hω hħ ha g p hx]; set ν := semiconfinedNu m₀ ω ħ a
  simp_rw [show ∀ m : ℕ, ((-2 * Complex.I * ((p : ℂ) / (ħ : ℂ)) * ((x + a : ℝ) : ℂ)) ^ (2 * m) /
      ((2 * m).factorial : ℂ)) * ((Real.Gamma ((m : ℝ) + 1 / 2) /
        Real.Gamma (ν + (m : ℝ) + 3 / 2) : ℝ) : ℂ) = ((Real.sqrt Real.pi /
      Real.Gamma (ν + 3 / 2) : ℝ) : ℂ) * ((((ascPochhammer ℝ m).eval (1 / 2) /
        (ascPochhammer ℝ m).eval (ν + 3 / 2) : ℝ) : ℂ) * ((-2 * Complex.I * ((p : ℂ) / (ħ : ℂ)) *
        ((x + a : ℝ) : ℂ)) ^ (2 * m) / ((2 * m).factorial : ℂ))) from fun m ↦ by
    rw [Real.Gamma_add_half_div_Gamma (by linarith)]; push_cast; ring]
  rw [tsum_mul_left, ← mul_assoc, ← Complex.ofReal_mul]; congr 2
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [show (semiconfinedFieldNorm m₀ ω ħ a g 0) ^ 2 / (Real.pi * ħ) =
    (semiconfinedFieldNorm m₀ ω ħ a g 0) ^ 2 / ((Real.sqrt Real.pi * Real.sqrt Real.pi) * ħ) by
      rw [Real.mul_self_sqrt Real.pi_pos.le]]
  field_simp [hpi, hħ.ne']

/-- Legendre-duplication reduction of the ground-state Wigner normalization prefactor
`(C_0^{gSC})² / (π ħ) * (√π Γ(ν + 1))`. -/
theorem semiconfinedWigner_zero_prefactor_mul_sqrt_pi (g : ℝ) :
    (semiconfinedFieldNorm m₀ ω ħ a g 0) ^ 2 / (Real.pi * ħ) *
        (Real.sqrt Real.pi * Real.Gamma (semiconfinedNu m₀ ω ħ a + 1)) =
      2 / ħ * ((semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a) ^
        (2 * semiconfinedNu m₀ ω ħ a + 1) / Real.Gamma (semiconfinedNu m₀ ω ħ a + 1 / 2)) := by
  have hs := semiconfinedScale_pos hm₀ hω hħ ha; have hν := semiconfinedNu_pos hm₀ hω hħ ha
  have hg₀ : 0 ≤ semiconfinedFieldFactor m₀ ω a g := by
    rw [semiconfinedFieldFactor_def]; exact Real.sqrt_nonneg _
  set ν := semiconfinedNu m₀ ω ħ a; set s := semiconfinedScale m₀ ω ħ a
  set g₀ := semiconfinedFieldFactor m₀ ω a g
  rw [sq_semiconfinedFieldNorm hm₀ hω hħ ha g 0]
  simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add]
  have hdup := Real.Gamma_mul_Gamma_add_half (ν + 1 / 2)
  rw [show ν + 1 / 2 + 1 / 2 = ν + 1 by ring, show 2 * (ν + 1 / 2) = 2 * ν + 1 by ring,
    show 1 - (2 * ν + 1) = -(2 * ν) by ring, mul_assoc] at hdup
  rw [show (2 * s * g₀) ^ (2 * ν + 1) = (2 : ℝ) ^ (2 * ν + 1) * (g₀ * s) ^ (2 * ν + 1) by
      rw [show 2 * s * g₀ = 2 * (g₀ * s) by ring, Real.mul_rpow zero_le_two (mul_nonneg hg₀ hs.le)],
    eq_div_of_mul_eq (by positivity) hdup.symm, show (2 : ℝ) ^ (2 * ν + 1) * (g₀ * s) ^
        (2 * ν + 1) * (1 / (Real.Gamma (ν + 1 / 2) * Real.Gamma (ν + 1) / ((2 : ℝ) ^ (-(2 * ν)) *
        Real.sqrt Real.pi))) / (Real.pi * ħ) * (Real.sqrt Real.pi * Real.Gamma (ν + 1)) =
      ((2 : ℝ) ^ (2 * ν + 1) * (2 : ℝ) ^ (-(2 * ν))) * (Real.sqrt Real.pi * Real.sqrt Real.pi) /
        Real.pi * (g₀ * s) ^ (2 * ν + 1) / (ħ * Real.Gamma (ν + 1 / 2)) by
      field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < ν + 1 / 2)).ne',
        (Real.Gamma_pos_of_pos (by positivity : 0 < ν + 1)).ne',
        (Real.rpow_pos_of_pos two_pos _).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
        Real.pi_ne_zero, hħ.ne'],
    ← Real.rpow_add two_pos, show 2 * ν + 1 + -(2 * ν) = 1 by ring, Real.rpow_one,
    Real.mul_self_sqrt Real.pi_pos.le, mul_div_cancel_right₀ _ Real.pi_ne_zero]; ring

/-- Unconditional regularized hypergeometric closed form of the ground-state Wigner distribution
valid for all `p : ℝ` and `-a < x`. -/
theorem semiconfinedWigner_zero_eq_regularizedHGFun (g p : ℝ) {x : ℝ} (hx : -a < x) :
    semiconfinedWigner m₀ ω ħ a g 0 p x =
      ((2 / ħ * ((semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a) ^
          (2 * semiconfinedNu m₀ ω ħ a + 1) /
          Real.Gamma (semiconfinedNu m₀ ω ħ a + 1 / 2)) *
          (x + a) ^ (2 * semiconfinedNu m₀ ω ħ a + 1) *
          Real.exp (-2 * semiconfinedFieldFactor m₀ ω a g *
            semiconfinedScale m₀ ω ħ a * (x + a)) : ℝ) : ℂ) *
        Complex.regularizedHGFun 0 {(semiconfinedNu m₀ ω ħ a + 3 / 2 : ℂ)}
           (-(p * (x + a) / ħ : ℂ) ^ 2) := by
  have hν := semiconfinedNu_pos hm₀ hω hħ ha
  rw [semiconfinedWigner_zero_eq_intervalIntegral hm₀ hω hħ ha g p hx,
    intervalIntegral_cexp_neg_two_eq, Real.integral_sq_sub_sq_rpow_mul_cexp_regularized (a := 1)
      (β := semiconfinedNu m₀ ω ħ a + 1) one_pos (by linarith) (-2 * (p / ħ) * (x + a)),
    Real.one_rpow, mul_one, Complex.ofReal_one, one_mul,
    show ((semiconfinedNu m₀ ω ħ a + 1 : ℝ) : ℂ) + 1 / 2 =
      (semiconfinedNu m₀ ω ħ a + 3 / 2 : ℂ) by push_cast; ring,
    show -(((-2 * (p / ħ) * (x + a) : ℝ) : ℂ) / 2) ^ 2 = -(p * (x + a) / ħ : ℂ) ^ 2 by
      push_cast; ring, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [mul_right_comm _ _ (Real.sqrt Real.pi * _), mul_right_comm _ ((x + a) ^ _) _,
    semiconfinedWigner_zero_prefactor_mul_sqrt_pi hm₀ hω hħ ha g]

/-- Ground-state `₀F₁` hypergeometric power-series representation. -/
theorem semiconfinedWigner_zero_eq_hgf_tsum (g p : ℝ) {x : ℝ} (hx : -a < x) :
    semiconfinedWigner m₀ ω ħ a g 0 p x =
      ((2 / ħ * ((semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a) ^
          (2 * semiconfinedNu m₀ ω ħ a + 1) /
            (Real.Gamma (semiconfinedNu m₀ ω ħ a + 3 / 2) *
              Real.Gamma (semiconfinedNu m₀ ω ħ a + 1 / 2))) *
          (x + a) ^ (2 * semiconfinedNu m₀ ω ħ a + 1) *
          Real.exp (-2 * semiconfinedFieldFactor m₀ ω a g *
            semiconfinedScale m₀ ω ħ a * (x + a)) : ℝ) : ℂ) *
        ((∑' m : ℕ, (-(p * (x + a) / ħ) ^ 2) ^ m /
          ((ascPochhammer ℝ m).eval (semiconfinedNu m₀ ω ħ a + 3 / 2) *
            (m.factorial : ℝ)) : ℝ) : ℂ) := by
  have hν := semiconfinedNu_pos hm₀ hω hħ ha
  have hG : Real.Gamma (semiconfinedNu m₀ ω ħ a + 3 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hreg_eq : Complex.regularizedHGFun 0 {(semiconfinedNu m₀ ω ħ a + 3 / 2 : ℂ)}
        (-(p * (x + a) / ħ : ℂ) ^ 2) =
      ((Complex.regularizedHGFun 0 {((semiconfinedNu m₀ ω ħ a + 3 / 2 : ℝ) : ℂ)}
        ((-(p * (x + a) / ħ) ^ 2 : ℝ) : ℂ)).re : ℂ) := by
    rw [show (semiconfinedNu m₀ ω ħ a + 3 / 2 : ℂ) = ((semiconfinedNu m₀ ω ħ a + 3 / 2 : ℝ) : ℂ)
        by push_cast; rfl,
      show -(p * (x + a) / ħ : ℂ) ^ 2 = ((-(p * (x + a) / ħ) ^ 2 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ext rfl ((Complex.regularizedHGFun_zero_singleton_ofReal_im _ _).trans
      (Complex.ofReal_im _).symm)
  have hhas : HasSum (fun m : ℕ ↦ (Real.Gamma (semiconfinedNu m₀ ω ħ a + 3 / 2))⁻¹ *
      ((-(p * (x + a) / ħ) ^ 2) ^ m /
        ((ascPochhammer ℝ m).eval (semiconfinedNu m₀ ω ħ a + 3 / 2) * (m.factorial : ℝ))))
      (Complex.regularizedHGFun 0 {((semiconfinedNu m₀ ω ħ a + 3 / 2 : ℝ) : ℂ)}
        ((-(p * (x + a) / ħ) ^ 2 : ℝ) : ℂ)).re :=
    (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re _ _).congr_fun fun m ↦ by
      rw [(div_eq_iff hG).mp (Real.Gamma_add_nat_div_Gamma_eq (n := m) _ fun k _ ↦ by
        linarith [k.cast_nonneg (α := ℝ)])]; ring
  rw [semiconfinedWigner_zero_eq_regularizedHGFun hm₀ hω hħ ha g p hx, hreg_eq, ← hhas.tsum_eq,
    tsum_mul_left, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1; ring

/-- Ground-state Bessel closed form (`|p|` variant) valid for every `p ≠ 0` and `-a < x`. -/
theorem semiconfinedWigner_zero_eq_besselJ_abs (g : ℝ) {p x : ℝ} (hp : p ≠ 0) (hx : -a < x) :
    semiconfinedWigner m₀ ω ħ a g 0 p x =
      ((2 * ħ ^ (semiconfinedNu m₀ ω ħ a - 1 / 2) *
          ((semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a) ^
              (2 * semiconfinedNu m₀ ω ħ a + 1) /
            Real.Gamma (semiconfinedNu m₀ ω ħ a + 1 / 2)) *
          Real.exp (-2 * semiconfinedFieldFactor m₀ ω a g *
            semiconfinedScale m₀ ω ħ a * (x + a)) *
          ((x + a) / |p|) ^ (semiconfinedNu m₀ ω ħ a + 1 / 2) *
           Real.besselJ (semiconfinedNu m₀ ω ħ a + 1 / 2) (2 * (|p| / ħ) * (x + a)) : ℝ) : ℂ) := by
  have hν := semiconfinedNu_pos hm₀ hω hħ ha; set ν := semiconfinedNu m₀ ω ħ a
  set s := semiconfinedScale m₀ ω ħ a; set g₀ := semiconfinedFieldFactor m₀ ω a g
  have hxa : 0 < x + a := by linarith
  have hpabs : 0 < |p| := abs_pos.mpr hp
  have hlam : -2 * (p / ħ) * (x + a) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) (div_ne_zero hp hħ.ne')) hxa.ne'
  rw [semiconfinedWigner_zero_eq_intervalIntegral hm₀ hω hħ ha g p hx,
    intervalIntegral_cexp_neg_two_eq, Real.integral_sq_sub_sq_rpow_mul_cexp_abs (a := 1)
      (β := ν + 1) one_pos (by linarith) hlam, ← Complex.ofReal_mul]; congr 1
  have habs_lam : |-2 * (p / ħ) * (x + a)| = 2 * (|p| / ħ) * (x + a) := by
    rw [abs_mul, abs_mul, abs_neg, abs_two, abs_div, abs_of_pos hħ, abs_of_pos hxa]
  rw [show ν + 1 - 1 / 2 = ν + 1 / 2 by ring,
    show 2 * 1 / |-2 * (p / ħ) * (x + a)| = ħ / (|p| * (x + a)) by
      rw [habs_lam]; field_simp [hħ.ne', hpabs.ne', hxa.ne'],
    habs_lam, one_mul, Real.div_rpow hħ.le (mul_nonneg hpabs.le hxa.le),
    Real.mul_rpow hpabs.le hxa.le]
  rw [show (semiconfinedFieldNorm m₀ ω ħ a g 0) ^ 2 / (Real.pi * ħ) * (x + a) ^ (2 * ν + 1) *
        Real.exp (-2 * g₀ * s * (x + a)) * (Real.sqrt Real.pi * Real.Gamma (ν + 1) *
          (ħ ^ (ν + 1 / 2) / (|p| ^ (ν + 1 / 2) * (x + a) ^ (ν + 1 / 2))) *
          Real.besselJ (ν + 1 / 2) (2 * (|p| / ħ) * (x + a))) =
      ((semiconfinedFieldNorm m₀ ω ħ a g 0) ^ 2 / (Real.pi * ħ) *
          (Real.sqrt Real.pi * Real.Gamma (ν + 1))) * (ħ ^ (ν + 1 / 2) / |p| ^ (ν + 1 / 2)) *
        ((x + a) ^ (2 * ν + 1) / (x + a) ^ (ν + 1 / 2)) * Real.exp (-2 * g₀ * s * (x + a)) *
        Real.besselJ (ν + 1 / 2) (2 * (|p| / ħ) * (x + a)) by ring,
    semiconfinedWigner_zero_prefactor_mul_sqrt_pi hm₀ hω hħ ha g, ← Real.rpow_sub hxa,
    show 2 * ν + 1 - (ν + 1 / 2) = ν + 1 / 2 by ring,
    show 2 / ħ * ((g₀ * s) ^ (2 * ν + 1) / Real.Gamma (ν + 1 / 2)) *
        (ħ ^ (ν + 1 / 2) / |p| ^ (ν + 1 / 2)) * (x + a) ^ (ν + 1 / 2) *
        Real.exp (-2 * g₀ * s * (x + a)) * Real.besselJ (ν + 1 / 2) (2 * (|p| / ħ) * (x + a)) =
      2 * (ħ ^ (ν + 1 / 2) / ħ) * ((g₀ * s) ^ (2 * ν + 1) / Real.Gamma (ν + 1 / 2)) *
        Real.exp (-2 * g₀ * s * (x + a)) * ((x + a) ^ (ν + 1 / 2) / |p| ^ (ν + 1 / 2)) *
        Real.besselJ (ν + 1 / 2) (2 * (|p| / ħ) * (x + a)) by ring,
    ← Real.rpow_sub_one hħ.ne', show ν + 1 / 2 - 1 = ν - 1 / 2 by ring,
    ← Real.div_rpow hxa.le hpabs.le]

/-- Ground-state Bessel closed form for `0 < p` and `-a < x`. -/
theorem semiconfinedWigner_zero_eq_besselJ (g : ℝ) {p x : ℝ} (hp : 0 < p) (hx : -a < x) :
    semiconfinedWigner m₀ ω ħ a g 0 p x =
      ((2 * ħ ^ (semiconfinedNu m₀ ω ħ a - 1 / 2) *
          ((semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a) ^
              (2 * semiconfinedNu m₀ ω ħ a + 1) /
            Real.Gamma (semiconfinedNu m₀ ω ħ a + 1 / 2)) *
          Real.exp (-2 * semiconfinedFieldFactor m₀ ω a g *
            semiconfinedScale m₀ ω ħ a * (x + a)) *
          ((x + a) / p) ^ (semiconfinedNu m₀ ω ħ a + 1 / 2) *
          Real.besselJ (semiconfinedNu m₀ ω ħ a + 1 / 2) (2 * (p / ħ) * (x + a)) : ℝ) : ℂ) := by
  simpa [abs_of_pos hp] using semiconfinedWigner_zero_eq_besselJ_abs hm₀ hω hħ ha g hp.ne' hx

/-- Zero-field (`g = 0`) ground-state Bessel closed form (`|p|` variant) for `p ≠ 0` and
`-a < x`. -/
theorem semiconfinedWigner_zero_zeroField_eq_besselJ_abs {p x : ℝ} (hp : p ≠ 0) (hx : -a < x) :
    semiconfinedWigner m₀ ω ħ a 0 0 p x =
      ((2 * ħ ^ (semiconfinedNu m₀ ω ħ a - 1 / 2) *
          (semiconfinedScale m₀ ω ħ a ^ (2 * semiconfinedNu m₀ ω ħ a + 1) /
            Real.Gamma (semiconfinedNu m₀ ω ħ a + 1 / 2)) *
          Real.exp (-2 * semiconfinedScale m₀ ω ħ a * (x + a)) *
          ((x + a) / |p|) ^ (semiconfinedNu m₀ ω ħ a + 1 / 2) *
          Real.besselJ (semiconfinedNu m₀ ω ħ a + 1 / 2) (2 * (|p| / ħ) * (x + a)) : ℝ) : ℂ) := by
  simpa [semiconfinedFieldFactor_zero] using
    semiconfinedWigner_zero_eq_besselJ_abs hm₀ hω hħ ha 0 hp hx

/-- Zero-field (`g = 0`) ground-state Bessel closed form for `0 < p` and `-a < x`. -/
theorem semiconfinedWigner_zero_zeroField_eq_besselJ {p x : ℝ} (hp : 0 < p) (hx : -a < x) :
    semiconfinedWigner m₀ ω ħ a 0 0 p x =
      ((2 * ħ ^ (semiconfinedNu m₀ ω ħ a - 1 / 2) *
          (semiconfinedScale m₀ ω ħ a ^ (2 * semiconfinedNu m₀ ω ħ a + 1) /
            Real.Gamma (semiconfinedNu m₀ ω ħ a + 1 / 2)) *
          Real.exp (-2 * semiconfinedScale m₀ ω ħ a * (x + a)) *
          ((x + a) / p) ^ (semiconfinedNu m₀ ω ħ a + 1 / 2) *
          Real.besselJ (semiconfinedNu m₀ ω ħ a + 1 / 2) (2 * (p / ħ) * (x + a)) : ℝ) : ℂ) := by
  simpa [semiconfinedFieldFactor_zero] using
    semiconfinedWigner_zero_eq_besselJ hm₀ hω hħ ha 0 hp hx

end GroundState

/-! ### Non-Vacuity Witness (`m₀ = 1, ω = 1, ħ = 1, a = 2, g = 0`) -/

/-- Non-vacuity witness: at `m₀ = 1, ω = 1, ħ = 1, a = 2, g = 0`, the ground-state Wigner
function (`ν = 4`, `λ₀² a = 2`) evaluates explicitly via `J_{9/2}` and satisfies `‖W‖ ≤ π⁻¹`. -/
theorem semiconfinedWigner_witness_zero {p x : ℝ} (hp : 0 < p) (hx : -2 < x) :
    semiconfinedWigner 1 1 1 2 0 0 p x =
      ((2 * ((2 : ℝ) ^ (9 : ℝ) / Real.Gamma (9 / 2)) * Real.exp (-4 * (x + 2)) *
          ((x + 2) / p) ^ (9 / 2 : ℝ) * Real.besselJ (9 / 2) (2 * p * (x + 2)) : ℝ) : ℂ) ∧
      ‖semiconfinedWigner 1 1 1 2 0 0 p x‖ ≤ Real.pi⁻¹ := by
  have hbound : ‖semiconfinedWigner 1 1 1 2 0 0 p x‖ ≤ Real.pi⁻¹ := by
    simpa using norm_semiconfinedWigner_le one_pos one_pos one_pos two_pos (by norm_num) 0 p x
  refine ⟨?_, hbound⟩
  have hw := semiconfinedWigner_zero_zeroField_eq_besselJ one_pos one_pos one_pos two_pos hp hx
  rw [show semiconfinedNu 1 1 1 2 = 4 by norm_num [semiconfinedNu_def],
    show semiconfinedScale 1 1 1 2 = 2 by norm_num [semiconfinedScale_def],
    Real.one_rpow, mul_one, div_one] at hw
  rw [hw]; congr 1; norm_num

end Papers.arxiv_2302_12673

end
