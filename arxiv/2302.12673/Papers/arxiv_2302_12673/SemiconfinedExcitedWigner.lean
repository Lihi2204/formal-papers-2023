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

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.BaileyProduct
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Papers.arxiv_2302_12673.SemiconfinedGroundWigner
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

import PaperLib.Analysis.SpecialFunctions.BesselBetaTransform

/-!
# Semiconfined Harmonic Oscillator Excited-State Wigner Distribution

This module formalizes the exact analytical phase-space Wigner quasiprobability distribution for
arbitrary excited stationary states (`n : ℕ`) of the semiconfined quantum harmonic oscillator with
position-dependent effective mass, both in the presence and in the absence of a homogeneous
external field, from Section 3 of S. M. Nagiyev, A. M. Jafarova, and E. I. Jafarov, *The Wigner
function of a semiconfined harmonic oscillator model with a position-dependent effective mass*,
J. Math. Phys. **65** (2024), `arXiv:2302.12673v5`, under standard Lean axioms.

Starting from the compact-interval representation on `[-1, 1]`, we apply Bailey's product formula
for generalized Laguerre polynomials of equal degree and index `2ν`, interchange finite summation
and integration, and evaluate each Beta–Fourier integral both unconditionally in momentum `p : ℝ`
via regularized `₀F₁` hypergeometric functions and in closed Bessel–Laguerre form via
`J_{ν + k + 1/2}` for `p ≠ 0` and `0 < p`.

## Main declarations

* `Papers.arxiv_2302_12673.semiconfined_laguerre_product_eq_sum`: Bailey product expansion for
  `L_n^{(2ν)}(u) L_n^{(2ν)}(v)` with semiconfinement index `2ν = 2 λ₀² a² > 0`.
* `Papers.arxiv_2302_12673.semiconfinedWigner_eq_intervalIntegral_bailey`,
  `semiconfinedWigner_eq_sum_intervalIntegral`: substitution of Bailey's Laguerre product into the
  `[-1, 1]` Wigner integral and interchange of integration with finite summation.
* `Papers.arxiv_2302_12673.semiconfinedWigner_eq_sum_regularizedHGFun`,
  `semiconfinedWigner_zeroField_eq_sum_regularizedHGFun`: unconditional finite hypergeometric sums
  valid for all `p : ℝ` and `-a < x` (with external field `g` and at zero field `g = 0`).
* `Papers.arxiv_2302_12673.semiconfinedWigner_eq_sum_besselJ_abs`,
  `semiconfinedWigner_eq_sum_besselJ`: exact excited-state Bessel–Laguerre finite-sum
  representations under an external homogeneous field (`|p|` form for `p ≠ 0` and direct form for
  `0 < p`).
* `Papers.arxiv_2302_12673.semiconfinedWigner_zeroField_eq_sum_besselJ_abs`,
  `semiconfinedWigner_zeroField_eq_sum_besselJ`: zero-field (`g = 0`) excited-state Bessel–Laguerre
  finite-sum representations.
* `Papers.arxiv_2302_12673.semiconfinedWigner_zero_consistency`,
  `semiconfinedWigner_witness_one`: algebraic `n = 0` reduction to the ground-state Bessel formula
  and concrete `n = 1` first-excited-state witness at `m₀ = 1, ω = 1, ħ = 1, a = 2, g = 0`.

## Source correspondence

* `smn_amj_eij_wigner_jmp_v2.tex` (`arXiv:2302.12673v5`,
  Section 3, lines 332–371):
  * `\label{pr-lp}` (line 336) — `semiconfined_laguerre_product_eq_sum`.
  * `\label{wigf-5}` (lines 342–345) — `semiconfinedWigner_eq_intervalIntegral_bailey`.
  * `\label{wigf-6}` (lines 350–353) — `semiconfinedWigner_eq_sum_intervalIntegral`.
  * `\label{wigf-7}` (lines 358–361, via `\label{pbm1}` at line 321) —
    `semiconfinedWigner_eq_sum_regularizedHGFun`, `semiconfinedWigner_eq_sum_besselJ_abs`,
    `semiconfinedWigner_eq_sum_besselJ`, `semiconfinedWigner_zero_consistency`.
  * `\label{wigf-8}` (lines 366–369) — `semiconfinedWigner_zeroField_eq_sum_regularizedHGFun`,
    `semiconfinedWigner_zeroField_eq_sum_besselJ_abs`,
    `semiconfinedWigner_zeroField_eq_sum_besselJ`, `semiconfinedWigner_witness_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_12673

open MeasureTheory Complex Real Set Filter
open scoped Nat Topology

/-! ### Auxiliary Integrability, Exponent, and Prefactor Lemmas -/

private lemma intervalIntegrable_cexp_mul_one_sub_sq_rpow {r : ℝ} (hr : 0 ≤ r) (c : ℂ) :
    IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) * (((1 - t ^ 2) ^ r : ℝ) : ℂ))
      volume (-1) 1 := by
  have hcont_rpow : Continuous fun t : ℝ ↦ (1 - t ^ 2) ^ r :=
    (by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2).rpow_const fun _ ↦ Or.inr hr
  have hcont : Continuous fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) * (((1 - t ^ 2) ^ r : ℝ) : ℂ) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (c * (t : ℂ))).mul
      (Complex.continuous_ofReal.comp hcont_rpow)
  exact hcont.intervalIntegrable (-1) 1

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume (-1) 1) :
    (∫ t in (-1 : ℝ)..1, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in (-1 : ℝ)..1, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hfj : IntervalIntegrable (f j) volume (-1) 1 := hf j (Finset.mem_insert_self j s)
    have hfs : ∀ i ∈ s, IntervalIntegrable (f i) volume (-1) 1 :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume (-1) 1 := by
      rw [show (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, f i by ext t; simp]
      exact IntervalIntegrable.sum s hfs
    simp_rw [Finset.sum_insert hj]
    rw [intervalIntegral.integral_add hfj hsum, ih hfs]

private lemma one_sub_sq_rpow_mul_pow {ν : ℝ} (hν : 0 < ν) {t : ℝ} (ht : t ∈ uIcc (-1 : ℝ) 1)
    (k : ℕ) :
    (1 - t ^ 2) ^ ν * (1 - t ^ 2) ^ k = (1 - t ^ 2) ^ (ν + (k : ℝ)) := by
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  by_cases ht0 : 1 - t ^ 2 = 0
  · rw [ht0, Real.zero_rpow hν.ne', zero_mul, Real.zero_rpow (by positivity)]
  · rw [Real.rpow_add (lt_of_le_of_ne (by nlinarith [ht.1, ht.2]) (Ne.symm ht0)),
      Real.rpow_natCast]

private lemma intervalIntegral_cexp_neg_two_add_nat_eq (ν : ℝ) (k : ℕ) (p ħ x a : ℝ) :
    ∫ t in (-1 : ℝ)..1,
        Complex.exp (-2 * Complex.I * ((p : ℂ) / (ħ : ℂ)) * ((x + a : ℝ) : ℂ) * (t : ℂ)) *
          (((1 - t ^ 2) ^ (ν + (k : ℝ)) : ℝ) : ℂ) =
      ∫ t in (-1 : ℝ)..1,
        ((((1 : ℝ) ^ 2 - t ^ 2) ^ ((ν + (k : ℝ) + 1) - 1) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((-2 * (p / ħ) * (x + a) : ℝ) : ℂ) * (t : ℂ)) :=
  intervalIntegral.integral_congr fun t _ ↦ by
    rw [one_pow, add_sub_cancel_right, mul_comm]
    congr 2
    push_cast
    ring

private lemma sq_semiconfinedFieldNorm_mul_gamma_div_factorial {m₀ ω ħ a : ℝ} (hm₀ : 0 < m₀)
    (hω : 0 < ω) (hħ : 0 < ħ) (ha : 0 < a) (g : ℝ) (n : ℕ) :
    (semiconfinedFieldNorm m₀ ω ħ a g n) ^ 2 *
        (Real.Gamma ((n : ℝ) + 2 * semiconfinedNu m₀ ω ħ a + 1) / (n.factorial : ℝ)) =
      (semiconfinedFieldNorm m₀ ω ħ a g 0) ^ 2 *
        Real.Gamma (2 * semiconfinedNu m₀ ω ħ a + 1) := by
  have hν := semiconfinedNu_pos hm₀ hω hħ ha
  have hΓn : Real.Gamma ((n : ℝ) + 2 * semiconfinedNu m₀ ω ħ a + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hΓ0 : Real.Gamma (2 * semiconfinedNu m₀ ω ħ a + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [sq_semiconfinedFieldNorm hm₀ hω hħ ha g n, sq_semiconfinedFieldNorm hm₀ hω hħ ha g 0]
  simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add]
  field_simp

private lemma gamma_ratio_eq_pochhammer_ratio {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    Real.Gamma (2 * ν + 1) / Real.Gamma ((k : ℝ) + 2 * ν + 1) *
        Real.Gamma (ν + (k : ℝ) + 1) =
      Real.Gamma (ν + 1) *
        ((ascPochhammer ℝ k).eval (ν + 1) / (ascPochhammer ℝ k).eval (2 * ν + 1)) := by
  have hΓ1 : Real.Gamma (ν + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hΓ2 : Real.Gamma (2 * ν + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hΓ2k : Real.Gamma ((k : ℝ) + 2 * ν + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hp1 := Real.Gamma_add_nat_div_Gamma_eq (n := k) (ν + 1) fun j h ↦ by
    linarith [j.cast_nonneg (α := ℝ)]
  have hp2 := Real.Gamma_add_nat_div_Gamma_eq (n := k) (2 * ν + 1) fun j h ↦ by
    linarith [j.cast_nonneg (α := ℝ)]
  rw [show ν + 1 + (k : ℝ) = ν + (k : ℝ) + 1 by ring] at hp1
  rw [show 2 * ν + 1 + (k : ℝ) = (k : ℝ) + 2 * ν + 1 by ring] at hp2
  rw [← hp1, ← hp2]
  field_simp

private lemma excited_summand_prefactor_eq {m₀ ω ħ a : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hħ : 0 < ħ) (ha : 0 < a) (g x : ℝ) (n k : ℕ) :
    ((semiconfinedFieldNorm m₀ ω ħ a g n) ^ 2 / (Real.pi * ħ) *
        Real.exp (-2 * semiconfinedFieldFactor m₀ ω a g *
          semiconfinedScale m₀ ω ħ a * (x + a)) *
        (x + a) ^ (2 * semiconfinedNu m₀ ω ħ a + 1) *
        (Real.Gamma ((n : ℝ) + 2 * semiconfinedNu m₀ ω ħ a + 1) / (n.factorial : ℝ))) *
      ((2 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a * (x + a)) ^ (2 * k) /
        ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + 2 * semiconfinedNu m₀ ω ħ a + 1))) *
      (Real.sqrt Real.pi * Real.Gamma (semiconfinedNu m₀ ω ħ a + (k : ℝ) + 1)) =
    (2 / ħ * ((semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a) ^
        (2 * semiconfinedNu m₀ ω ħ a + 1) /
        Real.Gamma (semiconfinedNu m₀ ω ħ a + 1 / 2)) *
        (x + a) ^ (2 * semiconfinedNu m₀ ω ħ a + 1) *
        Real.exp (-2 * semiconfinedFieldFactor m₀ ω a g *
          semiconfinedScale m₀ ω ħ a * (x + a))) *
      (((2 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a * (x + a)) ^ (2 * k) /
          (k.factorial : ℝ)) *
        ((ascPochhammer ℝ k).eval (semiconfinedNu m₀ ω ħ a + 1) /
          (ascPochhammer ℝ k).eval (2 * semiconfinedNu m₀ ω ħ a + 1))) := by
  set ν := semiconfinedNu m₀ ω ħ a; set s := semiconfinedScale m₀ ω ħ a
  set g₀ := semiconfinedFieldFactor m₀ ω a g
  have hnorm := sq_semiconfinedFieldNorm_mul_gamma_div_factorial hm₀ hω hħ ha g n
  have hpoch := gamma_ratio_eq_pochhammer_ratio (semiconfinedNu_pos hm₀ hω hħ ha) k
  have hpref := semiconfinedWigner_zero_prefactor_mul_sqrt_pi hm₀ hω hħ ha g
  calc
    _ = (((semiconfinedFieldNorm m₀ ω ħ a g n) ^ 2 *
            (Real.Gamma ((n : ℝ) + 2 * ν + 1) / (n.factorial : ℝ))) / (Real.pi * ħ)) *
          (Real.exp (-2 * g₀ * s * (x + a)) * (x + a) ^ (2 * ν + 1)) *
          ((2 * g₀ * s * (x + a)) ^ (2 * k) / (k.factorial : ℝ)) * Real.sqrt Real.pi *
          (1 / Real.Gamma ((k : ℝ) + 2 * ν + 1) * Real.Gamma (ν + (k : ℝ) + 1)) := by ring
    _ = (((semiconfinedFieldNorm m₀ ω ħ a g 0) ^ 2 / (Real.pi * ħ) *
            (Real.sqrt Real.pi * Real.Gamma (ν + 1))) *
          (x + a) ^ (2 * ν + 1) * Real.exp (-2 * g₀ * s * (x + a))) *
          (((2 * g₀ * s * (x + a)) ^ (2 * k) / (k.factorial : ℝ)) *
            ((ascPochhammer ℝ k).eval (ν + 1) / (ascPochhammer ℝ k).eval (2 * ν + 1))) := by
        rw [hnorm]
        linear_combination ((semiconfinedFieldNorm m₀ ω ħ a g 0) ^ 2 / (Real.pi * ħ)) *
          (Real.exp (-2 * g₀ * s * (x + a)) * (x + a) ^ (2 * ν + 1)) *
          ((2 * g₀ * s * (x + a)) ^ (2 * k) / (k.factorial : ℝ)) * Real.sqrt Real.pi * hpoch
    _ = _ := by rw [hpref]

/-! ### Excited-State Semiconfined Wigner Distribution -/

section ExcitedState

variable {m₀ ω ħ a : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hħ : 0 < ħ) (ha : 0 < a)
include hm₀ hω hħ ha

/-- Bailey product expansion for two generalized Laguerre polynomials of degree `n` and
semiconfinement parameter `2 * semiconfinedNu m₀ ω ħ a`. -/
theorem semiconfined_laguerre_product_eq_sum (n : ℕ) (u v : ℝ) :
    (Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a) n).eval u *
        (Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a) n).eval v =
      (Real.Gamma ((n : ℝ) + 2 * semiconfinedNu m₀ ω ħ a + 1) / (n.factorial : ℝ)) *
        ∑ k ∈ Finset.range (n + 1),
          ((u * v) ^ k /
              ((k.factorial : ℝ) *
                Real.Gamma ((k : ℝ) + 2 * semiconfinedNu m₀ ω ħ a + 1))) *
            (Polynomial.genLaguerre ℝ
              (2 * semiconfinedNu m₀ ω ħ a + 2 * (k : ℝ)) (n - k)).eval (u + v) := by
  have hν := semiconfinedNu_pos hm₀ hω hħ ha
  exact Polynomial.genLaguerre_mul_genLaguerre_gamma_eq_sum (by linarith) n u v

/-- Compact-interval representation of `semiconfinedWigner` on `[-1, 1]` after expanding the
Laguerre product via Bailey's identity. -/
theorem semiconfinedWigner_eq_intervalIntegral_bailey (g : ℝ) (n : ℕ) (p : ℝ) {x : ℝ}
    (hx : -a < x) :
    semiconfinedWigner m₀ ω ħ a g n p x =
      (((semiconfinedFieldNorm m₀ ω ħ a g n) ^ 2 / (Real.pi * ħ) *
          Real.exp (-2 * semiconfinedFieldFactor m₀ ω a g *
            semiconfinedScale m₀ ω ħ a * (x + a)) *
          (x + a) ^ (2 * semiconfinedNu m₀ ω ħ a + 1) *
          (Real.Gamma ((n : ℝ) + 2 * semiconfinedNu m₀ ω ħ a + 1) /
            (n.factorial : ℝ)) : ℝ) : ℂ) *
        ∫ t in (-1 : ℝ)..1,
          Complex.exp (-2 * Complex.I * ((p : ℂ) / (ħ : ℂ)) * ((x + a : ℝ) : ℂ) * (t : ℂ)) *
            (((1 - t ^ 2) ^ semiconfinedNu m₀ ω ħ a *
              ∑ k ∈ Finset.range (n + 1),
                (2 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a *
                    (x + a)) ^ (2 * k) /
                  ((k.factorial : ℝ) *
                    Real.Gamma ((k : ℝ) + 2 * semiconfinedNu m₀ ω ħ a + 1)) *
                  (1 - t ^ 2) ^ k *
                  (Polynomial.genLaguerre ℝ
                    (2 * semiconfinedNu m₀ ω ħ a + 2 * (k : ℝ)) (n - k)).eval
                    (4 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a *
                      (x + a)) : ℝ) : ℂ) := by
  rw [semiconfinedWigner_eq_intervalIntegral_t hm₀ hω hħ ha g n p hx]
  set ν := semiconfinedNu m₀ ω ħ a
  set s := semiconfinedScale m₀ ω ħ a
  set g₀ := semiconfinedFieldFactor m₀ ω a g
  set C := semiconfinedFieldNorm m₀ ω ħ a g n
  let γ : ℝ := Real.Gamma ((n : ℝ) + 2 * ν + 1) / (n.factorial : ℝ)
  conv_rhs =>
    rw [show ((C ^ 2 / (Real.pi * ħ) * Real.exp (-2 * g₀ * s * (x + a)) *
          (x + a) ^ (2 * ν + 1) * γ : ℝ) : ℂ) =
        ((C ^ 2 / (Real.pi * ħ) * (x + a) ^ (2 * ν + 1) *
          Real.exp (-2 * g₀ * s * (x + a)) : ℝ) : ℂ) * (γ : ℂ) by push_cast; ring,
      mul_assoc, ← intervalIntegral.integral_const_mul (γ : ℂ)]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hbailey := semiconfined_laguerre_product_eq_sum hm₀ hω hħ ha n
    (2 * g₀ * s * (x + a) * (1 - t)) (2 * g₀ * s * (x + a) * (1 + t))
  have huv : (2 * g₀ * s * (x + a) * (1 - t)) * (2 * g₀ * s * (x + a) * (1 + t)) =
      (2 * g₀ * s * (x + a)) ^ 2 * (1 - t ^ 2) := by ring
  have hsum_arg : 2 * g₀ * s * (x + a) * (1 - t) + 2 * g₀ * s * (x + a) * (1 + t) =
      4 * g₀ * s * (x + a) := by ring
  rw [mul_assoc ((1 - t ^ 2) ^ ν), hbailey, huv, hsum_arg]
  have hsum_eq :
      (∑ k ∈ Finset.range (n + 1),
        (((2 * g₀ * s * (x + a)) ^ 2 * (1 - t ^ 2)) ^ k /
            ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + 2 * ν + 1))) *
          (Polynomial.genLaguerre ℝ (2 * ν + 2 * (k : ℝ)) (n - k)).eval
            (4 * g₀ * s * (x + a))) =
      ∑ k ∈ Finset.range (n + 1),
        (2 * g₀ * s * (x + a)) ^ (2 * k) /
          ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + 2 * ν + 1)) *
          (1 - t ^ 2) ^ k *
          (Polynomial.genLaguerre ℝ (2 * ν + 2 * (k : ℝ)) (n - k)).eval
            (4 * g₀ * s * (x + a)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← pow_mul]
    ring
  rw [hsum_eq]
  dsimp only [γ]
  push_cast
  ring

/-- Finite-sum representation of `semiconfinedWigner` after interchanging `[-1, 1]` integration
with the Bailey `k`-summation. -/
theorem semiconfinedWigner_eq_sum_intervalIntegral (g : ℝ) (n : ℕ) (p : ℝ) {x : ℝ}
    (hx : -a < x) :
    semiconfinedWigner m₀ ω ħ a g n p x =
      (((semiconfinedFieldNorm m₀ ω ħ a g n) ^ 2 / (Real.pi * ħ) *
          Real.exp (-2 * semiconfinedFieldFactor m₀ ω a g *
            semiconfinedScale m₀ ω ħ a * (x + a)) *
          (x + a) ^ (2 * semiconfinedNu m₀ ω ħ a + 1) *
          (Real.Gamma ((n : ℝ) + 2 * semiconfinedNu m₀ ω ħ a + 1) /
            (n.factorial : ℝ)) : ℝ) : ℂ) *
        ∑ k ∈ Finset.range (n + 1),
          (((2 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a *
              (x + a)) ^ (2 * k) /
            ((k.factorial : ℝ) *
              Real.Gamma ((k : ℝ) + 2 * semiconfinedNu m₀ ω ħ a + 1)) *
            (Polynomial.genLaguerre ℝ
              (2 * semiconfinedNu m₀ ω ħ a + 2 * (k : ℝ)) (n - k)).eval
              (4 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a *
                (x + a)) : ℝ) : ℂ) *
            ∫ t in (-1 : ℝ)..1,
              Complex.exp
                (-2 * Complex.I * ((p : ℂ) / (ħ : ℂ)) * ((x + a : ℝ) : ℂ) * (t : ℂ)) *
                (((1 - t ^ 2) ^ (semiconfinedNu m₀ ω ħ a + (k : ℝ)) : ℝ) : ℂ) := by
  have hν := semiconfinedNu_pos hm₀ hω hħ ha
  rw [semiconfinedWigner_eq_intervalIntegral_bailey hm₀ hω hħ ha g n p hx]
  set ν := semiconfinedNu m₀ ω ħ a
  set s := semiconfinedScale m₀ ω ħ a
  set g₀ := semiconfinedFieldFactor m₀ ω a g
  congr 1
  let c : ℂ := -2 * Complex.I * ((p : ℂ) / (ħ : ℂ)) * ((x + a : ℝ) : ℂ)
  let coeff : ℕ → ℝ := fun k ↦
    (2 * g₀ * s * (x + a)) ^ (2 * k) /
      ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + 2 * ν + 1)) *
      (Polynomial.genLaguerre ℝ (2 * ν + 2 * (k : ℝ)) (n - k)).eval (4 * g₀ * s * (x + a))
  have hcongr :
      ∫ t in (-1 : ℝ)..1,
        Complex.exp (c * (t : ℂ)) *
          (((1 - t ^ 2) ^ ν *
            ∑ k ∈ Finset.range (n + 1),
              (2 * g₀ * s * (x + a)) ^ (2 * k) /
                ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + 2 * ν + 1)) *
                (1 - t ^ 2) ^ k *
                (Polynomial.genLaguerre ℝ (2 * ν + 2 * (k : ℝ)) (n - k)).eval
                  (4 * g₀ * s * (x + a)) : ℝ) : ℂ) =
      ∫ t in (-1 : ℝ)..1,
        ∑ k ∈ Finset.range (n + 1),
          ((coeff k : ℝ) : ℂ) *
            (Complex.exp (c * (t : ℂ)) * (((1 - t ^ 2) ^ (ν + (k : ℝ)) : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Finset.mul_sum, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrpow := one_sub_sq_rpow_mul_pow hν ht k
    dsimp only [coeff]
    rw [show (1 - t ^ 2) ^ ν *
          ((2 * g₀ * s * (x + a)) ^ (2 * k) /
            ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + 2 * ν + 1)) *
            (1 - t ^ 2) ^ k *
            (Polynomial.genLaguerre ℝ (2 * ν + 2 * (k : ℝ)) (n - k)).eval
              (4 * g₀ * s * (x + a))) =
        ((2 * g₀ * s * (x + a)) ^ (2 * k) /
          ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + 2 * ν + 1)) *
          (Polynomial.genLaguerre ℝ (2 * ν + 2 * (k : ℝ)) (n - k)).eval
            (4 * g₀ * s * (x + a))) *
          ((1 - t ^ 2) ^ ν * (1 - t ^ 2) ^ k) by ring, hrpow]
    push_cast
    ring
  change ∫ t in (-1 : ℝ)..1, Complex.exp (c * (t : ℂ)) * _ = _
  rw [hcongr, intervalIntegral_finset_sum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
  · intro k _
    exact (intervalIntegrable_cexp_mul_one_sub_sq_rpow (by positivity) c).const_mul _

/-- Unconditional regularized `₀F₁` hypergeometric finite-sum representation of the excited-state
semiconfined Wigner distribution, valid for all `p : ℝ` and `-a < x`. -/
theorem semiconfinedWigner_eq_sum_regularizedHGFun (g : ℝ) (n : ℕ) (p : ℝ) {x : ℝ}
    (hx : -a < x) :
    semiconfinedWigner m₀ ω ħ a g n p x =
      ((2 / ħ * ((semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a) ^
          (2 * semiconfinedNu m₀ ω ħ a + 1) /
          Real.Gamma (semiconfinedNu m₀ ω ħ a + 1 / 2)) *
          (x + a) ^ (2 * semiconfinedNu m₀ ω ħ a + 1) *
          Real.exp (-2 * semiconfinedFieldFactor m₀ ω a g *
            semiconfinedScale m₀ ω ħ a * (x + a)) : ℝ) : ℂ) *
        ∑ k ∈ Finset.range (n + 1),
          ((((2 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a *
              (x + a)) ^ (2 * k) / (k.factorial : ℝ)) *
            ((ascPochhammer ℝ k).eval (semiconfinedNu m₀ ω ħ a + 1) /
              (ascPochhammer ℝ k).eval (2 * semiconfinedNu m₀ ω ħ a + 1)) *
            (Polynomial.genLaguerre ℝ
              (2 * semiconfinedNu m₀ ω ħ a + 2 * (k : ℝ)) (n - k)).eval
              (4 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a *
                (x + a)) : ℝ) : ℂ) *
          Complex.regularizedHGFun 0 {((semiconfinedNu m₀ ω ħ a + (k : ℝ) + 3 / 2 : ℝ) : ℂ)}
            (-(p * (x + a) / ħ : ℂ) ^ 2) := by
  have hν := semiconfinedNu_pos hm₀ hω hħ ha
  rw [semiconfinedWigner_eq_sum_intervalIntegral hm₀ hω hħ ha g n p hx, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral_cexp_neg_two_add_nat_eq,
    Real.integral_sq_sub_sq_rpow_mul_cexp_regularized (a := 1)
      (β := semiconfinedNu m₀ ω ħ a + (k : ℝ) + 1) one_pos (by positivity)
      (-2 * (p / ħ) * (x + a)),
    Real.one_rpow, mul_one, Complex.ofReal_one, one_mul,
    show ((semiconfinedNu m₀ ω ħ a + (k : ℝ) + 1 : ℝ) : ℂ) + 1 / 2 =
      ((semiconfinedNu m₀ ω ħ a + (k : ℝ) + 3 / 2 : ℝ) : ℂ) by push_cast; ring,
    show -(((-2 * (p / ħ) * (x + a) : ℝ) : ℂ) / 2) ^ 2 = -(p * (x + a) / ħ : ℂ) ^ 2 by
      push_cast; ring,
    ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  conv_rhs => rw [← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  have hpref := excited_summand_prefactor_eq hm₀ hω hħ ha g x n k
  linear_combination
    (Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a + 2 * (k : ℝ)) (n - k)).eval
      (4 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a * (x + a)) * hpref

/-- Zero-field (`g = 0`) unconditional regularized `₀F₁` hypergeometric finite-sum representation
of the excited-state semiconfined Wigner distribution, valid for all `p : ℝ` and `-a < x`. -/
theorem semiconfinedWigner_zeroField_eq_sum_regularizedHGFun (n : ℕ) (p : ℝ) {x : ℝ}
    (hx : -a < x) :
    semiconfinedWigner m₀ ω ħ a 0 n p x =
      ((2 / ħ * (semiconfinedScale m₀ ω ħ a ^ (2 * semiconfinedNu m₀ ω ħ a + 1) /
          Real.Gamma (semiconfinedNu m₀ ω ħ a + 1 / 2)) *
          (x + a) ^ (2 * semiconfinedNu m₀ ω ħ a + 1) *
          Real.exp (-2 * semiconfinedScale m₀ ω ħ a * (x + a)) : ℝ) : ℂ) *
        ∑ k ∈ Finset.range (n + 1),
          ((((2 * semiconfinedScale m₀ ω ħ a * (x + a)) ^ (2 * k) / (k.factorial : ℝ)) *
            ((ascPochhammer ℝ k).eval (semiconfinedNu m₀ ω ħ a + 1) /
              (ascPochhammer ℝ k).eval (2 * semiconfinedNu m₀ ω ħ a + 1)) *
            (Polynomial.genLaguerre ℝ
              (2 * semiconfinedNu m₀ ω ħ a + 2 * (k : ℝ)) (n - k)).eval
              (4 * semiconfinedScale m₀ ω ħ a * (x + a)) : ℝ) : ℂ) *
          Complex.regularizedHGFun 0 {((semiconfinedNu m₀ ω ħ a + (k : ℝ) + 3 / 2 : ℝ) : ℂ)}
            (-(p * (x + a) / ħ : ℂ) ^ 2) := by
  simpa [semiconfinedFieldFactor_zero] using
    semiconfinedWigner_eq_sum_regularizedHGFun hm₀ hω hħ ha 0 n p hx

/-- Exact Bessel–Laguerre finite-sum closed form (`|p|` variant) for the `n`-th excited-state
semiconfined Wigner distribution under an external homogeneous field, valid for all `p ≠ 0` and
`-a < x`. -/
theorem semiconfinedWigner_eq_sum_besselJ_abs (g : ℝ) (n : ℕ) {p x : ℝ} (hp : p ≠ 0)
    (hx : -a < x) :
    semiconfinedWigner m₀ ω ħ a g n p x =
      ((2 * ħ ^ (semiconfinedNu m₀ ω ħ a - 1 / 2) *
          ((semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a) ^
              (2 * semiconfinedNu m₀ ω ħ a + 1) /
            Real.Gamma (semiconfinedNu m₀ ω ħ a + 1 / 2)) *
          Real.exp (-2 * semiconfinedFieldFactor m₀ ω a g *
            semiconfinedScale m₀ ω ħ a * (x + a)) *
          ((x + a) / |p|) ^ (semiconfinedNu m₀ ω ħ a + 1 / 2) *
          ∑ k ∈ Finset.range (n + 1),
            ((2 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a) ^ (2 * k) /
                (k.factorial : ℝ)) *
              ((ascPochhammer ℝ k).eval (semiconfinedNu m₀ ω ħ a + 1) /
                (ascPochhammer ℝ k).eval (2 * semiconfinedNu m₀ ω ħ a + 1)) *
              (ħ * ((x + a) / |p|)) ^ k *
              Real.besselJ (semiconfinedNu m₀ ω ħ a + (k : ℝ) + 1 / 2)
                (2 * (|p| / ħ) * (x + a)) *
              (Polynomial.genLaguerre ℝ
                (2 * semiconfinedNu m₀ ω ħ a + 2 * (k : ℝ)) (n - k)).eval
                (4 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a *
                  (x + a)) : ℝ) : ℂ) := by
  have hν := semiconfinedNu_pos hm₀ hω hħ ha
  set ν := semiconfinedNu m₀ ω ħ a
  set s := semiconfinedScale m₀ ω ħ a
  set g₀ := semiconfinedFieldFactor m₀ ω a g
  have hxa : 0 < x + a := by linarith
  have hpabs : 0 < |p| := abs_pos.mpr hp
  have hlam : -2 * (p / ħ) * (x + a) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) (div_ne_zero hp hħ.ne')) hxa.ne'
  have habs_lam : |-2 * (p / ħ) * (x + a)| = 2 * (|p| / ħ) * (x + a) := by
    rw [abs_mul, abs_mul, abs_neg, abs_two, abs_div, abs_of_pos hħ, abs_of_pos hxa]
  rw [semiconfinedWigner_eq_sum_intervalIntegral hm₀ hω hħ ha g n p hx, Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral_cexp_neg_two_add_nat_eq,
    Real.integral_sq_sub_sq_rpow_mul_cexp_abs (a := 1) (β := ν + (k : ℝ) + 1)
      one_pos (by positivity) hlam,
    ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hpref := excited_summand_prefactor_eq hm₀ hω hħ ha g x n k
  have hrat_pos : 0 < ħ / (|p| * (x + a)) := by positivity
  have hrpow_lam :
      (2 * 1 / |-2 * (p / ħ) * (x + a)|) ^ (ν + (k : ℝ) + 1 - 1 / 2) =
        (ħ ^ (ν + 1 / 2) / (|p| ^ (ν + 1 / 2) * (x + a) ^ (ν + 1 / 2))) *
          (ħ / (|p| * (x + a))) ^ k := by
    rw [show 2 * 1 / |-2 * (p / ħ) * (x + a)| = ħ / (|p| * (x + a)) by
        rw [habs_lam]; field_simp [hħ.ne', hpabs.ne', hxa.ne'],
      show ν + (k : ℝ) + 1 - 1 / 2 = (ν + 1 / 2) + (k : ℝ) by ring,
      Real.rpow_add hrat_pos, Real.rpow_natCast,
      Real.div_rpow hħ.le (mul_nonneg hpabs.le hxa.le), Real.mul_rpow hpabs.le hxa.le]
  have hpow_xa :
      (2 * g₀ * s * (x + a)) ^ (2 * k) * (ħ / (|p| * (x + a))) ^ k =
        (2 * g₀ * s) ^ (2 * k) * (ħ * ((x + a) / |p|)) ^ k := by
    have hxak : (x + a) ^ k ≠ 0 := pow_ne_zero k hxa.ne'
    have hpk : |p| ^ k ≠ 0 := pow_ne_zero k hpabs.ne'
    rw [show 2 * k = k + k by omega, pow_add, pow_add, mul_pow (2 * g₀ * s), div_pow,
      mul_pow |p|, mul_pow ħ, div_pow]
    field_simp [hxak, hpk]
  have hout :
      2 / ħ * ((g₀ * s) ^ (2 * ν + 1) / Real.Gamma (ν + 1 / 2)) *
          (x + a) ^ (2 * ν + 1) *
          (ħ ^ (ν + 1 / 2) / (|p| ^ (ν + 1 / 2) * (x + a) ^ (ν + 1 / 2))) =
        2 * ħ ^ (ν - 1 / 2) * ((g₀ * s) ^ (2 * ν + 1) / Real.Gamma (ν + 1 / 2)) *
          ((x + a) / |p|) ^ (ν + 1 / 2) := by
    rw [show 2 / ħ * ((g₀ * s) ^ (2 * ν + 1) / Real.Gamma (ν + 1 / 2)) *
            (x + a) ^ (2 * ν + 1) *
            (ħ ^ (ν + 1 / 2) / (|p| ^ (ν + 1 / 2) * (x + a) ^ (ν + 1 / 2))) =
          2 * (ħ ^ (ν + 1 / 2) / ħ) * ((g₀ * s) ^ (2 * ν + 1) / Real.Gamma (ν + 1 / 2)) *
            (((x + a) ^ (2 * ν + 1) / (x + a) ^ (ν + 1 / 2)) / |p| ^ (ν + 1 / 2)) by ring,
      ← Real.rpow_sub_one hħ.ne', show ν + 1 / 2 - 1 = ν - 1 / 2 by ring,
      ← Real.rpow_sub hxa, show 2 * ν + 1 - (ν + 1 / 2) = ν + 1 / 2 by ring,
      ← Real.div_rpow hxa.le hpabs.le]
  rw [hrpow_lam, habs_lam, one_mul,
    show ν + (k : ℝ) + 1 - 1 / 2 = ν + (k : ℝ) + 1 / 2 by ring]
  set L := (Polynomial.genLaguerre ℝ (2 * ν + 2 * (k : ℝ)) (n - k)).eval (4 * g₀ * s * (x + a))
  set B := Real.besselJ (ν + (k : ℝ) + 1 / 2) (2 * (|p| / ħ) * (x + a))
  set P := (ascPochhammer ℝ k).eval (ν + 1) / (ascPochhammer ℝ k).eval (2 * ν + 1)
  calc
    _ = (((semiconfinedFieldNorm m₀ ω ħ a g n) ^ 2 / (Real.pi * ħ) *
            Real.exp (-2 * g₀ * s * (x + a)) * (x + a) ^ (2 * ν + 1) *
            (Real.Gamma ((n : ℝ) + 2 * ν + 1) / (n.factorial : ℝ))) *
          ((2 * g₀ * s * (x + a)) ^ (2 * k) /
            ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + 2 * ν + 1))) *
          (Real.sqrt Real.pi * Real.Gamma (ν + (k : ℝ) + 1))) *
          (ħ ^ (ν + 1 / 2) / (|p| ^ (ν + 1 / 2) * (x + a) ^ (ν + 1 / 2))) *
          (ħ / (|p| * (x + a))) ^ k * B * L := by ring
    _ = (2 / ħ * ((g₀ * s) ^ (2 * ν + 1) / Real.Gamma (ν + 1 / 2)) *
            (x + a) ^ (2 * ν + 1) *
            (ħ ^ (ν + 1 / 2) / (|p| ^ (ν + 1 / 2) * (x + a) ^ (ν + 1 / 2)))) *
          Real.exp (-2 * g₀ * s * (x + a)) *
          (((2 * g₀ * s * (x + a)) ^ (2 * k) * (ħ / (|p| * (x + a))) ^ k) /
            (k.factorial : ℝ)) * P * B * L := by rw [hpref]; ring
    _ = _ := by rw [hout, hpow_xa]; ring

/-- Exact Bessel–Laguerre finite-sum closed form for the `n`-th excited-state semiconfined Wigner
distribution under an external homogeneous field, valid for `0 < p` and `-a < x`. -/
theorem semiconfinedWigner_eq_sum_besselJ (g : ℝ) (n : ℕ) {p x : ℝ} (hp : 0 < p)
    (hx : -a < x) :
    semiconfinedWigner m₀ ω ħ a g n p x =
      ((2 * ħ ^ (semiconfinedNu m₀ ω ħ a - 1 / 2) *
          ((semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a) ^
              (2 * semiconfinedNu m₀ ω ħ a + 1) /
            Real.Gamma (semiconfinedNu m₀ ω ħ a + 1 / 2)) *
          Real.exp (-2 * semiconfinedFieldFactor m₀ ω a g *
            semiconfinedScale m₀ ω ħ a * (x + a)) *
          ((x + a) / p) ^ (semiconfinedNu m₀ ω ħ a + 1 / 2) *
          ∑ k ∈ Finset.range (n + 1),
            ((2 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a) ^ (2 * k) /
                (k.factorial : ℝ)) *
              ((ascPochhammer ℝ k).eval (semiconfinedNu m₀ ω ħ a + 1) /
                (ascPochhammer ℝ k).eval (2 * semiconfinedNu m₀ ω ħ a + 1)) *
              (ħ * ((x + a) / p)) ^ k *
              Real.besselJ (semiconfinedNu m₀ ω ħ a + (k : ℝ) + 1 / 2)
                (2 * (p / ħ) * (x + a)) *
              (Polynomial.genLaguerre ℝ
                (2 * semiconfinedNu m₀ ω ħ a + 2 * (k : ℝ)) (n - k)).eval
                (4 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a *
                  (x + a)) : ℝ) : ℂ) := by
  simpa [abs_of_pos hp] using semiconfinedWigner_eq_sum_besselJ_abs hm₀ hω hħ ha g n hp.ne' hx

/-- Zero-field (`g = 0`) excited-state Bessel–Laguerre finite-sum closed form (`|p|` variant),
valid for all `p ≠ 0` and `-a < x`. -/
theorem semiconfinedWigner_zeroField_eq_sum_besselJ_abs (n : ℕ) {p x : ℝ} (hp : p ≠ 0)
    (hx : -a < x) :
    semiconfinedWigner m₀ ω ħ a 0 n p x =
      ((2 * ħ ^ (semiconfinedNu m₀ ω ħ a - 1 / 2) *
          (semiconfinedScale m₀ ω ħ a ^ (2 * semiconfinedNu m₀ ω ħ a + 1) /
            Real.Gamma (semiconfinedNu m₀ ω ħ a + 1 / 2)) *
          Real.exp (-2 * semiconfinedScale m₀ ω ħ a * (x + a)) *
          ((x + a) / |p|) ^ (semiconfinedNu m₀ ω ħ a + 1 / 2) *
          ∑ k ∈ Finset.range (n + 1),
            ((2 * semiconfinedScale m₀ ω ħ a) ^ (2 * k) / (k.factorial : ℝ)) *
              ((ascPochhammer ℝ k).eval (semiconfinedNu m₀ ω ħ a + 1) /
                (ascPochhammer ℝ k).eval (2 * semiconfinedNu m₀ ω ħ a + 1)) *
              (ħ * ((x + a) / |p|)) ^ k *
              Real.besselJ (semiconfinedNu m₀ ω ħ a + (k : ℝ) + 1 / 2)
                (2 * (|p| / ħ) * (x + a)) *
              (Polynomial.genLaguerre ℝ
                (2 * semiconfinedNu m₀ ω ħ a + 2 * (k : ℝ)) (n - k)).eval
                (4 * semiconfinedScale m₀ ω ħ a * (x + a)) : ℝ) : ℂ) := by
  simpa [semiconfinedFieldFactor_zero] using
    semiconfinedWigner_eq_sum_besselJ_abs hm₀ hω hħ ha 0 n hp hx

/-- Zero-field (`g = 0`) excited-state Bessel–Laguerre finite-sum closed form, valid for `0 < p`
and `-a < x`. -/
theorem semiconfinedWigner_zeroField_eq_sum_besselJ (n : ℕ) {p x : ℝ} (hp : 0 < p)
    (hx : -a < x) :
    semiconfinedWigner m₀ ω ħ a 0 n p x =
      ((2 * ħ ^ (semiconfinedNu m₀ ω ħ a - 1 / 2) *
          (semiconfinedScale m₀ ω ħ a ^ (2 * semiconfinedNu m₀ ω ħ a + 1) /
            Real.Gamma (semiconfinedNu m₀ ω ħ a + 1 / 2)) *
          Real.exp (-2 * semiconfinedScale m₀ ω ħ a * (x + a)) *
          ((x + a) / p) ^ (semiconfinedNu m₀ ω ħ a + 1 / 2) *
          ∑ k ∈ Finset.range (n + 1),
            ((2 * semiconfinedScale m₀ ω ħ a) ^ (2 * k) / (k.factorial : ℝ)) *
              ((ascPochhammer ℝ k).eval (semiconfinedNu m₀ ω ħ a + 1) /
                (ascPochhammer ℝ k).eval (2 * semiconfinedNu m₀ ω ħ a + 1)) *
              (ħ * ((x + a) / p)) ^ k *
              Real.besselJ (semiconfinedNu m₀ ω ħ a + (k : ℝ) + 1 / 2)
                (2 * (p / ħ) * (x + a)) *
              (Polynomial.genLaguerre ℝ
                (2 * semiconfinedNu m₀ ω ħ a + 2 * (k : ℝ)) (n - k)).eval
                (4 * semiconfinedScale m₀ ω ħ a * (x + a)) : ℝ) : ℂ) := by
  simpa [semiconfinedFieldFactor_zero] using
    semiconfinedWigner_eq_sum_besselJ hm₀ hω hħ ha 0 n hp hx

end ExcitedState

/-! ### Ground-State Algebraic Consistency and First-Excited-State Witness -/

/-- Algebraic consistency at `n = 0`: the `Finset.range 1` case of the excited-state
Bessel–Laguerre sum reduces identically to the ground-state Bessel formula. -/
theorem semiconfinedWigner_zero_consistency (m₀ ω ħ a g p x : ℝ) :
    ((2 * ħ ^ (semiconfinedNu m₀ ω ħ a - 1 / 2) *
        ((semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a) ^
            (2 * semiconfinedNu m₀ ω ħ a + 1) /
          Real.Gamma (semiconfinedNu m₀ ω ħ a + 1 / 2)) *
        Real.exp (-2 * semiconfinedFieldFactor m₀ ω a g *
          semiconfinedScale m₀ ω ħ a * (x + a)) *
        ((x + a) / p) ^ (semiconfinedNu m₀ ω ħ a + 1 / 2) *
        ∑ k ∈ Finset.range 1,
          ((2 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a) ^ (2 * k) /
              (k.factorial : ℝ)) *
            ((ascPochhammer ℝ k).eval (semiconfinedNu m₀ ω ħ a + 1) /
              (ascPochhammer ℝ k).eval (2 * semiconfinedNu m₀ ω ħ a + 1)) *
            (ħ * ((x + a) / p)) ^ k *
            Real.besselJ (semiconfinedNu m₀ ω ħ a + (k : ℝ) + 1 / 2)
              (2 * (p / ħ) * (x + a)) *
            (Polynomial.genLaguerre ℝ
              (2 * semiconfinedNu m₀ ω ħ a + 2 * (k : ℝ)) (0 - k)).eval
              (4 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a *
                (x + a)) : ℝ) : ℂ) =
      ((2 * ħ ^ (semiconfinedNu m₀ ω ħ a - 1 / 2) *
          ((semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a) ^
              (2 * semiconfinedNu m₀ ω ħ a + 1) /
            Real.Gamma (semiconfinedNu m₀ ω ħ a + 1 / 2)) *
          Real.exp (-2 * semiconfinedFieldFactor m₀ ω a g *
            semiconfinedScale m₀ ω ħ a * (x + a)) *
          ((x + a) / p) ^ (semiconfinedNu m₀ ω ħ a + 1 / 2) *
          Real.besselJ (semiconfinedNu m₀ ω ħ a + 1 / 2) (2 * (p / ħ) * (x + a)) : ℝ) : ℂ) := by
  simp [ascPochhammer_zero, Polynomial.genLaguerre_zero]

/-- Non-vacuity witness: at `m₀ = 1, ω = 1, ħ = 1, a = 2, g = 0, n = 1` (`ν = 4`, `λ₀² a = 2`),
the first-excited-state Wigner distribution evaluates explicitly as a two-term `J_{9/2}` and
`J_{11/2}` Bessel combination and satisfies `‖W_1^0(p, x)‖ ≤ π⁻¹`. -/
theorem semiconfinedWigner_witness_one {p x : ℝ} (hp : 0 < p) (hx : -2 < x) :
    semiconfinedWigner 1 1 1 2 0 1 p x =
      ((2 * ((2 : ℝ) ^ (9 : ℝ) / Real.Gamma (9 / 2)) * Real.exp (-4 * (x + 2)) *
          ((x + 2) / p) ^ (9 / 2 : ℝ) *
          ((9 - 8 * (x + 2)) * Real.besselJ (9 / 2) (2 * p * (x + 2)) +
            80 / 9 * ((x + 2) / p) * Real.besselJ (11 / 2) (2 * p * (x + 2))) : ℝ) : ℂ) ∧
      ‖semiconfinedWigner 1 1 1 2 0 1 p x‖ ≤ Real.pi⁻¹ := by
  have hbound : ‖semiconfinedWigner 1 1 1 2 0 1 p x‖ ≤ Real.pi⁻¹ := by
    simpa using norm_semiconfinedWigner_le one_pos one_pos one_pos two_pos (by norm_num) 1 p x
  refine ⟨?_, hbound⟩
  have hw := semiconfinedWigner_zeroField_eq_sum_besselJ one_pos one_pos one_pos two_pos 1 hp hx
  rw [show semiconfinedNu 1 1 1 2 = 4 by norm_num [semiconfinedNu_def],
    show semiconfinedScale 1 1 1 2 = 2 by norm_num [semiconfinedScale_def],
    Finset.sum_range_succ, Finset.sum_range_one] at hw
  simp only [Nat.mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    ascPochhammer_zero, Polynomial.eval_one, Nat.cast_zero, add_zero, Nat.sub_zero,
    Nat.factorial_one, ascPochhammer_one, Polynomial.eval_X, pow_one,
    Nat.sub_self, Polynomial.genLaguerre_zero, Polynomial.genLaguerre_one,
    Polynomial.eval_sub, Polynomial.eval_C, Real.one_rpow, one_mul, mul_one] at hw
  rw [show (2 : ℝ) * 4 + 1 = 9 by norm_num, show (4 : ℝ) + 1 / 2 = 9 / 2 by norm_num,
    show -2 * (2 : ℝ) * (x + 2) = -4 * (x + 2) by ring,
    show (4 : ℝ) + 1 + 1 / 2 = 11 / 2 by norm_num] at hw
  rw [hw]
  congr 1
  ring

end Papers.arxiv_2302_12673
