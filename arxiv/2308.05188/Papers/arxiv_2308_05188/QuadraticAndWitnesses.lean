/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murray Child, Martin Widmer, "On Mahler's
   inequality and small integral generators of totally complex number fields", arXiv:2308.05188,
   https://arxiv.org/abs/2308.05188, DOI: https://doi.org/10.4064/aa230601-18-9. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Ruppert's Quadratic Bound and Polynomial Sharpness Witnesses

This module formalizes Ruppert's quadratic Mahler measure identity and lower bound together with
the binomial and quadratic sharpness witnesses from Section 1 of
Murray Child and Martin Widmer, *On Mahler's inequality and small integral generators of totally
complex number fields* (`arXiv:2308.05188`, `main.tex`).

## Main declarations

* `Papers.arxiv_2308_05188.ComplexPoly.quadratic_discrim_neg_of_no_real_root`:
  a monic real quadratic without real roots has negative discriminant $b^2 - 4c < 0$.
* `Papers.arxiv_2308_05188.ComplexPoly.mahlerMeasure_quadratic_of_no_real_root`,
  `Papers.arxiv_2308_05188.ComplexPoly.mahlerMeasure_monic_quadratic_of_no_real_root`:
  Ruppert's quadratic formula and bound
  $M(f) = \max(1, (b^2 + |\Delta_f|) / 4) \ge |\Delta_f| / 4$.
* `Papers.arxiv_2308_05188.ComplexPoly.mahlerMeasure_and_discr_binomial_witness`:
  binomial sharpness calculation for $f(x) = (p + 1) x^d - p$ (`main.tex`, lines 330–332).
* `Papers.arxiv_2308_05188.ComplexPoly.mahlerMeasure_X_sq_add_one_witness`,
  `Papers.arxiv_2308_05188.ComplexPoly.mahlerMeasure_X_sq_add_two_witness`:
  concrete quadratic witnesses at $x^2 + 1$ and $x^2 + 2$.

## Source correspondence

* `main.tex`, Section 1:
  * Binomial sharpness calculation (`main.tex`, lines 330–332):
    `Papers.arxiv_2308_05188.ComplexPoly.mahlerMeasure_and_discr_binomial_witness`.
  * Ruppert's observation (Equation `\label{quarter}`, lines 347–353):
    `Papers.arxiv_2308_05188.ComplexPoly.mahlerMeasure_quadratic_of_no_real_root`,
    `Papers.arxiv_2308_05188.ComplexPoly.mahlerMeasure_monic_quadratic_of_no_real_root`.

## Formalization Notes

None (in `main.tex` line 347, the prose introduces $f = x^2 + bx + c$ with "$a, b \in \mathbb{R}$",
a typographical slip for $b, c \in \mathbb{R}$).
-/

public section

namespace Papers.arxiv_2308_05188

namespace ComplexPoly

open Polynomial

section RuppertQuadratic

/-- A monic real quadratic `X ^ 2 + C b * X + C c` with no real roots has strictly negative
discriminant `b ^ 2 - 4 * c < 0`. -/
theorem quadratic_discrim_neg_of_no_real_root (b c : ℝ)
    (hno : ∀ x : ℝ, (X ^ 2 + C b * X + C c).eval x ≠ 0) : b ^ 2 - 4 * c < 0 := by
  by_contra hge
  push Not at hge
  let r₀ : ℝ := (-b + Real.sqrt (b ^ 2 - 4 * c)) / 2
  apply hno r₀
  have hsq : Real.sqrt (b ^ 2 - 4 * c) ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hge
  simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
  dsimp only [r₀]
  linear_combination hsq / 4

/-- **Ruppert's observation (`quarter`)**: for a monic real quadratic `f = X ^ 2 + C b * X + C c`
with no real roots,
$M(f) = \max(1, (b^2 + |\Delta_f|) / 4) \ge |\Delta_f| / 4$. -/
theorem mahlerMeasure_quadratic_of_no_real_root (b c : ℝ)
    (hno : ∀ x : ℝ, (X ^ 2 + C b * X + C c).eval x ≠ 0) :
    ((X ^ 2 + C b * X + C c : ℝ[X]).map (algebraMap ℝ ℂ)).mahlerMeasure =
        max 1 ((b ^ 2 + |(X ^ 2 + C b * X + C c : ℝ[X]).discr|) / 4) ∧
      |(X ^ 2 + C b * X + C c : ℝ[X]).discr| / 4 ≤
        ((X ^ 2 + C b * X + C c : ℝ[X]).map (algebraMap ℝ ℂ)).mahlerMeasure := by
  let f : ℝ[X] := X ^ 2 + C b * X + C c
  have hf_deg : f.degree = 2 := by
    dsimp [f]
    compute_degree!
  have hdisc_eq : f.discr = b ^ 2 - 4 * c := by
    rw [discr_eq_discrim_of_degree_eq_two hf_deg, discrim]
    simp only [f, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    norm_num
  have hdisc_neg : b ^ 2 - 4 * c < 0 := quadratic_discrim_neg_of_no_real_root b c hno
  have hc_pos : 0 < c := by nlinarith [sq_nonneg b]
  have habs_disc : |f.discr| = 4 * c - b ^ 2 := by
    rw [hdisc_eq, abs_of_neg hdisc_neg]
    ring
  have hrhs_c : (b ^ 2 + |f.discr|) / 4 = c := by
    rw [habs_disc]
    ring
  let δ : ℝ := Real.sqrt (4 * c - b ^ 2)
  have hδ_sq : δ ^ 2 = 4 * c - b ^ 2 := Real.sq_sqrt (by linarith)
  let α : ℂ := ((-b : ℂ) + Complex.I * (δ : ℂ)) / 2
  let α' : ℂ := ((-b : ℂ) - Complex.I * (δ : ℂ)) / 2
  have hfac : f.map (algebraMap ℝ ℂ) = (X - C α) * (X - C α') := by
    have hsum : α + α' = (-b : ℂ) := by
      dsimp [α, α']
      ring
    have hmul : α * α' = (c : ℂ) := by
      dsimp [α, α']
      have hδC : (δ : ℂ) ^ 2 = ((4 * c - b ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast hδ_sq
      calc (((-b : ℂ) + Complex.I * (δ : ℂ)) / 2) * (((-b : ℂ) - Complex.I * (δ : ℂ)) / 2)
          = ((b : ℂ) ^ 2 - Complex.I ^ 2 * (δ : ℂ) ^ 2) / 4 := by ring
        _ = ((b : ℂ) ^ 2 + (δ : ℂ) ^ 2) / 4 := by rw [Complex.I_sq]; ring
        _ = ((b : ℂ) ^ 2 + ((4 * c - b ^ 2 : ℝ) : ℂ)) / 4 := by rw [hδC]
        _ = (c : ℂ) := by push_cast; ring
    have hmap : f.map (algebraMap ℝ ℂ) = X ^ 2 + C (b : ℂ) * X + C (c : ℂ) := by
      simp [f]
    rw [hmap]
    calc X ^ 2 + C (b : ℂ) * X + C (c : ℂ)
        = X ^ 2 - C (α + α') * X + C (α * α') := by rw [hsum, hmul]; simp
      _ = (X - C α) * (X - C α') := by simp only [map_add, map_mul]; ring
  have hα_parts : α = (((-b / 2 : ℝ) : ℂ) + Complex.I * ((δ / 2 : ℝ) : ℂ)) := by
    dsimp [α]
    push_cast
    ring
  have hnorm_sq_α : ‖α‖ ^ 2 = c := by
    rw [Complex.sq_norm, Complex.normSq_apply, hα_parts]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, one_mul, zero_add]
    calc (-b / 2) * (-b / 2) + (δ / 2) * (δ / 2)
        = (b ^ 2 + δ ^ 2) / 4 := by ring
      _ = c := by rw [hδ_sq]; ring
  have hnorm_α : ‖α‖ = Real.sqrt c :=
    ((Real.sqrt_eq_iff_eq_sq hc_pos.le (norm_nonneg _)).mpr hnorm_sq_α.symm).symm
  have hnorm_α' : ‖α'‖ = Real.sqrt c := by
    have hα'_parts : α' = (((-b / 2 : ℝ) : ℂ) - Complex.I * ((δ / 2 : ℝ) : ℂ)) := by
      dsimp [α']
      push_cast
      ring
    have hconj : α' = star α := by
      rw [hα_parts, hα'_parts]
      apply Complex.ext <;> simp
    rw [hconj, norm_star, hnorm_α]
  have hmahl : (f.map (algebraMap ℝ ℂ)).mahlerMeasure = max 1 c := by
    rw [hfac, mahlerMeasure_mul, mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C, hnorm_α, hnorm_α',
      ← sq]
    rcases le_or_gt c 1 with hc1 | hc1
    · have hrt : Real.sqrt c ≤ 1 := Real.sqrt_le_one.mpr hc1
      rw [max_eq_left hrt, one_pow, max_eq_left hc1]
    · have hrt : 1 ≤ Real.sqrt c := (Real.sqrt_one ▸ Real.sqrt_le_sqrt hc1.le)
      rw [max_eq_right hrt, Real.sq_sqrt hc_pos.le, max_eq_right hc1.le]
  refine ⟨?_, ?_⟩
  · change (f.map (algebraMap ℝ ℂ)).mahlerMeasure = max 1 ((b ^ 2 + |f.discr|) / 4)
    rw [hmahl, hrhs_c]
  · change |f.discr| / 4 ≤ (f.map (algebraMap ℝ ℂ)).mahlerMeasure
    rw [hmahl, ← hrhs_c]
    have h1 : |f.discr| / 4 ≤ (b ^ 2 + |f.discr|) / 4 := by
      have : 0 ≤ b ^ 2 := sq_nonneg b
      linarith
    exact h1.trans (le_max_right 1 _)

/-- **Ruppert's observation (`quarter`), general monic quadratic form**: for any monic quadratic
`f : ℝ[X]` (`f.natDegree = 2`) with no real roots, letting `b := f.coeff 1`,
$M(f) = \max(1, (b^2 + |\Delta_f|) / 4) \ge |\Delta_f| / 4$. -/
theorem mahlerMeasure_monic_quadratic_of_no_real_root {f : ℝ[X]} (hf : f.Monic)
    (hd : f.natDegree = 2) (hno : ∀ x : ℝ, f.eval x ≠ 0) :
    (f.map (algebraMap ℝ ℂ)).mahlerMeasure =
        max 1 ((f.coeff 1 ^ 2 + |f.discr|) / 4) ∧
      |f.discr| / 4 ≤ (f.map (algebraMap ℝ ℂ)).mahlerMeasure := by
  have hfx : f = X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
    ext n
    rcases lt_or_ge 2 n with hn | hn
    · have hc0 : f.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (hd ▸ hn)
      simp only [hc0, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
      have hn2 : n ≠ 2 := by omega
      have hn1 : n ≠ 1 := by omega
      have hn0 : n ≠ 0 := by omega
      simp [hn2, hn1, hn0]
    · interval_cases n
      · simp
      · simp
      · have hc2 : f.coeff 2 = 1 := hd ▸ hf.leadingCoeff
        simp [hc2]
  rw [hfx] at hno ⊢
  simpa using mahlerMeasure_quadratic_of_no_real_root (f.coeff 1) (f.coeff 0) hno

end RuppertQuadratic

section Witnesses

/-- Binomial sharpness calculation (`main.tex`, lines 330–332): for `d ≥ 2` and `p ≥ 1`, the
polynomial $f(x) = (p + 1) x^d - p \in \mathbb{C}[x]$ satisfies $M(f) = p + 1$,
$|\Delta_f| = d^d (p(p + 1))^{d - 1}$, and
$M(f)^{2d - 2} = d^{-d} |\Delta_f| ((p + 1) / p)^{d - 1}$. -/
theorem mahlerMeasure_and_discr_binomial_witness {d p : ℕ} (hd : 2 ≤ d) (hp : 1 ≤ p) :
    let f : ℂ[X] := C ((p : ℂ) + 1) * X ^ d - C (p : ℂ)
    f.natDegree = d ∧
      f.mahlerMeasure = (p : ℝ) + 1 ∧
      ‖f.discr‖ = (d : ℝ) ^ d * ((p : ℝ) * ((p : ℝ) + 1)) ^ (d - 1) ∧
      f.mahlerMeasure ^ (2 * d - 2) =
        (d : ℝ) ^ (-(d : ℝ)) * ‖f.discr‖ * (((p : ℝ) + 1) / (p : ℝ)) ^ (d - 1) := by
  intro f
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
  have hp1_ne : ((p : ℂ) + 1) ≠ 0 := by exact_mod_cast hp1_pos.ne'
  have hd_ne : d ≠ 0 := by omega
  have hf_fac : f = C ((p : ℂ) + 1) * (X ^ d - C ((p : ℂ) / ((p : ℂ) + 1))) := by
    dsimp only [f]
    rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hp1_ne]
  have hdeg : f.natDegree = d := by
    rw [hf_fac, natDegree_C_mul hp1_ne, natDegree_X_pow_sub_C]
  have hlc : ‖f.leadingCoeff‖ = (p : ℝ) + 1 := by
    rw [hf_fac, leadingCoeff_mul, leadingCoeff_C, (monic_X_pow_sub_C _ hd_ne).leadingCoeff, mul_one]
    have hcast : ((p : ℂ) + 1) = (((p : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp1_pos]
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  have hmahl : f.mahlerMeasure = (p : ℝ) + 1 := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hlc]
    suffices (f.roots.map fun a ↦ max 1 ‖a‖).prod = 1 by rw [this, mul_one]
    refine Multiset.prod_eq_one fun x hx ↦ ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    have hev : f.eval z = 0 := (mem_roots hf_ne).mp hz
    dsimp only [f] at hev
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, sub_eq_zero] at hev
    have hznorm := congrArg norm hev
    rw [norm_mul, norm_pow] at hznorm
    have hcast1 : ‖(p : ℂ) + 1‖ = (p : ℝ) + 1 := by
      have hc : ((p : ℂ) + 1) = (((p : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp1_pos]
    have hcast0 : ‖(p : ℂ)‖ = (p : ℝ) := by
      rw [Complex.norm_natCast]
    rw [hcast1, hcast0] at hznorm
    have hz_le : ‖z‖ ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hpow_gt : 1 < ‖z‖ ^ d := one_lt_pow₀ hgt hd_ne
      nlinarith
    exact max_eq_left hz_le
  have hdiscr : ‖f.discr‖ = (d : ℝ) ^ d * ((p : ℝ) * ((p : ℝ) + 1)) ^ (d - 1) := by
    rw [hf_fac, TauCeti.discr_C_mul _ hp1_ne, natDegree_X_pow_sub_C, discr_X_pow_sub_C,
      norm_mul, norm_pow, norm_mul, norm_mul]
    have hcast1 : ‖(p : ℂ) + 1‖ = (p : ℝ) + 1 := by
      have hc : ((p : ℂ) + 1) = (((p : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp1_pos]
    have hsign : ‖(-1 : ℂ) ^ (d * (d - 1) / 2)‖ = 1 := by simp
    have hd_norm : ‖(d : ℂ) ^ d‖ = (d : ℝ) ^ d := by simp
    have hfrac_norm : ‖(-((p : ℂ) / ((p : ℂ) + 1))) ^ (d - 1)‖ =
        ((p : ℝ) / ((p : ℝ) + 1)) ^ (d - 1) := by
      rw [norm_pow, norm_neg, norm_div, hcast1, Complex.norm_natCast]
    rw [hcast1, hsign, one_mul, hd_norm, hfrac_norm, div_pow]
    have hexp : 2 * d - 2 = (d - 1) + (d - 1) := by omega
    rw [hexp, pow_add, mul_pow]
    field_simp [pow_ne_zero (d - 1) hp1_pos.ne']
  have hrel : f.mahlerMeasure ^ (2 * d - 2) =
      (d : ℝ) ^ (-(d : ℝ)) * ‖f.discr‖ * (((p : ℝ) + 1) / (p : ℝ)) ^ (d - 1) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    rw [hmahl, hdiscr, Real.rpow_neg hd_pos.le, Real.rpow_natCast, div_pow, mul_pow]
    have hexp : 2 * d - 2 = (d - 1) + (d - 1) := by omega
    rw [hexp, pow_add]
    field_simp [pow_ne_zero d hd_pos.ne', pow_ne_zero (d - 1) hp_pos.ne']
  exact ⟨hdeg, hmahl, hdiscr, hrel⟩

/-- Concrete witness for Ruppert's quadratic observation (`quarter`) and equality in
`thm:mainresultformahler` at $f(x) = x^2 + 1$: $f$ has no real roots, $\Delta_f = -4$,
$M(f) = 1$, and $2^{-2} |\Delta_f| = 1 = M(f)^{2d - 3}$. -/
theorem mahlerMeasure_X_sq_add_one_witness :
    let f : ℝ[X] := X ^ 2 + 1
    (∀ x : ℝ, f.eval x ≠ 0) ∧
      f.discr = -4 ∧
      (f.map (algebraMap ℝ ℂ)).mahlerMeasure = 1 ∧
      (2 : ℝ) ^ ((f.natDegree : ℝ) * (1 - (f.natDegree : ℝ))) * |f.discr| =
        (f.map (algebraMap ℝ ℂ)).mahlerMeasure ^ (2 * f.natDegree - 3) := by
  intro f
  have hno : ∀ x : ℝ, (X ^ 2 + C (0 : ℝ) * X + C (1 : ℝ)).eval x ≠ 0 := by
    intro x
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C, zero_mul, add_zero]
    nlinarith [sq_nonneg x]
  have hf_eq : f = X ^ 2 + C (0 : ℝ) * X + C (1 : ℝ) := by simp [f]
  have hno' : ∀ x : ℝ, f.eval x ≠ 0 := fun x ↦ by rw [hf_eq]; exact hno x
  have hdisc : f.discr = -4 := by
    have hfdeg : f.degree = 2 := by dsimp [f]; compute_degree!
    rw [discr_eq_discrim_of_degree_eq_two hfdeg, hf_eq, discrim]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    norm_num
  have hrup := mahlerMeasure_quadratic_of_no_real_root 0 1 hno
  have hmahl : (f.map (algebraMap ℝ ℂ)).mahlerMeasure = 1 := by
    rw [hf_eq, hrup.1, ← hf_eq, hdisc]
    norm_num
  have hdeg : f.natDegree = 2 := by dsimp [f]; compute_degree!
  refine ⟨hno', hdisc, hmahl, ?_⟩
  rw [hmahl, hdeg, hdisc]
  norm_num

/-- Non-unit witness for Ruppert's quadratic observation (`quarter`) and equality in
`thm:mainresultformahler` at $f(x) = x^2 + 2$: $f$ has no real roots, $\Delta_f = -8$,
$M(f) = 2 = |\Delta_f| / 4$, and $2^{-2} |\Delta_f| = 2 = M(f)^{2d - 3}$. -/
theorem mahlerMeasure_X_sq_add_two_witness :
    let f : ℝ[X] := X ^ 2 + C 2
    (∀ x : ℝ, f.eval x ≠ 0) ∧
      f.discr = -8 ∧
      (f.map (algebraMap ℝ ℂ)).mahlerMeasure = 2 ∧
      |f.discr| / 4 = (f.map (algebraMap ℝ ℂ)).mahlerMeasure ∧
      (2 : ℝ) ^ ((f.natDegree : ℝ) * (1 - (f.natDegree : ℝ))) * |f.discr| =
        (f.map (algebraMap ℝ ℂ)).mahlerMeasure ^ (2 * f.natDegree - 3) := by
  intro f
  have hno : ∀ x : ℝ, (X ^ 2 + C (0 : ℝ) * X + C (2 : ℝ)).eval x ≠ 0 := by
    intro x
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C, zero_mul, add_zero]
    nlinarith [sq_nonneg x]
  have hf_eq : f = X ^ 2 + C (0 : ℝ) * X + C (2 : ℝ) := by simp [f]
  have hno' : ∀ x : ℝ, f.eval x ≠ 0 := fun x ↦ by rw [hf_eq]; exact hno x
  have hdisc : f.discr = -8 := by
    have hfdeg : f.degree = 2 := by dsimp [f]; compute_degree!
    rw [discr_eq_discrim_of_degree_eq_two hfdeg, hf_eq, discrim]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    norm_num
  have hrup := mahlerMeasure_quadratic_of_no_real_root 0 2 hno
  have hmahl : (f.map (algebraMap ℝ ℂ)).mahlerMeasure = 2 := by
    rw [hf_eq, hrup.1, ← hf_eq, hdisc]
    norm_num
  have hdeg : f.natDegree = 2 := by dsimp [f]; compute_degree!
  refine ⟨hno', hdisc, hmahl, ?_, ?_⟩
  · rw [hdisc, hmahl]; norm_num
  · rw [hmahl, hdeg, hdisc]; norm_num

end Witnesses

end ComplexPoly

end Papers.arxiv_2308_05188
