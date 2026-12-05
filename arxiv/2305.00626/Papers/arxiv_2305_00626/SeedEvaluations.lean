module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell and Paul Levrie, "On two-term
   hypergeometric recursions with free lower parameters", arXiv:2305.00626,
   https://arxiv.org/abs/2305.00626. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2305_00626.Acceleration

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Special Constants and Seed Hypergeometric Evaluations

This module defines Catalan's constant (`catalanConst`) and Apéry's constant (`aperyConst`) as in
Table 1 of Campbell and Levrie (`arXiv:2305.00626`), bridges `poch` series to Gauss's
`₂F₁(a, b; c; 1)` summation theorem
(`PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation`), and evaluates the seed series
`f(n₀)` needed to specialize the two-term recursions of Section 4.

## Main declarations

* `Papers.arxiv_2305_00626.catalanConst`, `catalanConst_def`, `summable_catalan_term`,
  `alternatingPochSum_half_half_zero`.
* `Papers.arxiv_2305_00626.aperyConst`, `aperyConst_def`, `aperyConst_eq_tsum`,
  `tsum_poch_one_cubed_div_two_cubed`, `tsum_poch_half_cubed_div_three_halves_cubed`.
* `Papers.arxiv_2305_00626.tsum_poch_two_div_one_eq_Gamma`,
  `tsum_poch_two_div_two_three_eq_Gamma`, `tsum_alt_poch_kummer_of_pos`,
  `tsum_alt_poch_kummer_shift_b`.
* `Papers.arxiv_2305_00626.tsum_poch_half_sq_div_two_sq`,
  `tsum_poch_three_halves_one_div_two_sq`, `tsum_poch_half_sq_div_three_halves_sq`,
  `tsum_poch_half_one_div_three_halves_sq`, `tsum_poch_third_two_thirds_div_three_halves_sq`,
  `tsum_poch_fourth_three_fourths_div_three_halves_sq`.

## Source correspondence

* `FreeV48.tex` (`arXiv:2305.00626`):
  - Table 1: `catalanConst`, `aperyConst`.
  - Section 4 seed series evaluations: `tsum_poch_two_div_one_eq_Gamma`,
    `tsum_poch_two_div_two_three_eq_Gamma`, `tsum_alt_poch_kummer_of_pos`,
    `tsum_alt_poch_kummer_shift_b`, `tsum_poch_half_sq_div_two_sq`,
    `tsum_poch_three_halves_one_div_two_sq`, `tsum_poch_half_sq_div_three_halves_sq`,
    `tsum_poch_half_one_div_three_halves_sq`, `tsum_poch_third_two_thirds_div_three_halves_sq`,
    `tsum_poch_fourth_three_fourths_div_three_halves_sq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Interval Nat Topology

namespace Papers.arxiv_2305_00626

/-! ### Catalan's constant and Apéry's constant -/

section Constants

/-- Catalan's constant `G = ∑_{m = 0}^∞ (-1)^m / (2 m + 1)^2` (Table 1 of `arXiv:2305.00626`). -/
def catalanConst : ℝ := ∑' m : ℕ, (-1 : ℝ) ^ m / ((2 * (m : ℝ) + 1) ^ 2)

/-- Unfolding lemma for `catalanConst`. -/
theorem catalanConst_def :
    catalanConst = ∑' m : ℕ, (-1 : ℝ) ^ m / ((2 * (m : ℝ) + 1) ^ 2) := by rw [catalanConst]

/-- Absolute summability of the defining series for Catalan's constant. -/
theorem summable_catalan_term :
    Summable (fun m : ℕ ↦ (-1 : ℝ) ^ m / ((2 * (m : ℝ) + 1) ^ 2)) := by
  have hdom : Summable (fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective
  refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_) hdom)
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity : (0 : ℝ) < (2 * (m : ℝ) + 1) ^ 2)]
  gcongr
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma poch_half_div_poch_three_halves (k : ℕ) :
    poch (1 / 2) k / poch (3 / 2) k = 1 / (2 * (k : ℝ) + 1) := by
  have h1 := poch_succ (1 / 2) k
  have h2 := poch_succ_left (1 / 2) k
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h2
  have hp : poch (3 / 2) k ≠ 0 := (poch_pos (by norm_num) k).ne'
  have hk : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hp, hk]
  linarith

/-- At `(a, b, n) = (1/2, 1/2, 0)`, `alternatingPochSum (1/2) (1/2) 0 = catalanConst`. -/
theorem alternatingPochSum_half_half_zero :
    alternatingPochSum (1 / 2) (1 / 2) 0 = catalanConst := by
  have hden : ∀ k : ℕ, (1 / 2 : ℝ) + 0 + 1 + k ≠ 0 ∧ (1 / 2 : ℝ) + 0 + 1 + k ≠ 0 := fun k ↦
    ⟨by positivity, by positivity⟩
  have hconv := tendsto_sum_range_alternatingPochSum (a := 1 / 2) (b := 1 / 2) (n := 0)
    (by norm_num) hden
  have hterm : ∀ k : ℕ,
      (-1 : ℝ) ^ k * poch (1 / 2) k * poch (1 / 2) k /
        (poch ((1 / 2 : ℝ) + 0 + 1) k * poch ((1 / 2 : ℝ) + 0 + 1) k) =
      (-1 : ℝ) ^ k / ((2 * (k : ℝ) + 1) ^ 2) := fun k ↦ by
    rw [show (1 / 2 : ℝ) + 0 + 1 = 3 / 2 by norm_num]
    have hk : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    calc (-1 : ℝ) ^ k * poch (1 / 2) k * poch (1 / 2) k / (poch (3 / 2) k * poch (3 / 2) k)
        = (-1 : ℝ) ^ k * (poch (1 / 2) k / poch (3 / 2) k) *
            (poch (1 / 2) k / poch (3 / 2) k) := by ring
      _ = (-1 : ℝ) ^ k * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * (k : ℝ) + 1)) := by
            rw [poch_half_div_poch_three_halves]
      _ = (-1 : ℝ) ^ k / ((2 * (k : ℝ) + 1) ^ 2) := by field_simp [hk]
  have hlim : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k / ((2 * (k : ℝ) + 1) ^ 2))
      atTop (𝓝 catalanConst) := summable_catalan_term.hasSum.tendsto_sum_nat
  refine tendsto_nhds_unique (hconv.congr fun m ↦ Finset.sum_congr rfl fun k _ ↦ hterm k) hlim

/-- Apéry's constant `ζ(3) = ∑_{n = 1}^∞ 1 / n^3` (Table 1 of `arXiv:2305.00626`). -/
def aperyConst : ℝ := (riemannZeta 3).re

/-- Unfolding lemma for `aperyConst`. -/
theorem aperyConst_def : aperyConst = (riemannZeta 3).re := by rw [aperyConst]

/-- Series expansion `aperyConst = ∑' k : ℕ, 1 / (k + 1)^3`. -/
theorem aperyConst_eq_tsum : aperyConst = ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3 := by
  have hz := zeta_nat_eq_tsum_of_gt_one (by norm_num : 1 < 3)
  have hsC : Summable (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ 3) := by
    have hr : Summable (fun n : ℕ ↦ ‖(1 : ℂ) / (n : ℂ) ^ 3‖) := by
      have h0 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num)
      refine h0.congr fun n ↦ ?_
      simp
    exact hr.of_norm
  have hre : (riemannZeta 3).re = Complex.reCLM (∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ 3) := by
    have h1 := congrArg Complex.re hz
    rw [Nat.cast_ofNat] at h1
    exact h1
  have hsR : Summable (fun n : ℕ ↦ Complex.reCLM ((1 : ℂ) / (n : ℂ) ^ 3)) := by
    have hs : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    refine hs.congr fun n ↦ ?_
    rw [show (1 : ℂ) / (n : ℂ) ^ 3 = ((1 / (n : ℝ) ^ 3 : ℝ) : ℂ) by push_cast; ring,
      Complex.reCLM_apply, Complex.ofReal_re]
  rw [aperyConst_def, hre, Complex.reCLM.map_tsum hsC, hsR.tsum_eq_zero_add]
  simp only [Complex.reCLM_apply, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, Complex.zero_re, zero_add]
  refine tsum_congr fun k ↦ ?_
  push_cast
  rw [show (1 : ℂ) / ((k : ℂ) + 1) ^ 3 =
    ((1 / ((k : ℝ) + 1) ^ 3 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]

/-- Seed evaluation `∑' k, (1)_k^3 / (2)_k^3 = aperyConst`. -/
theorem tsum_poch_one_cubed_div_two_cubed :
    ∑' k : ℕ, (poch 1 k) ^ 3 / (poch 2 k) ^ 3 = aperyConst := by
  rw [aperyConst_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [poch_one_eq_factorial, poch_two_eq_factorial, Nat.factorial_succ, Nat.cast_mul]
  have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hfac, hk1]

private lemma summable_inv_nat_add_one_cubed :
    Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 3) := by
  have hs := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)).comp_injective
    Nat.succ_injective
  refine hs.congr fun k ↦ ?_
  simp [Nat.cast_succ]

/-- Seed evaluation `∑' k, (1/2)_k^3 / (3/2)_k^3 = (7 / 8) * aperyConst`. -/
theorem tsum_poch_half_cubed_div_three_halves_cubed :
    ∑' k : ℕ, (poch (1 / 2) k) ^ 3 / (poch (3 / 2) k) ^ 3 = (7 / 8 : ℝ) * aperyConst := by
  let f : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) ^ 3
  have hf : Summable f := summable_inv_nat_add_one_cubed
  have hfe : Summable (fun k : ℕ ↦ f (2 * k)) :=
    hf.comp_injective (mul_right_injective₀ two_ne_zero)
  have hfo : Summable (fun k : ℕ ↦ f (2 * k + 1)) :=
    hf.comp_injective (fun a b h ↦ by omega)
  have htot : (∑' k : ℕ, f (2 * k)) + (∑' k : ℕ, f (2 * k + 1)) = aperyConst := by
    have hs := (hfe.hasSum.even_add_odd hfo.hasSum).tsum_eq
    dsimp only [f] at hs
    rw [← hs, aperyConst_eq_tsum]
  have heven : ∑' k : ℕ, f (2 * k) =
      ∑' k : ℕ, (poch (1 / 2) k) ^ 3 / (poch (3 / 2) k) ^ 3 := by
    refine tsum_congr fun k ↦ ?_
    have hk : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    dsimp [f]
    rw [← div_pow, poch_half_div_poch_three_halves]
    push_cast
    field_simp [hk]
  have hodd : ∑' k : ℕ, f (2 * k + 1) = (1 / 8 : ℝ) * aperyConst := by
    rw [aperyConst_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    dsimp [f]
    push_cast
    have h2 : (2 * (k : ℝ) + 1 + 1) = 2 * ((k : ℝ) + 1) := by ring
    rw [h2]; field_simp [hk]; ring
  rw [heven, hodd] at htot
  linarith

end Constants

/-! ### Gauss `₂F₁(a, b; c; 1)` summation bridge -/

section GaussBridge

/-- Gauss's summation theorem at `z = 1` in `poch` form:
`∑' k, (a)_k (b)_k / ((c)_k (1)_k) = Γ(c) Γ(c - a - b) / (Γ(c - a) Γ(c - b))`
whenever `c + k ≠ 0` (`∀ k`) and `0 < c - a - b`. -/
theorem tsum_poch_two_div_one_eq_Gamma {a b c : ℝ}
    (hc : ∀ k : ℕ, c + k ≠ 0) (hcab : 0 < c - a - b) :
    ∑' k : ℕ, poch a k * poch b k / (poch c k * poch 1 k) =
      Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) := by
  have hg := Real.tsum_ordinaryHypergeometricCoefficient hc hcab
  refine (tsum_congr fun k ↦ ?_).trans hg
  simp only [ordinaryHypergeometricCoefficient, poch_def, ascPochhammer_eval_one, div_eq_mul_inv]
  ring

/-- Shifted Gauss summation identity for `(a)_k (b)_k / ((2)_k (3)_k)` when `a ≠ 1`, `b ≠ 1`,
and `a + b < 4`. -/
theorem tsum_poch_two_div_two_three_eq_Gamma {a b : ℝ} (ha : a ≠ 1) (hb : b ≠ 1)
    (hab : a + b < 4) :
    ∑' k : ℕ, poch a k * poch b k / (poch 2 k * poch 3 k) =
      (2 / ((a - 1) * (b - 1))) *
        (Real.Gamma 2 * Real.Gamma (4 - a - b) /
          (Real.Gamma (3 - a) * Real.Gamma (3 - b)) - 1) := by
  have ha1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  have hb1 : b - 1 ≠ 0 := sub_ne_zero.mpr hb
  have hsum : Summable (fun m : ℕ ↦ poch (a - 1) m * poch (b - 1) m / (poch 2 m * poch 1 m)) := by
    have hs := (Real.hasSum_ordinaryHypergeometricCoefficient
      (a := a - 1) (b := b - 1) (c := 2) (fun k ↦ by positivity) (by linarith)).summable
    refine hs.congr fun m ↦ ?_
    simp only [ordinaryHypergeometricCoefficient, poch_def, ascPochhammer_eval_one, div_eq_mul_inv]
    ring
  have hshift := hsum.hasSum_iff_tendsto_nat.mp hsum.hasSum
  have hshift1 := (tendsto_add_atTop_iff_nat 1).mpr hshift
  have hterm : ∀ k : ℕ,
      poch a k * poch b k / (poch 2 k * poch 3 k) =
        (2 / ((a - 1) * (b - 1))) *
          (poch (a - 1) (k + 1) * poch (b - 1) (k + 1) / (poch 2 (k + 1) * poch 1 (k + 1))) := by
    intro k
    have hpa := poch_succ_left (a - 1) k
    have hpb := poch_succ_left (b - 1) k
    have hp1 := poch_succ_left 1 k
    have hp2 := poch_succ_left 2 k
    rw [sub_add_cancel] at hpa hpb
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at hp1
    rw [show (2 : ℝ) + 1 = 3 by norm_num] at hp2
    rw [hpa, hpb, hp1, hp2]
    have h2k : poch 2 k ≠ 0 := (poch_pos (by norm_num) k).ne'
    have h3k : poch 3 k ≠ 0 := (poch_pos (by norm_num) k).ne'
    field_simp [ha1, hb1, h2k, h3k]
  have hs_orig := summable_poch_two_div_two (a := a) (b := b) (c := 2) (d := 3)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by linarith)
  have hlim2 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      poch a k * poch b k / (poch 2 k * poch 3 k)) atTop
      (𝓝 ((2 / ((a - 1) * (b - 1))) *
        ((∑' m : ℕ, poch (a - 1) m * poch (b - 1) m / (poch 2 m * poch 1 m)) - 1))) := by
    have hsub : Tendsto (fun N : ℕ ↦ (2 / ((a - 1) * (b - 1))) *
        ((∑ m ∈ Finset.range (N + 1),
          poch (a - 1) m * poch (b - 1) m / (poch 2 m * poch 1 m)) - 1)) atTop
        (𝓝 ((2 / ((a - 1) * (b - 1))) *
          ((∑' m : ℕ, poch (a - 1) m * poch (b - 1) m / (poch 2 m * poch 1 m)) - 1))) :=
      (hshift1.sub tendsto_const_nhds).const_mul _
    refine hsub.congr fun N ↦ ?_
    rw [Finset.sum_range_succ', poch_zero, poch_zero, poch_zero, poch_zero]
    simp only [mul_one, div_one, add_sub_cancel_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (hterm k).symm
  rw [tendsto_nhds_unique hs_orig.hasSum.tendsto_sum_nat hlim2]
  rw [tsum_poch_two_div_one_eq_Gamma (fun _ ↦ by positivity) (by linarith)]
  congr 2; ring_nf

end GaussBridge

/-! ### Elementary seed series for Family 1 -/

section FamilyOneSeeds

/-- Seed evaluation `∑' k, (1/2)_k^2 / (2)_k^2 = 16 / π - 4`. -/
theorem tsum_poch_half_sq_div_two_sq :
    ∑' k : ℕ, (poch (1 / 2) k) ^ 2 / (poch 2 k) ^ 2 = 16 / Real.pi - 4 := by
  let u : ℕ → ℝ := fun k ↦ (poch (1 / 2) k) ^ 2 / (poch 1 k) ^ 2
  have hu0 : u 0 = 1 := by simp [u]
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    have ht := tendsto_poch_two_div_two_zero_of_lt (a := 1 / 2) (b := 1 / 2)
      (c := 1) (d := 1) (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by norm_num)
    refine ht.congr fun k ↦ ?_
    dsimp [u]; ring
  have htel : ∀ k : ℕ,
      4 * (u k - u (k + 1)) =
        4 * (poch (1 / 2) k * poch (1 / 2) k / (poch 2 k * poch 1 k)) -
          (poch (1 / 2) k) ^ 2 / (poch 2 k) ^ 2 := fun k ↦ by
    dsimp [u]
    have hp1 : poch 1 k ≠ 0 := (poch_pos (by norm_num) k).ne'
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [poch_succ (1 / 2) k, poch_succ 1 k, poch_two_eq_factorial, poch_one_eq_factorial,
      Nat.factorial_succ, Nat.cast_mul]
    rw [poch_one_eq_factorial] at hp1
    push_cast
    field_simp [hp1, hk1]
    ring
  have hs1 := summable_poch_two_div_two (a := 1 / 2) (b := 1 / 2) (c := 2) (d := 1)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by norm_num)
  have hs2 := summable_poch_two_div_two (a := 1 / 2) (b := 1 / 2) (c := 2) (d := 2)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by norm_num)
  have hlim1 : Tendsto (fun N : ℕ ↦ 4 * (u 0 - u N)) atTop (𝓝 4) := by
    have h0 : Tendsto (fun N : ℕ ↦ 4 * (1 - u N)) atTop (𝓝 (4 * (1 - 0))) :=
      (tendsto_const_nhds.sub hu_lim).const_mul 4
    rw [mul_sub, mul_one, mul_zero, sub_zero] at h0
    simpa only [hu0] using h0
  have hlim2 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, 4 * (u k - u (k + 1))) atTop
      (𝓝 (4 * (∑' k : ℕ, poch (1 / 2) k * poch (1 / 2) k / (poch 2 k * poch 1 k)) -
        ∑' k : ℕ, (poch (1 / 2) k) ^ 2 / (poch 2 k) ^ 2)) := by
    have h := ((hs1.hasSum.tendsto_sum_nat).const_mul 4).sub hs2.hasSum.tendsto_sum_nat
    have hts : (∑' k : ℕ, poch (1 / 2) k * poch (1 / 2) k / (poch 2 k * poch 2 k)) =
        ∑' k : ℕ, (poch (1 / 2) k) ^ 2 / (poch 2 k) ^ 2 :=
      tsum_congr fun k ↦ by ring
    rw [hts] at h
    refine h.congr fun N ↦ ?_
    simp_rw [htel, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have heq : 4 * (∑' k : ℕ, poch (1 / 2) k * poch (1 / 2) k / (poch 2 k * poch 1 k)) -
      ∑' k : ℕ, (poch (1 / 2) k) ^ 2 / (poch 2 k) ^ 2 = 4 :=
    tendsto_nhds_unique hlim2 (hlim1.congr fun N ↦ by
      rw [← Finset.mul_sum, Finset.sum_range_sub' u N])
  have hg := tsum_poch_two_div_one_eq_Gamma (a := 1 / 2) (b := 1 / 2) (c := 2)
    (fun _ ↦ by positivity) (by norm_num)
  rw [show (2 : ℝ) - 1 / 2 - 1 / 2 = 1 by norm_num,
    show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num, Real.Gamma_two, Real.Gamma_one,
    show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq] at hg
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hg' : ∑' k : ℕ, poch (1 / 2) k * poch (1 / 2) k / (poch 2 k * poch 1 k) = 4 / Real.pi := by
    rw [hg]; field_simp [hpi]; nlinarith
  rw [hg'] at heq
  ring_nf at heq ⊢
  linarith

/-- Seed evaluation `∑' k, (1/2)_k^2 / (3/2)_k^2 = π^2 / 8`. -/
theorem tsum_poch_half_sq_div_three_halves_sq :
    ∑' k : ℕ, (poch (1 / 2) k) ^ 2 / (poch (3 / 2) k) ^ 2 = Real.pi ^ 2 / 8 := by
  let f : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ 2
  have hf : Summable f := Real.summable_one_div_nat_pow.mpr one_lt_two
  have hfe : Summable (fun k : ℕ ↦ f (2 * k)) :=
    hf.comp_injective (mul_right_injective₀ two_ne_zero)
  have hfo : Summable (fun k : ℕ ↦ f (2 * k + 1)) :=
    hf.comp_injective (fun a b h ↦ by omega)
  have htot : (∑' k : ℕ, f (2 * k)) + (∑' k : ℕ, f (2 * k + 1)) = Real.pi ^ 2 / 6 := by
    have hs := (hfe.hasSum.even_add_odd hfo.hasSum).tsum_eq
    dsimp only [f] at hs
    rw [← hs, hasSum_zeta_two.tsum_eq]
  have heven : ∑' k : ℕ, f (2 * k) = (1 / 4 : ℝ) * (Real.pi ^ 2 / 6) := by
    rw [← hasSum_zeta_two.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp [f]; push_cast; ring
  have hodd : ∑' k : ℕ, f (2 * k + 1) =
      ∑' k : ℕ, (poch (1 / 2) k) ^ 2 / (poch (3 / 2) k) ^ 2 := by
    refine tsum_congr fun k ↦ ?_
    have hk : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    dsimp [f]
    rw [← div_pow, poch_half_div_poch_three_halves]
    push_cast
    field_simp [hk]
  rw [heven, hodd] at htot
  linarith

private lemma tsum_poch_half_div_two :
    ∑' k : ℕ, poch (1 / 2) k / poch 2 k = 2 := by
  have hg := tsum_poch_two_div_one_eq_Gamma (a := 1 / 2) (b := 1) (c := 2)
    (fun _ ↦ by positivity) (by norm_num)
  rw [show (2 : ℝ) - 1 / 2 - 1 = 1 / 2 by norm_num,
    show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.Gamma_two, Real.Gamma_one,
    show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)] at hg
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  refine (tsum_congr fun k ↦ ?_).trans (hg.trans ?_)
  · simp only [poch_one_eq_factorial]; field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
  · field_simp [hpi]

private lemma hasSum_poch_half_div_two_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun k : ℕ ↦ (poch (1 / 2) k / poch 2 k) * x ^ (k + 1))
      (2 - 2 * Real.sqrt (1 - x)) := by
  have hcoeff : ∀ k : ℕ,
      poch (1 / 2) k / poch 2 k =
        (Real.Gamma (1 / 2 + k) / (Real.Gamma (1 / 2) * (k ! : ℝ))) / ((k : ℝ) + 1) := fun k ↦ by
    rw [poch_eq_Gamma_div_Gamma (fun m ↦ by have := Nat.cast_nonneg (α := ℝ) m; linarith),
      poch_two_eq_factorial, Nat.factorial_succ, Nat.cast_mul]
    have hG : Real.Gamma (1 / 2) ≠ 0 := Real.Gamma_ne_zero fun m ↦ by
      have := Nat.cast_nonneg (α := ℝ) m; linarith
    have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hG, hfac, hk1]
  set R : ℝ := (x + 1) / 2
  have hR0 : 0 < R := by simp only [R]; linarith
  have hR1 : R < 1 := by simp only [R]; linarith
  let g : ℕ → ℝ → ℝ := fun k t ↦ (poch (1 / 2) k / poch 2 k) * t ^ (k + 1)
  let g' : ℕ → ℝ → ℝ := fun k t ↦
    (Real.Gamma (1 / 2 + k) / (Real.Gamma (1 / 2) * (k ! : ℝ))) * t ^ k
  let u : ℕ → ℝ := fun k ↦
    |Real.Gamma (1 / 2 + k) / (Real.Gamma (1 / 2) * (k ! : ℝ))| * R ^ k
  have hu : Summable u := by
    have hs := (Real.hasSum_negBinom (a := 1 / 2) (by norm_num) hR0.le hR1).summable
    refine hs.congr fun k ↦ ?_
    dsimp [u]
    have h1 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 2 + k by positivity)
    have h2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [abs_of_nonneg (div_nonneg h1.le (mul_nonneg h2.le (Nat.cast_nonneg _)))]
  have hg_deriv : ∀ k t, t ∈ Metric.ball (0 : ℝ) R → HasDerivAt (g k) (g' k t) t := by
    intro k t _
    have hd := (hasDerivAt_pow (k + 1) t).const_mul (poch (1 / 2) k / poch 2 k)
    refine hd.congr_deriv ?_
    dsimp only [g']; rw [hcoeff k, Nat.add_sub_cancel]; push_cast
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk1]
  have hg_bound : ∀ k t, t ∈ Metric.ball (0 : ℝ) R → ‖g' k t‖ ≤ u k := by
    intro k t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    dsimp only [g', u]
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    gcongr
  have htsum_deriv : ∀ t ∈ Metric.ball (0 : ℝ) R,
      HasDerivAt (fun s : ℝ ↦ ∑' k : ℕ, g k s) (∑' k : ℕ, g' k t) t :=
    fun t ht ↦ hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
      (convex_ball (0 : ℝ) R).isPreconnected hg_deriv hg_bound (Metric.mem_ball_self hR0)
      (by simp [g]) ht
  have hF_deriv : ∀ t ∈ Metric.ball (0 : ℝ) R,
      HasDerivAt (fun s : ℝ ↦ 2 - 2 * Real.sqrt (1 - s)) (∑' k : ℕ, g' k t) t := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have ht_lt1 : t < 1 := by linarith [(abs_lt.mp ht).2]
    have h1t : 0 < 1 - t := by linarith
    have h1t_d : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    have hs_rpow : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (1 / 2 : ℝ))
        ((0 - 1) * (1 / 2 : ℝ) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) t :=
      h1t_d.rpow_const (Or.inl h1t.ne')
    have hs : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - s))
        ((0 - 1) * (1 / 2 : ℝ) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) t := by
      simpa only [Real.sqrt_eq_rpow] using hs_rpow
    have hF : HasDerivAt (fun s : ℝ ↦ 2 - 2 * Real.sqrt (1 - s))
        (0 - 2 * ((0 - 1) * (1 / 2 : ℝ) * (1 - t) ^ ((1 / 2 : ℝ) - 1))) t :=
      (hasDerivAt_const t (2 : ℝ)).sub (hs.const_mul 2)
    have hnb := (Real.hasSum_negBinom_of_abs_lt_one (a := 1 / 2) (t := t) (by norm_num)
      (by linarith)).tsum_eq
    refine hF.congr_deriv ?_
    rw [hnb, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
    ring
  have heq_ball : Set.EqOn (fun s : ℝ ↦ ∑' k : ℕ, g k s) (fun s : ℝ ↦ 2 - 2 * Real.sqrt (1 - s))
      (Metric.ball (0 : ℝ) R) :=
    (convex_ball (0 : ℝ) R).eqOn_of_fderivWithin_eq
      (fun s hs ↦ (htsum_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hF_deriv s hs).differentiableAt.differentiableWithinAt)
      Metric.isOpen_ball.uniqueDiffOn
      (fun s hs ↦ by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hs,
          fderivWithin_of_isOpen Metric.isOpen_ball hs,
          (htsum_deriv s hs).hasFDerivAt.fderiv, (hF_deriv s hs).hasFDerivAt.fderiv])
      (Metric.mem_ball_self hR0) (by simp [g])
  have hx_mem : x ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx0]; simp only [R]; linarith
  have hsum_x : Summable (fun k : ℕ ↦ g k x) := by
    have hdom : Summable (fun k : ℕ ↦ poch (1 / 2) k / poch 2 k) :=
      (summable_poch_two_div_two (a := 1 / 2) (b := 1) (c := 2) (d := 1)
        (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by norm_num)).congr fun k ↦ by
        simp only [poch_one_eq_factorial]
        field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
    refine Summable.of_nonneg_of_le (fun k ↦ by
      have hp1 : 0 < poch (1 / 2) k := poch_pos (by norm_num) k
      have hp2 : 0 < poch 2 k := poch_pos (by norm_num) k
      dsimp [g]; positivity) (fun k ↦ ?_) hdom
    dsimp [g]
    exact mul_le_of_le_one_right (div_nonneg (poch_pos (by norm_num) k).le
      (poch_pos (by norm_num) k).le) (pow_le_one₀ hx0 hx1.le)
  have hval := heq_ball hx_mem
  dsimp only at hval
  exact hval ▸ hsum_x.hasSum

private lemma tsum_poch_half_one_div_two_sq :
    ∑' k : ℕ, poch (1 / 2) k * poch 1 k / (poch 2 k) ^ 2 = 4 - 4 * Real.log 2 := by
  have hint_term : ∀ k : ℕ,
      ∫ x in (0 : ℝ)..1, (poch (1 / 2) k / poch 2 k) * x ^ k =
        poch (1 / 2) k * poch 1 k / (poch 2 k) ^ 2 := fun k ↦ by
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
      one_pow, sub_zero, poch_one_eq_factorial, poch_two_eq_factorial,
      Nat.factorial_succ, Nat.cast_mul]
    have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hfac, hk1]
  have hs_dom : Summable (fun k : ℕ ↦ poch (1 / 2) k * poch 1 k / (poch 2 k) ^ 2) :=
    (summable_poch_two_div_two (a := 1 / 2) (b := 1) (c := 2) (d := 2)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by norm_num)).congr fun k ↦ by ring
  let F : ℝ → ℝ := fun x ↦ 4 * Real.log (1 + Real.sqrt (1 - x)) - 4 * Real.sqrt (1 - x)
  have hF_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt F ((2 - 2 * Real.sqrt (1 - x)) / x) x := by
    intro x hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hsq : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr h1x
    have h1x_deriv : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have hd_sq_rpow : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (1 / 2 : ℝ))
        ((0 - 1) * (1 / 2 : ℝ) * (1 - x) ^ ((1 / 2 : ℝ) - 1)) x :=
      h1x_deriv.rpow_const (Or.inl h1x.ne')
    have hd_sq : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - s))
        ((0 - 1) * (1 / 2 : ℝ) * (1 - x) ^ ((1 / 2 : ℝ) - 1)) x := by
      simpa only [Real.sqrt_eq_rpow] using hd_sq_rpow
    have h1sq_deriv : HasDerivAt (fun s : ℝ ↦ 1 + Real.sqrt (1 - s))
        (0 + (0 - 1) * (1 / 2 : ℝ) * (1 - x) ^ ((1 / 2 : ℝ) - 1)) x :=
      (hasDerivAt_const x (1 : ℝ)).add hd_sq
    have hd_log : HasDerivAt (fun s : ℝ ↦ Real.log (1 + Real.sqrt (1 - s)))
        ((0 + (0 - 1) * (1 / 2 : ℝ) * (1 - x) ^ ((1 / 2 : ℝ) - 1)) / (1 + Real.sqrt (1 - x))) x :=
      HasDerivAt.log h1sq_deriv (by linarith)
    refine ((hd_log.const_mul 4).sub (hd_sq.const_mul 4)).congr_deriv ?_
    have hrpow_sq : (1 - x) ^ ((1 / 2 : ℝ) - 1) * Real.sqrt (1 - x) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add h1x]
      norm_num
    have hsq_sq : Real.sqrt (1 - x) ^ 2 = 1 - x := Real.sq_sqrt h1x.le
    have hx0 : x ≠ 0 := hx.1.ne'
    have h1sq : 1 + Real.sqrt (1 - x) ≠ 0 := by linarith
    field_simp [hx0, hsq.ne', h1sq]
    nlinarith
  have hF_cont : ContinuousOn F (Icc 0 1) := by
    have h1 : ContinuousOn (fun s : ℝ ↦ Real.sqrt (1 - s)) (Icc 0 1) :=
      (continuous_const.sub continuous_id).sqrt.continuousOn
    refine (continuousOn_const.mul (ContinuousOn.log (continuousOn_const.add h1) fun s hs ↦ ?_)).sub
      (continuousOn_const.mul h1)
    have : 0 ≤ Real.sqrt (1 - s) := Real.sqrt_nonneg _
    change 1 + Real.sqrt (1 - s) ≠ 0
    linarith
  have hint_F : IntervalIntegrable (fun x : ℝ ↦ (2 - 2 * Real.sqrt (1 - x)) / x) volume 0 1 := by
    refine intervalIntegrable_const (c := (2 : ℝ)).mono_fun'
      (Measurable.aestronglyMeasurable (by measurability)) ?_
    change ∀ᵐ x ∂volume.restrict (Ι 0 1), ‖(2 - 2 * Real.sqrt (1 - x)) / x‖ ≤ 2
    rw [ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le zero_le_one]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    have hx0 : 0 < x := hx.1
    have h1x : 0 ≤ 1 - x := by linarith [hx.2]
    have hsq_le : 1 - x ≤ Real.sqrt (1 - x) := by
      nlinarith [Real.sqrt_nonneg (1 - x), Real.sq_sqrt h1x, hx.2]
    have hsq_le1 : Real.sqrt (1 - x) ≤ 1 := by
      nlinarith [Real.sqrt_nonneg (1 - x), Real.sq_sqrt h1x, hx.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hx0.le), div_le_iff₀ hx0]
    linarith
  have hlim0 : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := by
    have h1 := (hF_cont.continuousWithinAt (left_mem_Icc.mpr zero_le_one)).mono_left
      (nhdsWithin_mono 0 (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1)))
    rwa [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one] at h1
  have hlim1 : Tendsto F (𝓝[<] 1) (𝓝 (F 1)) := by
    have h1 := (hF_cont.continuousWithinAt (right_mem_Icc.mpr zero_le_one)).mono_left
      (nhdsWithin_mono 1 (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1)))
    rwa [nhdsWithin_Ioo_eq_nhdsLT zero_lt_one] at h1
  have hFTC : ∫ x in (0 : ℝ)..1, (2 - 2 * Real.sqrt (1 - x)) / x = 4 - 4 * Real.log 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hF_deriv hint_F
      hlim0 hlim1]
    dsimp only [F]
    norm_num
  have hsum_int :
      (∫ x in Ioc (0 : ℝ) 1, ∑' k : ℕ, (poch (1 / 2) k / poch 2 k) * x ^ k) =
        ∑' k : ℕ, ∫ x in Ioc (0 : ℝ) 1, (poch (1 / 2) k / poch 2 k) * x ^ k := by
    refine integral_tsum (fun k ↦ (Continuous.aestronglyMeasurable (by continuity))) ?_
    have hnorm_eq : ∀ k : ℕ,
        (∫⁻ x in Ioc (0 : ℝ) 1, ‖(poch (1 / 2) k / poch 2 k) * x ^ k‖ₑ) =
          ENNReal.ofReal (poch (1 / 2) k * poch 1 k / (poch 2 k) ^ 2) := fun k ↦ by
      have hint_k : IntegrableOn (fun x : ℝ ↦ (poch (1 / 2) k / poch 2 k) * x ^ k) (Ioc 0 1) :=
        Continuous.integrableOn_Ioc (by continuity)
      have hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ (poch (1 / 2) k / poch 2 k) * x ^ k := fun x hx ↦
        mul_nonneg (div_nonneg (poch_pos (by norm_num) k).le (poch_pos (by norm_num) k).le)
          (pow_nonneg hx.1.le k)
      have hcongr : (∫⁻ x in Ioc (0 : ℝ) 1, ‖(poch (1 / 2) k / poch 2 k) * x ^ k‖ₑ) =
          ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal ((poch (1 / 2) k / poch 2 k) * x ^ k) :=
        setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ Real.eNorm_of_nonneg (hnn x hx)
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_k
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hnn)),
        ← intervalIntegral.integral_of_le zero_le_one, hint_term k]
    simp_rw [hnorm_eq]
    have hnn_sum : ∀ k : ℕ, 0 ≤ poch (1 / 2) k * poch 1 k / (poch 2 k) ^ 2 := fun k ↦ by
      have hp1 : 0 < poch (1 / 2) k := poch_pos (by norm_num) k
      have hp2 : 0 < poch 1 k := poch_pos zero_lt_one k
      have hp3 : 0 < poch 2 k := poch_pos (by norm_num) k
      positivity
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn_sum hs_dom]
    exact ENNReal.ofReal_lt_top.ne
  have htsum_eq_ae :
      (fun x : ℝ ↦ ∑' k : ℕ, (poch (1 / 2) k / poch 2 k) * x ^ k) =ᵐ[volume.restrict (Ioc 0 1)]
        fun x : ℝ ↦ (2 - 2 * Real.sqrt (1 - x)) / x := by
    change ∀ᵐ x ∂volume.restrict (Ioc 0 1),
      (∑' k : ℕ, (poch (1 / 2) k / poch 2 k) * x ^ k) = (2 - 2 * Real.sqrt (1 - x)) / x
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    by_cases hx1 : x = 1
    · subst hx1
      simp only [one_pow, mul_one, sub_self, Real.sqrt_zero, mul_zero, sub_zero, div_one]
      exact tsum_poch_half_div_two
    · have hx_lt1 : x < 1 := lt_of_le_of_ne hx.2 hx1
      have hs := (hasSum_poch_half_div_two_mul_pow hx.1.le hx_lt1).tsum_eq
      have hmul : x * (∑' k : ℕ, (poch (1 / 2) k / poch 2 k) * x ^ k) =
          2 - 2 * Real.sqrt (1 - x) := by
        rw [← tsum_mul_left]
        refine (tsum_congr fun k ↦ ?_).trans hs
        rw [pow_succ]; ring
      rw [eq_div_iff hx.1.ne']; linarith
  rw [integral_congr_ae htsum_eq_ae, ← intervalIntegral.integral_of_le zero_le_one,
    hFTC] at hsum_int
  refine (tsum_congr fun k ↦ ?_).trans hsum_int.symm
  rw [← hint_term k, intervalIntegral.integral_of_le zero_le_one]

/-- Seed evaluation `∑' k, (3/2)_k (1)_k / (2)_k^2 = 4 * log 2`. -/
theorem tsum_poch_three_halves_one_div_two_sq :
    ∑' k : ℕ, poch (3 / 2) k * poch 1 k / (poch 2 k) ^ 2 = 4 * Real.log 2 := by
  have hs1 : Summable (fun k : ℕ ↦ poch (1 / 2) k / poch 2 k) :=
    (summable_poch_two_div_two (a := 1 / 2) (b := 1) (c := 2) (d := 1)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by norm_num)).congr fun k ↦ by
      simp only [poch_one_eq_factorial]
      field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
  have hs2 : Summable (fun k : ℕ ↦ poch (1 / 2) k * poch 1 k / (poch 2 k) ^ 2) :=
    (summable_poch_two_div_two (a := 1 / 2) (b := 1) (c := 2) (d := 2)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by norm_num)).congr fun k ↦ by ring
  have hsplit : (∑' k : ℕ, poch (3 / 2) k * poch 1 k / (poch 2 k) ^ 2) =
      2 * (∑' k : ℕ, poch (1 / 2) k / poch 2 k) -
        ∑' k : ℕ, poch (1 / 2) k * poch 1 k / (poch 2 k) ^ 2 := by
    rw [← tsum_mul_left, ← (hs1.mul_left 2).tsum_sub hs2]
    refine tsum_congr fun k ↦ ?_
    have h1 := poch_succ (1 / 2) k
    have h2 := poch_succ_left (1 / 2) k
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h2
    rw [poch_one_eq_factorial, poch_two_eq_factorial, Nat.factorial_succ, Nat.cast_mul]
    have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hfac, hk1]; linarith
  rw [hsplit, tsum_poch_half_div_two, tsum_poch_half_one_div_two_sq]
  ring

private lemma sin_mul_twoFOne_one_sub_three_halves {a : ℝ} (ha_half : a ≠ 1 / 2)
    {u : ℝ} (hu : |u| < Real.pi / 2) :
    Real.sin u * ₂F₁ a (1 - a) (3 / 2) (Real.sin u ^ 2) =
      Real.sin ((1 - 2 * a) * u) / (1 - 2 * a) := by
  set ω : ℝ := 1 - 2 * a
  have hω : ω ≠ 0 := by simp only [ω]; intro h; apply ha_half; linarith
  have hc0 : ∀ n : ℕ, (3 / 2 : ℝ) + n ≠ 0 := fun _ ↦ by positivity
  have hc1 : ∀ n : ℕ, (5 / 2 : ℝ) + n ≠ 0 := fun _ ↦ by positivity
  have hsin_lt1 : ∀ θ ∈ Metric.ball (0 : ℝ) (Real.pi / 2), |Real.sin θ| < 1 := by
    intro θ hθ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hθ
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hθ).1], by linarith [(abs_lt.mp hθ).2]⟩
    have hsc := Real.sin_sq_add_cos_sq θ
    rw [← sq_lt_one_iff_abs_lt_one]
    nlinarith
  have hx_ball : ∀ θ ∈ Metric.ball (0 : ℝ) (Real.pi / 2), ‖Real.sin θ ^ 2‖ < 1 := by
    intro θ hθ
    rw [Real.norm_eq_abs, abs_pow, sq_abs, sq_lt_one_iff_abs_lt_one (Real.sin θ)]
    exact hsin_lt1 θ hθ
  let y : ℝ → ℝ := fun θ ↦ Real.sin θ * ₂F₁ a (1 - a) (3 / 2) (Real.sin θ ^ 2)
  let dy : ℝ → ℝ := fun θ ↦
    Real.cos θ * ₂F₁ a (1 - a) (3 / 2) (Real.sin θ ^ 2) +
      Real.sin θ * (2 * Real.sin θ * Real.cos θ) *
        (a * (1 - a) / (3 / 2)) * ₂F₁ (a + 1) (2 - a) (5 / 2) (Real.sin θ ^ 2)
  have hy_deriv : ∀ θ ∈ Metric.ball (0 : ℝ) (Real.pi / 2), HasDerivAt y (dy θ) θ := by
    intro θ hθ
    have hsq : HasDerivAt (fun s : ℝ ↦ Real.sin s ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
      refine (HasDerivAt.pow (Real.hasDerivAt_sin θ) 2).congr_deriv ?_
      ring
    have hf := (hasDerivAt_ordinaryHypergeometric a (1 - a) hc0 (hx_ball θ hθ)).comp θ hsq
    rw [show (1 - a) + 1 = 2 - a by ring, show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] at hf
    refine ((Real.hasDerivAt_sin θ).mul hf).congr_deriv ?_
    dsimp only [dy]; simp only [Function.comp_apply]; ring
  have hdy_deriv : ∀ θ ∈ Metric.ball (0 : ℝ) (Real.pi / 2), HasDerivAt dy (-ω ^ 2 * y θ) θ := by
    intro θ hθ
    have hsq : HasDerivAt (fun s : ℝ ↦ Real.sin s ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
      refine (HasDerivAt.pow (Real.hasDerivAt_sin θ) 2).congr_deriv ?_
      ring
    have hf0 := (hasDerivAt_ordinaryHypergeometric a (1 - a) hc0 (hx_ball θ hθ)).comp θ hsq
    rw [show (1 - a) + 1 = 2 - a by ring, show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] at hf0
    have hf1 := (hasDerivAt_ordinaryHypergeometric (a + 1) (2 - a) hc1 (hx_ball θ hθ)).comp θ hsq
    have hpre : HasDerivAt (fun s : ℝ ↦
        Real.sin s * (2 * Real.sin s * Real.cos s) * (a * (1 - a) / (3 / 2)))
        ((4 * Real.sin θ * Real.cos θ ^ 2 - 2 * Real.sin θ ^ 3) * (a * (1 - a) / (3 / 2))) θ := by
      have h1 := ((Real.hasDerivAt_sin θ).mul (((Real.hasDerivAt_sin θ).const_mul 2).mul
        (Real.hasDerivAt_cos θ))).mul_const (a * (1 - a) / (3 / 2))
      refine h1.congr_deriv ?_
      simp only [Pi.mul_apply]; ring
    have hd_all := ((Real.hasDerivAt_cos θ).mul hf0).add (hpre.mul hf1)
    have hode := ordinaryHypergeometric_ode a (1 - a) hc0 (hx_ball θ hθ)
    have hd1 := deriv_ordinaryHypergeometric a (1 - a) hc0 (hx_ball θ hθ)
    have hd2 : deriv (deriv (ordinaryHypergeometric a (1 - a) (3 / 2))) (Real.sin θ ^ 2) =
        (a * (1 - a) / (3 / 2)) * ((a + 1) * (2 - a) / (5 / 2) *
          ordinaryHypergeometric (a + 2) (3 - a) (7 / 2) (Real.sin θ ^ 2)) := by
      have hnhd : deriv (ordinaryHypergeometric a (1 - a) (3 / 2)) =ᶠ[𝓝 (Real.sin θ ^ 2)]
          fun w ↦ a * (1 - a) / (3 / 2) * ordinaryHypergeometric (a + 1) (2 - a) (5 / 2) w := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (show Real.sin θ ^ 2 ∈ Metric.ball (0 : ℝ) 1 by
          simpa [Metric.mem_ball, dist_zero_right] using hx_ball θ hθ)] with w hw
        rw [Metric.mem_ball, dist_zero_right] at hw
        have h := deriv_ordinaryHypergeometric a (1 - a) hc0 hw
        rw [show (1 - a) + 1 = 2 - a by ring, show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] at h
        exact h
      rw [Filter.EventuallyEq.deriv_eq hnhd]
      have h2 := ((hasDerivAt_ordinaryHypergeometric (a + 1) (2 - a) hc1 (hx_ball θ hθ)).const_mul
        (a * (1 - a) / (3 / 2))).deriv
      rw [show (a + 1) + 1 = a + 2 by ring, show (2 - a) + 1 = 3 - a by ring,
        show (5 / 2 : ℝ) + 1 = 7 / 2 by norm_num] at h2
      exact h2
    rw [hd1, hd2, show (1 - a) + 1 = 2 - a by ring,
      show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] at hode
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linear_combination hsc
    refine hd_all.congr_deriv ?_
    dsimp only [y, ω]
    simp only [Function.comp_apply]
    rw [show (a + 1) + 1 = a + 2 by ring, show (2 - a) + 1 = 3 - a by ring,
      show (5 / 2 : ℝ) + 1 = 7 / 2 by norm_num]
    ring_nf
    rw [hcos2, show (1 : ℝ) + a = a + 1 by ring, show (2 : ℝ) + a = a + 2 by ring]
    linear_combination 4 * Real.sin θ * hode
  let E : ℝ → ℝ := fun θ ↦
    (y θ - Real.sin (ω * θ) / ω) ^ 2 + ((dy θ - Real.cos (ω * θ)) / ω) ^ 2
  have hE_deriv : ∀ θ ∈ Metric.ball (0 : ℝ) (Real.pi / 2), HasDerivAt E 0 θ := by
    intro θ hθ
    have hsinω : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s) / ω) (Real.cos (ω * θ)) θ := by
      refine (((Real.hasDerivAt_sin (ω * θ)).comp θ
        ((hasDerivAt_id θ).const_mul ω)).div_const ω).congr_deriv ?_
      field_simp [hω]
    have hcosω : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-ω * Real.sin (ω * θ)) θ := by
      refine ((Real.hasDerivAt_cos (ω * θ)).comp θ
        ((hasDerivAt_id θ).const_mul ω)).congr_deriv ?_
      ring
    have h1 := ((hy_deriv θ hθ).sub hsinω).pow 2
    have h2 := (((hdy_deriv θ hθ).sub hcosω).div_const ω).pow 2
    refine (h1.add h2).congr_deriv ?_
    simp only [Pi.sub_apply]; field_simp [hω]; ring
  have hE_zero : Set.EqOn E (fun _ : ℝ ↦ 0) (Metric.ball (0 : ℝ) (Real.pi / 2)) :=
    (convex_ball (0 : ℝ) (Real.pi / 2)).eqOn_of_fderivWithin_eq
      (fun s hs ↦ (hE_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s _ ↦ (hasDerivAt_const s (0 : ℝ)).differentiableAt.differentiableWithinAt)
      Metric.isOpen_ball.uniqueDiffOn
      (fun s hs ↦ by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hs,
          fderivWithin_of_isOpen Metric.isOpen_ball hs,
          (hE_deriv s hs).hasFDerivAt.fderiv, (hasDerivAt_const s (0 : ℝ)).hasFDerivAt.fderiv])
      (Metric.mem_ball_self Real.pi_div_two_pos)
      (by simp [E, y, dy, ordinaryHypergeometric_zero])
  have hu_mem : u ∈ Metric.ball (0 : ℝ) (Real.pi / 2) := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hu
  have hEu := hE_zero hu_mem
  dsimp only [E, y] at hEu
  have hsq0 : (Real.sin u * ₂F₁ a (1 - a) (3 / 2) (Real.sin u ^ 2) -
      Real.sin (ω * u) / ω) ^ 2 = 0 := by
    nlinarith [sq_nonneg ((dy u - Real.cos (ω * u)) / ω)]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

private lemma continuousOn_twoFOne_one_sub_three_halves {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ContinuousOn (₂F₁ a (1 - a) (3 / 2 : ℝ)) (Icc (0 : ℝ) 1) := by
  let coeff : ℕ → ℝ := fun k ↦ poch a k * poch (1 - a) k / (poch (3 / 2) k * poch 1 k)
  have hs_abs : Summable (fun k : ℕ ↦ |coeff k|) :=
    summable_abs_poch_two_div_two (a := a) (b := 1 - a) (c := 3 / 2) (d := 1)
      (fun k ↦ by have := Nat.cast_nonneg (α := ℝ) k; linarith)
      (fun k ↦ by have := Nat.cast_nonneg (α := ℝ) k; linarith) (by norm_num)
  have hcont : ContinuousOn (fun z : ℝ ↦ ∑' k : ℕ, coeff k * z ^ k) (Icc (0 : ℝ) 1) :=
    continuousOn_tsum (fun k ↦ (continuous_const.mul (continuous_id.pow k)).continuousOn) hs_abs
      (fun k z hz ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hz.1]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hz.1 hz.2))
  refine hcont.congr fun z _ ↦ ?_
  rw [ordinaryHypergeometric_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  simp only [coeff, poch_def, ascPochhammer_eval_one, smul_eq_mul, div_eq_mul_inv]
  ring

private lemma tsum_poch_one_sub_div_three_halves_sq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (ha_half : a ≠ 1 / 2) :
    ∑' k : ℕ, poch a k * poch (1 - a) k / (poch (3 / 2) k) ^ 2 =
      (1 / (1 - 2 * a) ^ 2) * (1 - Real.cos ((1 - 2 * a) * Real.pi / 2)) := by
  set ω : ℝ := 1 - 2 * a
  have hω : ω ≠ 0 := by simp only [ω]; intro h; apply ha_half; linarith
  have hbeta_k : ∀ k : ℕ,
      poch 1 k / poch (3 / 2) k = ∫ t in (0 : ℝ)..1, (4 * t * (1 - t)) ^ k := fun k ↦ by
    have hb := TauCeti.integral_rpow_mul_one_sub_rpow (a := (k : ℝ) + 1) (b := (k : ℝ) + 1)
      (by positivity) (by positivity)
    rw [add_sub_cancel_right, ProbabilityTheory.beta] at hb
    have hpow : (fun t : ℝ ↦ (4 * t * (1 - t)) ^ k) =
        fun t : ℝ ↦ (4 : ℝ) ^ k * (t ^ (k : ℝ) * (1 - t) ^ (k : ℝ)) := by
      ext t; simp only [Real.rpow_natCast]
      rw [show (4 : ℝ) * t * (1 - t) = 4 * (t * (1 - t)) by ring, mul_pow, mul_pow]
    have hG2 : Real.Gamma ((k : ℝ) + 1 + ((k : ℝ) + 1)) = ((2 * k + 1)! : ℝ) := by
      have hcast : (k : ℝ) + 1 + ((k : ℝ) + 1) = ((2 * k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast, Real.Gamma_nat_eq_factorial]
    have hG1 : Real.Gamma ((k : ℝ) + 1) = (k ! : ℝ) := Real.Gamma_nat_eq_factorial k
    rw [hpow, intervalIntegral.integral_const_mul, hb, poch_one_eq_factorial,
      poch_three_halves_eq, hG2, hG1]
    have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    have hfac2 : ((2 * k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * k + 1).factorial_ne_zero
    field_simp [h4, hfac2]
  have hs_dom : Summable (fun k : ℕ ↦ poch a k * poch (1 - a) k / (poch (3 / 2) k) ^ 2) :=
    (summable_poch_two_div_two (a := a) (b := 1 - a) (c := 3 / 2) (d := 3 / 2)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by norm_num)).congr fun k ↦ by ring
  have hsum_int :
      (∫ t in Ioc (0 : ℝ) 1, ∑' k : ℕ,
        (poch a k * poch (1 - a) k / (poch (3 / 2) k * poch 1 k)) * (4 * t * (1 - t)) ^ k) =
        ∑' k : ℕ, ∫ t in Ioc (0 : ℝ) 1,
          (poch a k * poch (1 - a) k / (poch (3 / 2) k * poch 1 k)) * (4 * t * (1 - t)) ^ k := by
    refine integral_tsum (fun k ↦ (Continuous.aestronglyMeasurable (by continuity))) ?_
    have hnorm_eq : ∀ k : ℕ,
        (∫⁻ t in Ioc (0 : ℝ) 1,
          ‖(poch a k * poch (1 - a) k / (poch (3 / 2) k * poch 1 k)) * (4 * t * (1 - t)) ^ k‖ₑ) =
          ENNReal.ofReal (poch a k * poch (1 - a) k / (poch (3 / 2) k) ^ 2) := fun k ↦ by
      have hint_k : IntegrableOn (fun t : ℝ ↦
          (poch a k * poch (1 - a) k / (poch (3 / 2) k * poch 1 k)) * (4 * t * (1 - t)) ^ k)
          (Ioc 0 1) := Continuous.integrableOn_Ioc (by continuity)
      have hnn : ∀ t ∈ Ioc (0 : ℝ) 1,
          0 ≤ (poch a k * poch (1 - a) k / (poch (3 / 2) k * poch 1 k)) *
            (4 * t * (1 - t)) ^ k := by
        intro t ht
        have hpa : 0 < poch a k := poch_pos ha0 k
        have hpb : 0 < poch (1 - a) k := poch_pos (by linarith) k
        have hpc : 0 < poch (3 / 2) k := poch_pos (by norm_num) k
        have hp1 : 0 < poch 1 k := poch_pos zero_lt_one k
        have h4t : 0 ≤ 4 * t * (1 - t) := by nlinarith [ht.1, ht.2]
        positivity
      have hcongr : (∫⁻ t in Ioc (0 : ℝ) 1,
            ‖(poch a k * poch (1 - a) k / (poch (3 / 2) k * poch 1 k)) * (4 * t * (1 - t)) ^ k‖ₑ) =
          ∫⁻ t in Ioc (0 : ℝ) 1,
            ENNReal.ofReal ((poch a k * poch (1 - a) k / (poch (3 / 2) k * poch 1 k)) *
              (4 * t * (1 - t)) ^ k) :=
        setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ Real.eNorm_of_nonneg (hnn t ht)
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_k
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hnn)),
        ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
        ← hbeta_k k]
      congr 1
      have hp1 : poch 1 k ≠ 0 := (poch_pos zero_lt_one k).ne'
      field_simp [hp1]
    simp_rw [hnorm_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
      have hpa : 0 < poch a k := poch_pos ha0 k
      have hpb : 0 < poch (1 - a) k := poch_pos (by linarith) k
      positivity) hs_dom]
    exact ENNReal.ofReal_lt_top.ne
  have htsum_eq_ae :
      (fun t : ℝ ↦ ∑' k : ℕ,
        (poch a k * poch (1 - a) k / (poch (3 / 2) k * poch 1 k)) * (4 * t * (1 - t)) ^ k)
        =ᵐ[volume.restrict (Ioc 0 1)]
        fun t : ℝ ↦ ₂F₁ a (1 - a) (3 / 2) (4 * t * (1 - t)) := by
    change ∀ᵐ t ∂volume.restrict (Ioc 0 1),
      (∑' k : ℕ, (poch a k * poch (1 - a) k / (poch (3 / 2) k * poch 1 k)) *
        (4 * t * (1 - t)) ^ k) = ₂F₁ a (1 - a) (3 / 2) (4 * t * (1 - t))
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun t _ ↦ ?_
    rw [ordinaryHypergeometric_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    simp only [poch_def, ascPochhammer_eval_one, smul_eq_mul, div_eq_mul_inv]
    ring
  let g_ext : ℝ → ℝ := fun t ↦ ₂F₁ a (1 - a) (3 / 2) (max 0 (min 1 (4 * t * (1 - t))))
  have hg_ext_cont : Continuous g_ext :=
    (continuousOn_twoFOne_one_sub_three_halves ha0 ha1).comp_continuous (by fun_prop) fun t ↦
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hg_ext_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      g_ext t = ₂F₁ a (1 - a) (3 / 2) (4 * t * (1 - t)) := by
    intro t ht
    have h0 : 0 ≤ 4 * t * (1 - t) := by nlinarith [ht.1, ht.2]
    have h1 : 4 * t * (1 - t) ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * t)]
    dsimp only [g_ext]
    rw [min_eq_right h1, max_eq_right h0]
  have hsymm_int : ∫ t in (0 : ℝ)..1, ₂F₁ a (1 - a) (3 / 2) (4 * t * (1 - t)) =
      2 * ∫ t in (0 : ℝ)..(1 / 2), ₂F₁ a (1 - a) (3 / 2) (4 * t * (1 - t)) := by
    have h1 : ∫ t in (0 : ℝ)..1, ₂F₁ a (1 - a) (3 / 2) (4 * t * (1 - t)) =
        ∫ t in (0 : ℝ)..1, g_ext t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht; exact (hg_ext_eq t ht).symm
    have h2 : ∫ t in (0 : ℝ)..(1 / 2), ₂F₁ a (1 - a) (3 / 2) (4 * t * (1 - t)) =
        ∫ t in (0 : ℝ)..(1 / 2), g_ext t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at ht
        exact (hg_ext_eq t ⟨ht.1, by linarith [ht.2]⟩).symm
    rw [h1, h2]
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := 1 / 2) (c := 1)
      (hg_ext_cont.intervalIntegrable (μ := volume) 0 (1 / 2))
      (hg_ext_cont.intervalIntegrable (μ := volume) (1 / 2) 1)).symm
    have hcomp := intervalIntegral.integral_comp_sub_left g_ext (1 : ℝ) (a := (1 / 2 : ℝ)) (b := 1)
    rw [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcomp
    have hcongr : (∫ x in (1 / 2 : ℝ)..1, g_ext (1 - x)) = ∫ t in (1 / 2 : ℝ)..1, g_ext t :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hx
        rw [hg_ext_eq (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩,
          hg_ext_eq x ⟨by linarith [hx.1], hx.2⟩]
        ring_nf
    linarith
  have hpi4 : (0 : ℝ) ≤ Real.pi / 4 := by positivity
  have htrig_sub : ∫ t in (0 : ℝ)..(1 / 2), ₂F₁ a (1 - a) (3 / 2) (4 * t * (1 - t)) =
      ∫ θ in (0 : ℝ)..(Real.pi / 4), Real.sin (ω * (2 * θ)) / ω := by
    have hsin_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 4),
        HasDerivAt (fun s : ℝ ↦ Real.sin s ^ 2) (2 * Real.sin θ * Real.cos θ) θ := fun θ _ ↦ by
      refine (HasDerivAt.pow (Real.hasDerivAt_sin θ) 2).congr_deriv ?_
      ring
    have hcomp := intervalIntegral.integral_comp_mul_deriv
      (f := fun θ : ℝ ↦ Real.sin θ ^ 2)
      (f' := fun θ : ℝ ↦ 2 * Real.sin θ * Real.cos θ)
      (g := g_ext)
      (a := (0 : ℝ)) (b := Real.pi / 4)
      hsin_deriv
      ((by fun_prop : Continuous fun θ : ℝ ↦ 2 * Real.sin θ * Real.cos θ).continuousOn)
      hg_ext_cont
    rw [Real.sin_zero, zero_pow two_ne_zero, Real.sin_pi_div_four,
      show (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num] at hcomp
    have h2 : ∫ t in (0 : ℝ)..(1 / 2), ₂F₁ a (1 - a) (3 / 2) (4 * t * (1 - t)) =
        ∫ t in (0 : ℝ)..(1 / 2), g_ext t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at ht
        exact (hg_ext_eq t ⟨ht.1, by linarith [ht.2]⟩).symm
    rw [h2, ← hcomp, intervalIntegral.integral_of_le hpi4, intervalIntegral.integral_of_le hpi4,
      MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
      MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    rw [Function.comp_apply, hg_ext_eq (Real.sin θ ^ 2)
      ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one _).mpr (Real.abs_sin_le_one θ)⟩]
    have h4sc : 4 * Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) = Real.sin (2 * θ) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      rw [Real.sin_two_mul]
      linear_combination (4 * Real.sin θ ^ 2) * hsc.symm
    have h2θ_abs : |2 * θ| < Real.pi / 2 := by
      rw [abs_of_pos (by linarith [hθ.1])]; linarith [hθ.2]
    have hmain := sin_mul_twoFOne_one_sub_three_halves ha_half h2θ_abs
    rw [h4sc, ← hmain, Real.sin_two_mul]
    ring
  have heval_trig : ∫ θ in (0 : ℝ)..(Real.pi / 4), Real.sin (ω * (2 * θ)) / ω =
      (1 / (2 * ω ^ 2)) * (1 - Real.cos (ω * Real.pi / 2)) := by
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 4),
        HasDerivAt (fun s : ℝ ↦ -Real.cos (ω * (2 * s)) / (2 * ω ^ 2))
          (Real.sin (ω * (2 * θ)) / ω) θ := by
      intro θ _
      have hlin : HasDerivAt (fun s : ℝ ↦ ω * (2 * s)) (ω * 2) θ := by
        simpa using ((hasDerivAt_id θ).const_mul 2).const_mul ω
      refine ((((Real.hasDerivAt_cos (ω * (2 * θ))).comp θ hlin).neg).div_const
        (2 * ω ^ 2)).congr_deriv ?_
      field_simp [hω]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.sin (ω * (2 * θ)) / ω).intervalIntegrable _ _)]
    simp only [mul_zero, Real.cos_zero]
    rw [show ω * (2 * (Real.pi / 4)) = ω * Real.pi / 2 by ring]
    field_simp [hω]; ring
  rw [integral_congr_ae htsum_eq_ae, ← intervalIntegral.integral_of_le zero_le_one,
    hsymm_int, htrig_sub, heval_trig] at hsum_int
  refine (tsum_congr fun k ↦ ?_).trans (hsum_int.symm.trans ?_)
  · rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      ← hbeta_k k]
    have hp1 : poch 1 k ≠ 0 := (poch_pos zero_lt_one k).ne'
    field_simp [hp1]
  · dsimp only [ω]
    have hω2 : (1 - 2 * a) ^ 2 ≠ 0 := pow_ne_zero 2 hω
    field_simp [hω2]

/-- Seed evaluation `∑' k, (1/3)_k (2/3)_k / (3/2)_k^2 = 9 - 9 * √3 / 2`. -/
theorem tsum_poch_third_two_thirds_div_three_halves_sq :
    ∑' k : ℕ, poch (1 / 3) k * poch (2 / 3) k / (poch (3 / 2) k) ^ 2 =
      9 - 9 * Real.sqrt 3 / 2 := by
  have h := tsum_poch_one_sub_div_three_halves_sq (a := 1 / 3) (by norm_num) (by norm_num)
    (by norm_num)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
    show (1 : ℝ) - 2 * (1 / 3) = 1 / 3 by norm_num,
    show (1 / 3 : ℝ) * Real.pi / 2 = Real.pi / 6 by ring,
    Real.cos_pi_div_six] at h
  linarith

/-- Seed evaluation `∑' k, (1/4)_k (3/4)_k / (3/2)_k^2 = 4 - 2 * √2`. -/
theorem tsum_poch_fourth_three_fourths_div_three_halves_sq :
    ∑' k : ℕ, poch (1 / 4) k * poch (3 / 4) k / (poch (3 / 2) k) ^ 2 =
      4 - 2 * Real.sqrt 2 := by
  have h := tsum_poch_one_sub_div_three_halves_sq (a := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
    show (1 : ℝ) - 2 * (1 / 4) = 1 / 2 by norm_num,
    show (1 / 2 : ℝ) * Real.pi / 2 = Real.pi / 4 by ring,
    Real.cos_pi_div_four] at h
  linarith

end FamilyOneSeeds

end Papers.arxiv_2305_00626

end
