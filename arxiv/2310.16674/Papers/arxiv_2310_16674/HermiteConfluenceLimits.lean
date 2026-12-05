module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne, "Connecting exceptional
   orthogonal polynomials of different kind", arXiv:2310.16674,
   https://arxiv.org/abs/2310.16674, DOI: https://doi.org/10.1063/5.0186779. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.AskeyLimits
public import Papers.arxiv_2310_16674.ExceptionalHermite
public import Papers.arxiv_2310_16674.ExceptionalLaguerre
public import Papers.arxiv_2310_16674.ExceptionalJacobiDefs

/-!
# Type-III $X_m$-Jacobi and $X_m$-Laguerre to $X_m$-Hermite Limits (`arxiv-2310.16674`)

Formalizes Section III.B symmetric type-III $X_m$-Jacobi and $X_m$-Laguerre confluence limits to
even-codimension $X_m$-Hermite polynomials, including real
and complex variants and odd-codimension sign-flip sharpness theorems.

## Main declarations

* `Papers.arxiv_2310_16674.tendsto_xJacobiIII_to_xHermiteIII_complex`,
  `tendsto_xJacobiIII_to_xHermiteIII`, `tendsto_xJacobiIII_to_xHermiteIIIReal`,
  `tendsto_xJacobiIII_odd_codim_sharpness`
* `Papers.arxiv_2310_16674.tendsto_xLaguerreIII_to_xHermiteIII_complex`,
  `tendsto_xLaguerreIII_to_xHermiteIII`, `tendsto_xLaguerreIII_to_xHermiteIIIReal`,
  `tendsto_xLaguerreIII_odd_codim_sharpness`

## Source correspondence

* `main.tex`, Section III.B (`\label{eq:jh3}`,
  lines 527--622).

## Formalization Notes

* `tendsto_xJacobiIII_odd_codim_sharpness` and `tendsto_xLaguerreIII_odd_codim_sharpness` witness
  the even-codimension hypothesis required in Section III.B (`README.md#formalization-notes`).
-/

@[expose] public section

noncomputable section

open Finset Filter Polynomial
open scoped Nat Topology

namespace Papers.arxiv_2310_16674

/-! ### Section 1: Shared Asymptotic, Casting, and Degree-`2` Jacobi Helpers -/

section Helpers

private lemma ofReal_eval_poly (p : ℝ[X]) (y : ℝ) :
    ((p.eval y : ℝ) : ℂ) = (p.map (algebraMap ℝ ℂ)).eval (y : ℂ) := by
  change algebraMap ℝ ℂ (p.eval y) = (p.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ y)
  rw [eval_eq_sum_range, eval_map, eval₂_eq_sum_range, map_sum]; simp

private lemma map_xJacobiIII {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) (α β : K) (m n : ℕ) :
    (xJacobiIII K α β m n).map f = xJacobiIII L (f α) (f β) m n := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  by_cases hn : m + 1 ≤ n
  · rw [xJacobiIII_of_ge K α β hn, xJacobiIII_of_ge L (f α) (f β) hn]
    simp [map_monicJacobi, map_ofNat]
  · rw [xJacobiIII_def, xJacobiIII_def, ite_eq_right hn0, ite_eq_right hn,
      ite_eq_right hn0, ite_eq_right hn, Polynomial.map_zero]

private lemma map_xLaguerreIII {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) (α : K) (m n : ℕ) :
    (xLaguerreIII K α m n).map f = xLaguerreIII L (f α) m n := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  by_cases hn : m + 1 ≤ n
  · rw [xLaguerreIII_of_ge K α hn, xLaguerreIII_of_ge L (f α) hn]
    simp [Polynomial.map_comp, map_monicLaguerre]
  · rw [xLaguerreIII_def, xLaguerreIII_def, ite_eq_right hn0, ite_eq_right hn,
      ite_eq_right hn0, ite_eq_right hn, Polynomial.map_zero]

private lemma ofReal_eval_xJacobiIII (α β y : ℝ) (m n : ℕ) :
    (((xJacobiIII ℝ α β m n).eval y : ℝ) : ℂ) =
      (xJacobiIII ℂ (α : ℂ) (β : ℂ) m n).eval (y : ℂ) := by
  rw [ofReal_eval_poly, map_xJacobiIII]; rfl

private lemma ofReal_eval_xLaguerreIII (α y : ℝ) (m n : ℕ) :
    (((xLaguerreIII ℝ α m n).eval y : ℝ) : ℂ) =
      (xLaguerreIII ℂ (α : ℂ) m n).eval (y : ℂ) := by
  rw [ofReal_eval_poly, map_xLaguerreIII]; rfl

private lemma ofReal_eval_xHermiteIIIReal (k n : ℕ) (x : ℝ) :
    (((xHermiteIIIReal k n).eval x : ℝ) : ℂ) = (xHermiteIII (2 * k) n).eval (x : ℂ) := by
  rw [ofReal_eval_poly, xHermiteIIIReal_map]

private lemma tendsto_ofReal {f : ℝ → ℝ} {l : ℝ} (hf : Tendsto f atTop (𝓝 l)) :
    Tendsto (fun α : ℝ ↦ ((f α : ℝ) : ℂ)) atTop (𝓝 (l : ℂ)) :=
  (Complex.continuous_ofReal.tendsto l).comp hf

private lemma tendsto_one_add_div (r : ℝ) :
    Tendsto (fun β : ℝ ↦ 1 + r / β) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop tendsto_id)

private lemma tendsto_ratio_linear (a b : ℝ) :
    Tendsto (fun β : ℝ ↦ (β + a) / (β + b)) atTop (𝓝 1) := by
  have h := (tendsto_one_add_div a).div (tendsto_one_add_div b) one_ne_zero
  rw [div_one] at h; refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  change (1 + a / β) / (1 + b / β) = (β + a) / (β + b); field_simp [hβ.ne']

private lemma tendsto_inv_one_add_div (r : ℝ) :
    Tendsto (fun β : ℝ ↦ β / (β + r)) atTop (𝓝 1) := by
  simpa using tendsto_ratio_linear 0 r

private lemma tendsto_two_mul_ratio_linear (a b : ℝ) :
    Tendsto (fun α : ℝ ↦ (2 * α + a) / (2 * α + b)) atTop (𝓝 1) :=
  (tendsto_ratio_linear a b).comp (tendsto_id.const_mul_atTop zero_lt_two)

private lemma tendsto_div_two_mul_add (b : ℝ) :
    Tendsto (fun α : ℝ ↦ α / (2 * α + b)) atTop (𝓝 (1 / 2)) := by
  have h0 : Tendsto (fun α : ℝ ↦ 2 + b / α) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).add (tendsto_const_nhds.div_atTop tendsto_id)
  have hinv := h0.inv₀ two_ne_zero; rw [inv_eq_one_div] at hinv; refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα; field_simp [hα.ne']

private lemma rpow_nat_split {y : ℝ} (hy : 0 < y) {m n : ℕ} (hmn : m ≤ n) :
    y ^ ((n : ℝ) / 2) = y ^ ((m : ℝ) / 2) * y ^ (((n - m : ℕ) : ℝ) / 2) := by
  rw [show (n : ℝ) / 2 = (m : ℝ) / 2 + ((n - m : ℕ) : ℝ) / 2 by rw [Nat.cast_sub hmn]; ring,
    Real.rpow_add hy]

private lemma rpow_nat_split_two {y : ℝ} (hy : 0 < y) {m n : ℕ} (hm : 1 ≤ m) (hn : m + 1 ≤ n) :
    y ^ ((n : ℝ) / 2) =
      y * (y ^ (((m - 1 : ℕ) : ℝ) / 2) * y ^ (((n - m - 1 : ℕ) : ℝ) / 2)) := by
  have hn_eq : (n : ℝ) / 2 = 1 + (((m - 1 : ℕ) : ℝ) / 2 + ((n - m - 1 : ℕ) : ℝ) / 2) := by
    rw [Nat.cast_sub hm, Nat.cast_sub (by omega : 1 ≤ n - m), Nat.cast_sub (by omega : m ≤ n),
      Nat.cast_one]; ring
  rw [hn_eq, Real.rpow_add hy, Real.rpow_one, Real.rpow_add hy]

end Helpers

/-! ### Section 4: Going from $X_m$-Jacobi or $X_m$-Laguerre to $X_m$-Hermite EOPs -/

section ToHermiteEOP

private lemma tendsto_xJacobiIII_to_xHermiteIII_general {m n : ℕ} (hn : m + 1 ≤ n) (z : ℂ) :
    Tendsto (fun α : ℝ ↦ ((α ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        (xJacobiIII ℂ (α : ℂ) (α : ℂ) m n).eval (z / (Real.sqrt α : ℂ)))
      atTop (𝓝 ((-1 : ℂ) ^ m * (xHermiteIII m n).eval z)) := by
  let w : ℝ → ℂ := fun α ↦ z / (Real.sqrt α : ℂ)
  have hrat := tendsto_ofReal
    (tendsto_two_mul_ratio_linear ((n : ℝ) - (m : ℝ) - 1) ((n : ℝ) - 2 * (m : ℝ) - 1))
  rw [Complex.ofReal_one] at hrat
  have hden := tendsto_ofReal (tendsto_div_two_mul_add ((n : ℝ) - 2 * (m : ℝ) - 1))
  rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num] at hden
  have hPm : Tendsto (fun α : ℝ ↦ ((α ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
      (monicJacobi ℂ (-(α : ℂ)) (-(α : ℂ)) m).eval (w α)) atTop
      (𝓝 ((-Complex.I) ^ m * (monicHermite ℂ m).eval (Complex.I * z))) :=
    Polynomial.tendsto_monicJacobi_symm_neg_to_monicHermite_complex z m
  have hPnm : Tendsto (fun α : ℝ ↦ ((α ^ (((n - m : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
      (monicJacobi ℂ ((α + (-1 : ℝ) : ℝ) : ℂ) ((α + (-1 : ℝ) : ℝ) : ℂ) (n - m)).eval (w α)) atTop
      (𝓝 ((monicHermite ℂ (n - m)).eval z)) :=
    Polynomial.tendsto_monicJacobi_symm_to_monicHermite_complex_shift (-1) z (n - m)
  have hT1 := (hrat.mul hPm).mul hPnm
  have h1z2 : Tendsto (fun α : ℝ ↦ (1 : ℂ) - z ^ 2 / (α : ℂ)) atTop (𝓝 1) := by
    have hz0 : Tendsto (fun α : ℝ ↦ z ^ 2 * ((α⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa using (tendsto_ofReal tendsto_inv_atTop_zero).const_mul (z ^ 2)
    simpa [Complex.ofReal_inv, div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℂ))).sub hz0
  have hT2 : Tendsto (fun α : ℝ ↦ if m = 0 then (0 : ℂ)
      else (((α / (2 * α + ((n : ℝ) - 2 * (m : ℝ) - 1)) : ℝ) : ℂ) * (m : ℂ) *
        (1 - z ^ 2 / (α : ℂ))) * (((α ^ (((m - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          (monicJacobi ℂ ((-α + 1 : ℝ) : ℂ) ((-α + 1 : ℝ) : ℂ) (m - 1)).eval (w α)) *
        (((α ^ (((n - m - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          (monicJacobi ℂ (α : ℂ) (α : ℂ) (n - m - 1)).eval (w α)))
      atTop (𝓝 ((-1 : ℂ) ^ m * Complex.I ^ m * (Complex.I * ((m : ℂ) / 2)) *
        (monicHermite ℂ (m - 1)).eval (Complex.I * z) *
        (monicHermite ℂ (n - m - 1)).eval z)) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [ite_true, Nat.cast_zero, zero_div, mul_zero, zero_mul]; exact tendsto_const_nhds
    · simp only [hm.ne', ite_false]
      have hPm1 := Polynomial.tendsto_monicJacobi_symm_neg_to_monicHermite_complex_shift 1 z (m - 1)
      have hPnm1 := Polynomial.tendsto_monicJacobi_symm_to_monicHermite_complex z (n - m - 1)
      have hm' := (((hden.mul_const (m : ℂ)).mul h1z2).mul hPm1).mul hPnm1
      have hpow : (1 / 2 : ℂ) * (m : ℂ) * 1 *
            ((-Complex.I) ^ (m - 1) * (monicHermite ℂ (m - 1)).eval (Complex.I * z)) *
            (monicHermite ℂ (n - m - 1)).eval z =
          (-1 : ℂ) ^ m * Complex.I ^ m * (Complex.I * ((m : ℂ) / 2)) *
            (monicHermite ℂ (m - 1)).eval (Complex.I * z) *
            (monicHermite ℂ (n - m - 1)).eval z := by
        have hm1_pow : (-1 : ℂ) ^ m = (-1 : ℂ) ^ (m - 1) * (-1) := by
          nth_rw 1 [show m = (m - 1) + 1 by omega]; rw [pow_succ]
        have hI_pow : Complex.I ^ m = Complex.I ^ (m - 1) * Complex.I := by
          nth_rw 1 [show m = (m - 1) + 1 by omega]; rw [pow_succ]
        have hI : (-1 : ℂ) ^ m * Complex.I ^ m * Complex.I = (-Complex.I) ^ (m - 1) := by
          rw [hm1_pow, hI_pow, show (-Complex.I : ℂ) = (-1) * Complex.I by ring, mul_pow]
          calc (-1 : ℂ) ^ (m - 1) * (-1) * (Complex.I ^ (m - 1) * Complex.I) * Complex.I
              = (-1 : ℂ) ^ (m - 1) * Complex.I ^ (m - 1) * ((-1) * (Complex.I * Complex.I)) := by
                  ring
            _ = (-1 : ℂ) ^ (m - 1) * Complex.I ^ (m - 1) := by rw [Complex.I_mul_I]; ring
        have hrearrange : (-1 : ℂ) ^ m * Complex.I ^ m * (Complex.I * ((m : ℂ) / 2)) =
            ((-1 : ℂ) ^ m * Complex.I ^ m * Complex.I) * ((m : ℂ) / 2) := by ring
        rw [hrearrange, hI]; ring
      rwa [hpow] at hm'
  have hcomb := hT1.add hT2
  have htarget : 1 * ((-Complex.I) ^ m * (monicHermite ℂ m).eval (Complex.I * z)) *
          (monicHermite ℂ (n - m)).eval z +
        (-1 : ℂ) ^ m * Complex.I ^ m * (Complex.I * ((m : ℂ) / 2)) *
          (monicHermite ℂ (m - 1)).eval (Complex.I * z) * (monicHermite ℂ (n - m - 1)).eval z =
      (-1 : ℂ) ^ m * (xHermiteIII m n).eval z := by
    rw [xHermiteIII_of_ge hn]; simp only [eval_mul, eval_add, eval_C, eval_comp, eval_X]
    rw [show (-Complex.I) ^ m = (-1 : ℂ) ^ m * Complex.I ^ m by
      rw [← mul_pow, show (-1 : ℂ) * Complex.I = -Complex.I by ring]]; ring
  rw [htarget] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (max (0 : ℝ) (((2 * m + 1 : ℕ) : ℝ) - (n : ℝ)))] with α hα
  have hα0 : 0 < α := lt_of_le_of_lt (le_max_left _ _) hα
  have hden_r : 2 * α + ((n : ℝ) - 2 * (m : ℝ) - 1) ≠ 0 := by
    have hlt := lt_of_le_of_lt (le_max_right _ _) hα; push_cast at hlt; linarith
  have hden_c : (2 * (α : ℂ) + ((n : ℂ) - 2 * (m : ℂ) - 1)) ≠ 0 := by
    rw [show 2 * (α : ℂ) + ((n : ℂ) - 2 * (m : ℂ) - 1) =
      ((2 * α + ((n : ℝ) - 2 * (m : ℝ) - 1) : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr hden_r
  rw [xJacobiIII_of_ge ℂ (α : ℂ) (α : ℂ) hn]
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_one, eval_X]
  change _ = ((α ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
    (((α : ℂ) + (α : ℂ) + (n : ℂ) - 2 * (m : ℂ) - 1)⁻¹ *
      (((α : ℂ) + (α : ℂ) + (n : ℂ) - (m : ℂ) - 1) *
          (monicJacobi ℂ (-(α : ℂ)) (-(α : ℂ)) m).eval (w α) *
          (monicJacobi ℂ ((α : ℂ) - 1) ((α : ℂ) - 1) (n - m)).eval (w α) +
        (m : ℂ) * (1 - (w α) ^ 2) *
          (monicJacobi ℂ (-(α : ℂ) + 1) (-(α : ℂ) + 1) (m - 1)).eval (w α) *
          (monicJacobi ℂ (α : ℂ) (α : ℂ) (n - m - 1)).eval (w α)))
  rw [show 1 - (w α) ^ 2 = 1 - z ^ 2 / (α : ℂ) by
      dsimp [w]; rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt hα0.le],
    show ((α : ℂ) - 1) = ((α + (-1 : ℝ) : ℝ) : ℂ) by push_cast; ring,
    show (-(α : ℂ) + 1) = ((-α + 1 : ℝ) : ℂ) by push_cast; ring]
  have hp1 : (((2 * α + ((n : ℝ) - (m : ℝ) - 1)) /
          (2 * α + ((n : ℝ) - 2 * (m : ℝ) - 1)) : ℝ) : ℂ) *
        (((α ^ ((m : ℝ) / 2) : ℝ) : ℂ) * (monicJacobi ℂ (-(α : ℂ)) (-(α : ℂ)) m).eval (w α)) *
        (((α ^ (((n - m : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          (monicJacobi ℂ ((α + (-1 : ℝ) : ℝ) : ℂ) ((α + (-1 : ℝ) : ℝ) : ℂ) (n - m)).eval (w α)) =
      ((α ^ ((n : ℝ) / 2) : ℝ) : ℂ) * ((α : ℂ) + (α : ℂ) + (n : ℂ) - 2 * (m : ℂ) - 1)⁻¹ *
        (((α : ℂ) + (α : ℂ) + (n : ℂ) - (m : ℂ) - 1) *
          (monicJacobi ℂ (-(α : ℂ)) (-(α : ℂ)) m).eval (w α) *
          (monicJacobi ℂ ((α + (-1 : ℝ) : ℝ) : ℂ) ((α + (-1 : ℝ) : ℝ) : ℂ)
            (n - m)).eval (w α)) := by
    rw [rpow_nat_split hα0 (by omega : m ≤ n), Complex.ofReal_mul]; push_cast
    rw [show (α : ℂ) + (α : ℂ) + (n : ℂ) - 2 * (m : ℂ) - 1 =
        2 * (α : ℂ) + ((n : ℂ) - 2 * (m : ℂ) - 1) by ring,
      show (α : ℂ) + (α : ℂ) + (n : ℂ) - (m : ℂ) - 1 =
        2 * (α : ℂ) + ((n : ℂ) - (m : ℂ) - 1) by ring]
    field_simp [hden_c]
  have hp2 : (if m = 0 then (0 : ℂ)
      else (((α / (2 * α + ((n : ℝ) - 2 * (m : ℝ) - 1)) : ℝ) : ℂ) * (m : ℂ) *
        (1 - z ^ 2 / (α : ℂ))) * (((α ^ (((m - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          (monicJacobi ℂ ((-α + 1 : ℝ) : ℂ) ((-α + 1 : ℝ) : ℂ) (m - 1)).eval (w α)) *
        (((α ^ (((n - m - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          (monicJacobi ℂ (α : ℂ) (α : ℂ) (n - m - 1)).eval (w α))) =
      ((α ^ ((n : ℝ) / 2) : ℝ) : ℂ) * ((α : ℂ) + (α : ℂ) + (n : ℂ) - 2 * (m : ℂ) - 1)⁻¹ *
        ((m : ℂ) * (1 - z ^ 2 / (α : ℂ)) *
          (monicJacobi ℂ ((-α + 1 : ℝ) : ℂ) ((-α + 1 : ℝ) : ℂ) (m - 1)).eval (w α) *
          (monicJacobi ℂ (α : ℂ) (α : ℂ) (n - m - 1)).eval (w α)) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · simp only [hm.ne', ite_false]
      rw [rpow_nat_split_two hα0 hm hn, Complex.ofReal_mul, Complex.ofReal_mul]; push_cast
      rw [show (α : ℂ) + (α : ℂ) + (n : ℂ) - 2 * (m : ℂ) - 1 =
          2 * (α : ℂ) + ((n : ℂ) - 2 * (m : ℂ) - 1) by ring]
      field_simp [hden_c]
  rw [hp1, hp2]; ring

/-- Complex-argument symmetric type-III $X_m$-Jacobi to $X_m$-Hermite confluence limit for even
codimension `m` and `m + 1 ≤ n`: as `α → +∞`,
`α ^ (n / 2) * \widehat{P}_n^{(\mathrm{III}, m)}(z / \sqrt{α}; α, α)` converges to
`\widehat{H}_n^{(\mathrm{III}, m)}(z)`. -/
theorem tendsto_xJacobiIII_to_xHermiteIII_complex {m n : ℕ} (hm : Even m) (hn : m + 1 ≤ n)
    (z : ℂ) :
    Tendsto (fun α : ℝ ↦ ((α ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        (xJacobiIII ℂ (α : ℂ) (α : ℂ) m n).eval (z / (Real.sqrt α : ℂ)))
      atTop (𝓝 ((xHermiteIII m n).eval z)) := by
  simpa [hm.neg_one_pow] using tendsto_xJacobiIII_to_xHermiteIII_general hn z

/-- Symmetric type-III $X_m$-Jacobi to $X_m$-Hermite confluence limit for even codimension `m`
and `m + 1 ≤ n`: for every `x : ℝ`, as `α → +∞`,
`α ^ (n / 2) * \widehat{P}_n^{(\mathrm{III}, m)}(x / \sqrt{α}; α, α)` converges to
`\widehat{H}_n^{(\mathrm{III}, m)}(x)`. -/
theorem tendsto_xJacobiIII_to_xHermiteIII {m n : ℕ} (hm : Even m) (hn : m + 1 ≤ n) (x : ℝ) :
    Tendsto (fun α : ℝ ↦ ((α ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        (((xJacobiIII ℝ α α m n).eval (x / Real.sqrt α) : ℝ) : ℂ))
      atTop (𝓝 ((xHermiteIII m n).eval (x : ℂ))) := by
  refine (tendsto_xJacobiIII_to_xHermiteIII_complex hm hn (x : ℂ)).congr fun α ↦ ?_
  rw [ofReal_eval_xJacobiIII, Complex.ofReal_div]

/-- Real-polynomial symmetric type-III $X_{2k}$-Jacobi to `xHermiteIIIReal` confluence limit for
`2 * k + 1 ≤ n` and `x : ℝ`: as `α → +∞`,
`α ^ (n / 2) * \widehat{P}_n^{(\mathrm{III}, 2k)}(x / \sqrt{α}; α, α)` converges to
`(xHermiteIIIReal k n).eval x`. -/
theorem tendsto_xJacobiIII_to_xHermiteIIIReal {k n : ℕ} (hn : 2 * k + 1 ≤ n) (x : ℝ) :
    Tendsto (fun α : ℝ ↦
        α ^ ((n : ℝ) / 2) * (xJacobiIII ℝ α α (2 * k) n).eval (x / Real.sqrt α))
      atTop (𝓝 ((xHermiteIIIReal k n).eval x)) := by
  have hc := (Complex.continuous_re.tendsto _).comp
    (tendsto_xJacobiIII_to_xHermiteIII (even_two_mul k) hn x)
  rw [← ofReal_eval_xHermiteIIIReal, Complex.ofReal_re] at hc
  refine hc.congr fun α ↦ ?_
  change (((α ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
    (((xJacobiIII ℝ α α (2 * k) n).eval (x / Real.sqrt α) : ℝ) : ℂ)).re = _
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

/-- Sharpness of `Even m` in `tendsto_xJacobiIII_to_xHermiteIII`: at odd codimension `m = 1`,
degree `n = 2`, and `x = 1`, `α ^ (2 / 2) * \widehat{P}_2^{(\mathrm{III}, 1)}(1 / \sqrt{α}; α, α)`
converges to `-(xHermiteIII 1 2).eval 1 ≠ (xHermiteIII 1 2).eval 1`. -/
theorem tendsto_xJacobiIII_odd_codim_sharpness :
    Tendsto (fun α : ℝ ↦ ((α ^ (((2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        (((xJacobiIII ℝ α α 1 2).eval (1 / Real.sqrt α) : ℝ) : ℂ))
      atTop (𝓝 (-(xHermiteIII 1 2).eval 1)) ∧
    -(xHermiteIII 1 2).eval 1 ≠ (xHermiteIII 1 2).eval 1 := by
  refine ⟨?_, ?_⟩
  · have h := tendsto_xJacobiIII_to_xHermiteIII_general (m := 1) (n := 2) (by omega) 1
    rw [pow_one, neg_one_mul] at h
    refine h.congr fun α ↦ ?_
    rw [ofReal_eval_xJacobiIII, Complex.ofReal_div, Complex.ofReal_one]
  · have hev : (xHermiteIII 1 2).eval 1 = (-3 / 2 : ℂ) := by
      rw [xHermiteIII_of_ge (by omega)]
      simp only [Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl, Nat.cast_one, pow_one,
        monicHermite_one, monicHermite_zero, eval_mul, eval_add, eval_C, eval_comp, eval_X,
        eval_one]
      calc Complex.I * (Complex.I * 1 * 1 + Complex.I * (1 / 2 : ℂ) * 1 * 1)
          = (Complex.I * Complex.I) * (3 / 2 : ℂ) := by ring
        _ = (-3 / 2 : ℂ) := by rw [Complex.I_mul_I]; norm_num
    rw [hev]; norm_num

private lemma tendsto_xLaguerreIII_to_xHermiteIII_general {m n : ℕ} (hn : m + 1 ≤ n) (z : ℂ) :
    Tendsto (fun α : ℝ ↦ (((2 * α) ^ ((n : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
        (xLaguerreIII ℂ (α : ℂ) m n).eval ((Real.sqrt (2 * α) : ℂ) * z + (α : ℂ)))
      atTop (𝓝 ((-1 : ℂ) ^ m * (xHermiteIII m n).eval z)) := by
  let W : ℝ → ℂ := fun α ↦ (Real.sqrt (2 * α) : ℂ) * z + (α : ℂ)
  let Wn : ℝ → ℂ := fun α ↦ -(Real.sqrt (2 * α) : ℂ) * z - (α : ℂ)
  have hLm : Tendsto (fun α : ℝ ↦ (((2 * α) ^ ((m : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
      (monicLaguerre ℂ (-(α : ℂ)) m).eval (Wn α)) atTop
      (𝓝 (Complex.I ^ m * (monicHermite ℂ m).eval (Complex.I * z))) :=
    Polynomial.tendsto_monicLaguerre_neg_to_monicHermite_complex z m
  have hLnm : Tendsto (fun α : ℝ ↦ (((2 * α) ^ (((n - m : ℕ) : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
      (monicLaguerre ℂ ((α + (-1 : ℝ) : ℝ) : ℂ) (n - m)).eval (W α)) atTop
      (𝓝 ((monicHermite ℂ (n - m)).eval z)) :=
    Polynomial.tendsto_monicLaguerre_to_monicHermite_complex_shift (-1) z (n - m)
  have hT1 := hLm.mul hLnm
  have harg : Tendsto (fun α : ℝ ↦ z / (Real.sqrt (2 * α) : ℂ) + (1 / 2 : ℂ))
      atTop (𝓝 (1 / 2 : ℂ)) := by
    have hs_top : Tendsto (fun α : ℝ ↦ Real.sqrt (2 * α)) atTop atTop := by
      rw [tendsto_atTop_atTop]; intro b
      refine ⟨max 0 (b ^ 2 / 2), fun α hα ↦ ?_⟩
      rcases le_or_gt b 0 with hb | hb
      · exact hb.trans (Real.sqrt_nonneg _)
      · have h1 : b ^ 2 ≤ 2 * α := by have := le_trans (le_max_right _ _) hα; linarith
        simpa [Real.sqrt_sq hb.le] using Real.sqrt_le_sqrt h1
    have hz0 : Tendsto (fun α : ℝ ↦ z * (((Real.sqrt (2 * α))⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa using (tendsto_ofReal (tendsto_inv_atTop_zero.comp hs_top)).const_mul z
    have hsum := hz0.add (tendsto_const_nhds (x := (1 / 2 : ℂ)))
    rw [zero_add] at hsum
    exact hsum.congr fun α ↦ by rw [Complex.ofReal_inv, ← div_eq_mul_inv]
  have hT2 : Tendsto (fun α : ℝ ↦ if m = 0 then (0 : ℂ)
      else (m : ℂ) * (z / (Real.sqrt (2 * α) : ℂ) + (1 / 2 : ℂ)) *
        ((((2 * α) ^ (((m - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
          (monicLaguerre ℂ ((-α + 1 : ℝ) : ℂ) (m - 1)).eval (Wn α)) *
        ((((2 * α) ^ (((n - m - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
          (monicLaguerre ℂ (α : ℂ) (n - m - 1)).eval (W α)))
      atTop (𝓝 (-Complex.I ^ m * (Complex.I * ((m : ℂ) / 2)) *
        (monicHermite ℂ (m - 1)).eval (Complex.I * z) *
        (monicHermite ℂ (n - m - 1)).eval z)) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [ite_true, Nat.cast_zero, zero_div, mul_zero, zero_mul]; exact tendsto_const_nhds
    · simp only [hm.ne', ite_false]
      have hLm1 := Polynomial.tendsto_monicLaguerre_neg_to_monicHermite_complex_shift 1 z (m - 1)
      have hLnm1 := Polynomial.tendsto_monicLaguerre_to_monicHermite_complex z (n - m - 1)
      have hm' := ((harg.const_mul (m : ℂ)).mul hLm1).mul hLnm1
      have hpow : (m : ℂ) * (1 / 2 : ℂ) *
            (Complex.I ^ (m - 1) * (monicHermite ℂ (m - 1)).eval (Complex.I * z)) *
            (monicHermite ℂ (n - m - 1)).eval z =
          -Complex.I ^ m * (Complex.I * ((m : ℂ) / 2)) *
            (monicHermite ℂ (m - 1)).eval (Complex.I * z) *
            (monicHermite ℂ (n - m - 1)).eval z := by
        have hI_pow : Complex.I ^ m = Complex.I ^ (m - 1) * Complex.I := by
          nth_rw 1 [show m = (m - 1) + 1 by omega]; rw [pow_succ]
        have hI : -Complex.I ^ m * Complex.I = Complex.I ^ (m - 1) := by
          rw [hI_pow]
          calc -(Complex.I ^ (m - 1) * Complex.I) * Complex.I
              = Complex.I ^ (m - 1) * (-(Complex.I * Complex.I)) := by ring
            _ = Complex.I ^ (m - 1) := by rw [Complex.I_mul_I]; ring
        rw [show -Complex.I ^ m * (Complex.I * ((m : ℂ) / 2)) =
          (-Complex.I ^ m * Complex.I) * ((m : ℂ) / 2) by ring, hI]; ring
      rwa [hpow] at hm'
  have hcomb := (hT1.sub hT2).const_mul ((-1 : ℂ) ^ m)
  have htarget : (-1 : ℂ) ^ m *
        (Complex.I ^ m * (monicHermite ℂ m).eval (Complex.I * z) *
            (monicHermite ℂ (n - m)).eval z -
          -Complex.I ^ m * (Complex.I * ((m : ℂ) / 2)) *
            (monicHermite ℂ (m - 1)).eval (Complex.I * z) * (monicHermite ℂ (n - m - 1)).eval z) =
      (-1 : ℂ) ^ m * (xHermiteIII m n).eval z := by
    rw [xHermiteIII_of_ge hn]; simp only [eval_mul, eval_add, eval_C, eval_comp, eval_X]; ring
  rw [htarget] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  have h2α : 0 < 2 * α := by linarith
  have hs_ne : (Real.sqrt (2 * α) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h2α).ne'
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hW_div : W α * (2 * (α : ℂ))⁻¹ = z / (Real.sqrt (2 * α) : ℂ) + (1 / 2 : ℂ) := by
    have hsq : (Real.sqrt (2 * α) : ℂ) ^ 2 = 2 * (α : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt h2α.le, Complex.ofReal_mul, Complex.ofReal_ofNat]
    dsimp [W]; field_simp [hs_ne, hα_ne]; linear_combination z * hsq
  rw [xLaguerreIII_of_ge ℂ (α : ℂ) hn]
  simp only [eval_mul, eval_sub, eval_C, eval_X, eval_comp, eval_neg]
  change _ = (((2 * α) ^ ((n : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
    ((-1 : ℂ) ^ m * ((monicLaguerre ℂ (-(α : ℂ)) m).eval (-(W α)) *
        (monicLaguerre ℂ ((α : ℂ) - 1) (n - m)).eval (W α) -
      (m : ℂ) * W α * (monicLaguerre ℂ (-(α : ℂ) + 1) (m - 1)).eval (-(W α)) *
        (monicLaguerre ℂ (α : ℂ) (n - m - 1)).eval (W α)))
  rw [show -(W α) = Wn α by dsimp [W, Wn]; ring,
    show ((α : ℂ) - 1) = ((α + (-1 : ℝ) : ℝ) : ℂ) by push_cast; ring,
    show (-(α : ℂ) + 1) = ((-α + 1 : ℝ) : ℂ) by push_cast; ring]
  have hp1 : ((((2 * α) ^ ((m : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
          (monicLaguerre ℂ (-(α : ℂ)) m).eval (Wn α)) *
        ((((2 * α) ^ (((n - m : ℕ) : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
          (monicLaguerre ℂ ((α + (-1 : ℝ) : ℝ) : ℂ) (n - m)).eval (W α)) =
      (((2 * α) ^ ((n : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
        ((monicLaguerre ℂ (-(α : ℂ)) m).eval (Wn α) *
          (monicLaguerre ℂ ((α + (-1 : ℝ) : ℝ) : ℂ) (n - m)).eval (W α)) := by
    rw [rpow_nat_split h2α (by omega : m ≤ n), Complex.ofReal_mul, mul_inv]; ring
  have hp2 : (if m = 0 then (0 : ℂ)
      else (m : ℂ) * (z / (Real.sqrt (2 * α) : ℂ) + (1 / 2 : ℂ)) *
        ((((2 * α) ^ (((m - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
          (monicLaguerre ℂ ((-α + 1 : ℝ) : ℂ) (m - 1)).eval (Wn α)) *
        ((((2 * α) ^ (((n - m - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
          (monicLaguerre ℂ (α : ℂ) (n - m - 1)).eval (W α))) =
      (((2 * α) ^ ((n : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
        ((m : ℂ) * W α * (monicLaguerre ℂ ((-α + 1 : ℝ) : ℂ) (m - 1)).eval (Wn α) *
          (monicLaguerre ℂ (α : ℂ) (n - m - 1)).eval (W α)) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · simp only [hm.ne', ite_false, ← hW_div]
      rw [rpow_nat_split_two h2α hm hn, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_mul, Complex.ofReal_ofNat, mul_inv, mul_inv]; ring
  rw [hp1, hp2]; ring

/-- Complex-argument type-III $X_m$-Laguerre to $X_m$-Hermite confluence limit for even
codimension `m` and `m + 1 ≤ n`: as `α → +∞`,
`(1 / (2 * α) ^ (n / 2)) * \widehat{L}_n^{(\mathrm{III}, m)}(\sqrt{2α}\, z + α; α)` converges to
`\widehat{H}_n^{(\mathrm{III}, m)}(z)`. -/
theorem tendsto_xLaguerreIII_to_xHermiteIII_complex {m n : ℕ} (hm : Even m) (hn : m + 1 ≤ n)
    (z : ℂ) :
    Tendsto (fun α : ℝ ↦ ((1 / (2 * α) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        (xLaguerreIII ℂ (α : ℂ) m n).eval ((Real.sqrt (2 * α) : ℂ) * z + (α : ℂ)))
      atTop (𝓝 ((xHermiteIII m n).eval z)) := by
  simpa [one_div, Complex.ofReal_inv, hm.neg_one_pow] using
    tendsto_xLaguerreIII_to_xHermiteIII_general hn z

/-- Type-III $X_m$-Laguerre to $X_m$-Hermite confluence limit for even codimension `m` and
`m + 1 ≤ n`: for every `x : ℝ`, as `α → +∞`,
`(1 / (2 * α) ^ (n / 2)) * \widehat{L}_n^{(\mathrm{III}, m)}(\sqrt{2α}\, x + α; α)` converges to
`\widehat{H}_n^{(\mathrm{III}, m)}(x)`. -/
theorem tendsto_xLaguerreIII_to_xHermiteIII {m n : ℕ} (hm : Even m) (hn : m + 1 ≤ n) (x : ℝ) :
    Tendsto (fun α : ℝ ↦ ((1 / (2 * α) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        (((xLaguerreIII ℝ α m n).eval (Real.sqrt (2 * α) * x + α) : ℝ) : ℂ))
      atTop (𝓝 ((xHermiteIII m n).eval (x : ℂ))) := by
  refine (tendsto_xLaguerreIII_to_xHermiteIII_complex hm hn (x : ℂ)).congr fun α ↦ ?_
  rw [ofReal_eval_xLaguerreIII]; congr 2; push_cast; rfl

/-- Real-polynomial type-III $X_{2k}$-Laguerre to `xHermiteIIIReal` confluence limit for
`2 * k + 1 ≤ n` and `x : ℝ`: as `α → +∞`,
`(1 / (2 * α) ^ (n / 2)) * \widehat{L}_n^{(\mathrm{III}, 2k)}(\sqrt{2α}\, x + α; α)` converges to
`(xHermiteIIIReal k n).eval x`. -/
theorem tendsto_xLaguerreIII_to_xHermiteIIIReal {k n : ℕ} (hn : 2 * k + 1 ≤ n) (x : ℝ) :
    Tendsto (fun α : ℝ ↦ (1 / (2 * α) ^ ((n : ℝ) / 2)) *
        (xLaguerreIII ℝ α (2 * k) n).eval (Real.sqrt (2 * α) * x + α))
      atTop (𝓝 ((xHermiteIIIReal k n).eval x)) := by
  have hc := (Complex.continuous_re.tendsto _).comp
    (tendsto_xLaguerreIII_to_xHermiteIII (even_two_mul k) hn x)
  rw [← ofReal_eval_xHermiteIIIReal, Complex.ofReal_re] at hc
  refine hc.congr fun α ↦ ?_
  change (((1 / (2 * α) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
    (((xLaguerreIII ℝ α (2 * k) n).eval (Real.sqrt (2 * α) * x + α) : ℝ) : ℂ)).re = _
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

/-- Sharpness of `Even m` in `tendsto_xLaguerreIII_to_xHermiteIII`: at odd codimension `m = 1`,
degree `n = 2`, and `x = 1`,
`(1 / (2 * α) ^ (2 / 2)) * \widehat{L}_2^{(\mathrm{III}, 1)}(\sqrt{2α} * 1 + α; α)` converges to
`-(xHermiteIII 1 2).eval 1 ≠ (xHermiteIII 1 2).eval 1`. -/
theorem tendsto_xLaguerreIII_odd_codim_sharpness :
    Tendsto (fun α : ℝ ↦ ((1 / (2 * α) ^ (((2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        (((xLaguerreIII ℝ α 1 2).eval (Real.sqrt (2 * α) * 1 + α) : ℝ) : ℂ))
      atTop (𝓝 (-(xHermiteIII 1 2).eval 1)) ∧
    -(xHermiteIII 1 2).eval 1 ≠ (xHermiteIII 1 2).eval 1 := by
  refine ⟨?_, tendsto_xJacobiIII_odd_codim_sharpness.2⟩
  have h := tendsto_xLaguerreIII_to_xHermiteIII_general (m := 1) (n := 2) (by omega) 1
  rw [pow_one, neg_one_mul] at h
  refine h.congr fun α ↦ ?_
  rw [one_div, Complex.ofReal_inv, ofReal_eval_xLaguerreIII]; congr 2; push_cast; ring

end ToHermiteEOP

end Papers.arxiv_2310_16674
