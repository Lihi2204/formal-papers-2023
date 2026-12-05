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
public import Papers.arxiv_2310_16674.ExceptionalLaguerre
public import Papers.arxiv_2310_16674.ExceptionalJacobiDefs

/-!
# $X_m$-Jacobi to $X_m$-Laguerre Confluence Limits (`arxiv-2310.16674`)

Formalizes the classical monic confluence baselines and Section III.A confluence limits taking
type I, II,
and III $X_m$-Jacobi polynomials to their $X_m$-Laguerre counterparts
(`\label{eq:jl1}`--`\label{eq:jl3}`).

## Main declarations

* `Papers.arxiv_2310_16674.tendsto_laguerre_to_hermite_monic`,
  `tendsto_jacobi_neg_cpow_to_hermite_monic`, `tendsto_laguerre_neg_to_hermite_monic`
* `Papers.arxiv_2310_16674.tendsto_xJacobiI_to_xLaguerreI`,
  `tendsto_xJacobiII_to_xLaguerreII`, `tendsto_xJacobiIII_to_xLaguerreIII`

## Source correspondence

* `main.tex`, Section III.A (`\label{eq:jl}`,
  `\label{eq:jl1}`--`\label{eq:jl3}`, lines 362--524).

## Formalization Notes

None.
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

private lemma ringChoose_two_eq {K : Type*} [Field K] [CharZero K] (a : K) :
    Ring.choose a 2 = a * (a - 1) / 2 := by
  have h := Ring.choose_smul_choose a (show 1 ≤ 2 by omega)
  rw [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Ring.choose_one_right] at h
  field_simp [two_ne_zero]; push_cast at h; linear_combination h

private lemma monicJacobi_two {K : Type*} [Field K] [CharZero K] {α β : K}
    (h3 : α + β + 3 ≠ 0) (h4 : α + β + 4 ≠ 0) :
    monicJacobi K α β 2 =
      X ^ 2 + C (2 * (α - β) / (α + β + 4)) * X +
        C (((α - β) ^ 2 - (α + β + 4)) / ((α + β + 3) * (α + β + 4))) := by
  rw [monicJacobi_def, jacobiPoly_eq_sum_sub_one, sum_range_succ, sum_range_succ, range_one,
    sum_singleton]
  simp only [Nat.cast_ofNat, Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl,
    Nat.cast_zero, Nat.cast_one, pow_zero, pow_one, mul_one, Ring.choose_zero_right,
    Ring.choose_one_right, one_mul]
  rw [show α + β + 2 * (2 : K) = α + β + 4 by ring,
    show (2 : K) + α + β + 2 = α + β + 4 by ring, show (2 : K) + α + β + 1 = α + β + 3 by ring,
    ringChoose_two_eq (α + 2), ringChoose_two_eq (α + β + 4),
    show α + 2 - 1 = α + 1 by ring, show α + β + 4 - 1 = α + β + 3 by ring]
  have hquad (a b c d t : K) :
      C a * (C b + C c * (C t * (X - 1)) + C d * (C t * (X - 1)) ^ 2) =
        C (a * d * t ^ 2) * X ^ 2 + C (a * (c * t - 2 * d * t ^ 2)) * X +
          C (a * (b - c * t + d * t ^ 2)) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
  rw [hquad]
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hc2 : (2 : K) ^ 2 * ((α + β + 4) * (α + β + 3) / 2)⁻¹ *
      ((α + β + 4) * (α + β + 3) / 2) * (2 : K)⁻¹ ^ 2 = 1 := by field_simp [h3, h4, h2]
  have hc1 : (2 : K) ^ 2 * ((α + β + 4) * (α + β + 3) / 2)⁻¹ *
      ((α + 2) * (α + β + 3) * (2 : K)⁻¹ -
        2 * ((α + β + 4) * (α + β + 3) / 2) * (2 : K)⁻¹ ^ 2) =
      2 * (α - β) / (α + β + 4) := by field_simp [h3, h4, h2]; ring
  have hc0 : (2 : K) ^ 2 * ((α + β + 4) * (α + β + 3) / 2)⁻¹ *
      ((α + 2) * (α + 1) / 2 - (α + 2) * (α + β + 3) * (2 : K)⁻¹ +
        ((α + β + 4) * (α + β + 3) / 2) * (2 : K)⁻¹ ^ 2) =
      ((α - β) ^ 2 - (α + β + 4)) / ((α + β + 3) * (α + β + 4)) := by
    field_simp [h3, h4, h2]; ring
  rw [hc2, hc1, hc0, map_one, one_mul]

end Helpers

/-! ### Section 2: Classical Monic Confluence Baselines -/

section ClassicalBaselines

/-- Monic Laguerre-to-Hermite confluence limit: as `α → +∞`,
`(1 / (2 * α) ^ (n / 2)) * \widehat{L}_n^{(α)}(\sqrt{2α}\, x + α)` converges to `\widehat{H}_n(x)`.
-/
theorem tendsto_laguerre_to_hermite_monic (n : ℕ) (x : ℝ) :
    Tendsto (fun α : ℝ ↦ (1 / (2 * α) ^ ((n : ℝ) / 2)) *
        (monicLaguerre ℝ α n).eval (Real.sqrt (2 * α) * x + α))
      atTop (𝓝 ((monicHermite ℝ n).eval x)) := by
  simpa only [one_div] using Polynomial.tendsto_monicLaguerre_to_monicHermite x n

/-- Negative-parameter symmetric monic Jacobi-to-Hermite confluence limit in principal-branch
`(-α) ^ (n / 2)` form: as `α → +∞`,
`(-α) ^ (n / 2) * \widehat{P}_n^{(-α, -α)}(x / \sqrt{α})` converges to
`\widehat{H}_n(\mathrm{i} x)`. -/
theorem tendsto_jacobi_neg_cpow_to_hermite_monic (n : ℕ) (x : ℝ) :
    Tendsto (fun α : ℝ ↦ (-(α : ℂ)) ^ ((n : ℂ) / 2) *
        (((monicJacobi ℝ (-α) (-α) n).eval (x / Real.sqrt α) : ℝ) : ℂ))
      atTop (𝓝 ((monicHermite ℂ n).eval (Complex.I * (x : ℂ)))) := by
  have hbase := (Polynomial.tendsto_monicJacobi_symm_neg_to_monicHermite x n).const_mul
    (Complex.I ^ n)
  rw [← mul_assoc, ← mul_pow, show Complex.I * -Complex.I = 1 by simp, one_pow, one_mul] at hbase
  refine hbase.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  have hna : (-(α : ℂ)) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hα.ne')
  have hcpow : (-(α : ℂ)) ^ ((n : ℂ) / 2) = Complex.I ^ n * ((α ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero hna, show (-(α : ℂ)) = (α : ℂ) * (-1) by ring,
      Complex.log_ofReal_mul hα (by norm_num), Complex.log_neg_one,
      show ((Real.log α : ℂ) + ↑Real.pi * Complex.I) * ((n : ℂ) / 2) =
        ((Real.log α * ((n : ℝ) / 2) : ℝ) : ℂ) + (n : ℂ) * (↑(Real.pi / 2) * Complex.I) by
          push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hα,
      mul_comm]
    congr 1; rw [Complex.exp_mul_I]; simp
  rw [hcpow, mul_assoc]

/-- Negative-parameter monic Laguerre-to-Hermite confluence limit: as `α → +∞`,
`(1 / (2 * α) ^ (n / 2)) * \widehat{L}_n^{(-α)}(-\sqrt{2α}\, x - α)` converges to
`\mathrm{i} ^ n * \widehat{H}_n(\mathrm{i} x)`. -/
theorem tendsto_laguerre_neg_to_hermite_monic (n : ℕ) (x : ℝ) :
    Tendsto (fun α : ℝ ↦ ((1 / (2 * α) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        (((monicLaguerre ℝ (-α) n).eval (-Real.sqrt (2 * α) * x - α) : ℝ) : ℂ))
      atTop (𝓝 (Complex.I ^ n * (monicHermite ℂ n).eval (Complex.I * (x : ℂ)))) := by
  simpa only [one_div, Complex.ofReal_inv] using
    Polynomial.tendsto_monicLaguerre_neg_to_monicHermite x n

end ClassicalBaselines

/-! ### Section 3: Going from $X_m$-Jacobi to $X_m$-Laguerre EOPs -/

section JacobiToLaguerreEOP

/-- Type-I $X_m$-Jacobi to type-I $X_m$-Laguerre confluence limit: for all `m, n : ℕ` and
`α, x : ℝ`, `β ^ (n + m) * \widehat{P}_n^{(\mathrm{I}, m)}(1 - 2 x / β; α, β)` converges to
`(-2) ^ (n + m) * \widehat{L}_n^{(\mathrm{I}, m)}(x; α)` as `β → +∞`. -/
theorem tendsto_xJacobiI_to_xLaguerreI (m n : ℕ) (α x : ℝ) :
    Tendsto (fun β : ℝ ↦ β ^ (n + m) * (xJacobiI ℝ α β m n).eval (1 - 2 * x / β))
      atTop (𝓝 ((-2 : ℝ) ^ (n + m) * (xLaguerreI ℝ α m n).eval x)) := by
  let y : ℝ → ℝ := fun β ↦ 1 - 2 * x / β
  have hden := tendsto_inv_one_add_div ((n : ℝ) - (m : ℝ))
  have h1y : Tendsto (fun β : ℝ ↦ 2 - 2 * x / β) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub (tendsto_const_nhds.div_atTop tendsto_id)
  have hPm : Tendsto (fun β : ℝ ↦ β ^ m * (monicJacobi ℝ α (-β) m).eval (y β)) atTop
      (𝓝 ((2 : ℝ) ^ m * (monicLaguerre ℝ α m).eval (-x))) :=
    Polynomial.tendsto_monicJacobi_neg_to_monicLaguerre α x m
  have hPn : Tendsto (fun β : ℝ ↦ β ^ n * (monicJacobi ℝ α β n).eval (y β)) atTop
      (𝓝 ((-2 : ℝ) ^ n * (monicLaguerre ℝ α n).eval x)) :=
    Polynomial.tendsto_monicJacobi_to_monicLaguerre α x n
  have hT2 := (hden.mul hPm).mul hPn
  have hT1 : Tendsto (fun β : ℝ ↦ if n = 0 then (0 : ℝ)
      else (β / (β + ((n : ℝ) - (m : ℝ)))) * (β ^ m * (monicJacobi ℝ α (-β) m).eval (y β)) *
        ((n : ℝ) * (2 - 2 * x / β) *
          (β ^ (n - 1) * (monicJacobi ℝ (α + 1) (β + 1) (n - 1)).eval (y β))))
      atTop (𝓝 ((2 : ℝ) ^ m * (monicLaguerre ℝ α m).eval (-x) *
        (-((-2 : ℝ) ^ n * (n : ℝ) * (monicLaguerre ℝ (α + 1) (n - 1)).eval x)))) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [ite_true, Nat.cast_zero, mul_zero, zero_mul, neg_zero]; exact tendsto_const_nhds
    · simp only [hn.ne', ite_false]
      have hPn1 := Polynomial.tendsto_monicJacobi_to_monicLaguerre_shift (α + 1) 1 x (n - 1)
      have hm := (hden.mul hPm).mul ((h1y.const_mul (n : ℝ)).mul hPn1)
      have hpow : 1 * ((2 : ℝ) ^ m * (monicLaguerre ℝ α m).eval (-x)) *
          ((n : ℝ) * 2 * ((-2 : ℝ) ^ (n - 1) * (monicLaguerre ℝ (α + 1) (n - 1)).eval x)) =
          (2 : ℝ) ^ m * (monicLaguerre ℝ α m).eval (-x) *
            (-((-2 : ℝ) ^ n * (n : ℝ) * (monicLaguerre ℝ (α + 1) (n - 1)).eval x)) := by
        have hs : (-2 : ℝ) ^ n = (-2 : ℝ) ^ (n - 1) * (-2) := by
          nth_rw 1 [show n = (n - 1) + 1 by omega]; rw [pow_succ]
        rw [hs]; ring
      rwa [hpow] at hm
  have hT3 : Tendsto (fun β : ℝ ↦ if m = 0 then (0 : ℝ)
      else (β / (β + ((n : ℝ) - (m : ℝ)))) * (m : ℝ) * (2 - 2 * x / β) *
        (β ^ (m - 1) * (monicJacobi ℝ (α + 1) (-β + 1) (m - 1)).eval (y β)) *
        (β ^ n * (monicJacobi ℝ α β n).eval (y β)))
      atTop (𝓝 ((m : ℝ) * (2 : ℝ) ^ m * (monicLaguerre ℝ (α + 1) (m - 1)).eval (-x) *
        ((-2 : ℝ) ^ n * (monicLaguerre ℝ α n).eval x))) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [ite_true, Nat.cast_zero, zero_mul]; exact tendsto_const_nhds
    · simp only [hm.ne', ite_false]
      have hPm1 := Polynomial.tendsto_monicJacobi_neg_to_monicLaguerre_shift (α + 1) 1 x (m - 1)
      have hm' := (((hden.mul_const (m : ℝ)).mul h1y).mul hPm1).mul hPn
      have hpow : 1 * (m : ℝ) * 2 *
          ((2 : ℝ) ^ (m - 1) * (monicLaguerre ℝ (α + 1) (m - 1)).eval (-x)) =
          (m : ℝ) * (2 : ℝ) ^ m * (monicLaguerre ℝ (α + 1) (m - 1)).eval (-x) := by
        have hs : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
          nth_rw 1 [show m = (m - 1) + 1 by omega]; rw [pow_succ]
        rw [hs]; ring
      rwa [hpow] at hm'
  have hcomb := (hT1.add hT2).sub hT3
  have htarget : (2 : ℝ) ^ m * (monicLaguerre ℝ α m).eval (-x) *
          (-((-2 : ℝ) ^ n * (n : ℝ) * (monicLaguerre ℝ (α + 1) (n - 1)).eval x)) +
        1 * ((2 : ℝ) ^ m * (monicLaguerre ℝ α m).eval (-x)) *
          ((-2 : ℝ) ^ n * (monicLaguerre ℝ α n).eval x) -
        (m : ℝ) * (2 : ℝ) ^ m * (monicLaguerre ℝ (α + 1) (m - 1)).eval (-x) *
          ((-2 : ℝ) ^ n * (monicLaguerre ℝ α n).eval x) =
      (-2 : ℝ) ^ (n + m) * (xLaguerreI ℝ α m n).eval x := by
    have hA4 := congrArg (eval (-x)) (monicLaguerre_sub_one_eq_add ℝ (α + 1) m)
    rw [add_sub_cancel_right] at hA4
    simp only [eval_add, eval_mul, eval_C] at hA4
    rw [xLaguerreI_def]; simp only [eval_mul, eval_sub, eval_C, eval_comp, eval_neg, eval_X]
    have h2m : (-2 : ℝ) ^ (n + m) * (-1 : ℝ) ^ m = (-2 : ℝ) ^ n * (2 : ℝ) ^ m := by
      rw [pow_add, mul_assoc, ← mul_pow, show (-2 : ℝ) * (-1) = 2 by norm_num]
    linear_combination (-2 : ℝ) ^ n * (2 : ℝ) ^ m * (monicLaguerre ℝ α n).eval x * hA4 -
      (((monicLaguerre ℝ (α + 1) m).eval (-x) * (monicLaguerre ℝ α n).eval x -
        (n : ℝ) * (monicLaguerre ℝ α m).eval (-x) * (monicLaguerre ℝ (α + 1) (n - 1)).eval x)) *
        h2m
  rw [htarget] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (max (0 : ℝ) ((m : ℝ) - (n : ℝ)))] with β hβ
  have hβden : β + ((n : ℝ) - (m : ℝ)) ≠ 0 := by
    have := lt_of_le_of_lt (le_max_right _ _) hβ; linarith
  rw [xJacobiI_def]; simp only [eval_mul, eval_sub, eval_add, eval_C, eval_one, eval_X]
  change _ = β ^ (n + m) * ((β + (n : ℝ) - (m : ℝ))⁻¹ *
    ((monicJacobi ℝ α (-β) m).eval (y β) *
      ((n : ℝ) * (1 + y β) * (monicJacobi ℝ (α + 1) (β + 1) (n - 1)).eval (y β) +
        β * (monicJacobi ℝ α β n).eval (y β)) -
      (m : ℝ) * (1 + y β) * (monicJacobi ℝ (α + 1) (-β + 1) (m - 1)).eval (y β) *
        (monicJacobi ℝ α β n).eval (y β)))
  rw [show 1 + y β = 2 - 2 * x / β by dsimp [y]; ring,
    show β + (n : ℝ) - (m : ℝ) = β + ((n : ℝ) - (m : ℝ)) by ring]
  have hp1 : (if n = 0 then (0 : ℝ)
      else (β / (β + ((n : ℝ) - (m : ℝ)))) * (β ^ m * (monicJacobi ℝ α (-β) m).eval (y β)) *
        ((n : ℝ) * (2 - 2 * x / β) *
          (β ^ (n - 1) * (monicJacobi ℝ (α + 1) (β + 1) (n - 1)).eval (y β)))) =
      β ^ (n + m) * (β + ((n : ℝ) - (m : ℝ)))⁻¹ * ((monicJacobi ℝ α (-β) m).eval (y β) *
        ((n : ℝ) * (2 - 2 * x / β) * (monicJacobi ℝ (α + 1) (β + 1) (n - 1)).eval (y β))) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp only [hn.ne', ite_false, show n + m = (n - 1) + m + 1 by omega, pow_succ, pow_add]
      field_simp [hβden]
  have hp3 : (if m = 0 then (0 : ℝ)
      else (β / (β + ((n : ℝ) - (m : ℝ)))) * (m : ℝ) * (2 - 2 * x / β) *
        (β ^ (m - 1) * (monicJacobi ℝ (α + 1) (-β + 1) (m - 1)).eval (y β)) *
        (β ^ n * (monicJacobi ℝ α β n).eval (y β))) =
      β ^ (n + m) * (β + ((n : ℝ) - (m : ℝ)))⁻¹ *
        ((m : ℝ) * (2 - 2 * x / β) * (monicJacobi ℝ (α + 1) (-β + 1) (m - 1)).eval (y β) *
          (monicJacobi ℝ α β n).eval (y β)) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · simp only [hm.ne', ite_false, show n + m = n + (m - 1) + 1 by omega, pow_succ, pow_add]
      field_simp [hβden]
  have hp2 : (β / (β + ((n : ℝ) - (m : ℝ)))) * (β ^ m * (monicJacobi ℝ α (-β) m).eval (y β)) *
        (β ^ n * (monicJacobi ℝ α β n).eval (y β)) =
      β ^ (n + m) * (β + ((n : ℝ) - (m : ℝ)))⁻¹ *
        ((monicJacobi ℝ α (-β) m).eval (y β) * (β * (monicJacobi ℝ α β n).eval (y β))) := by
    rw [pow_add]; field_simp [hβden]
  rw [hp1, hp2, hp3]; ring

/-- Type-II $X_m$-Jacobi to type-II $X_m$-Laguerre confluence limit: for all `m, n : ℕ` and
`α, x : ℝ`, `β ^ (n + m) * \widehat{P}_n^{(\mathrm{II}, m)}(1 - 2 x / β; α, β)` converges to
`(-2) ^ (n + m) * \widehat{L}_n^{(\mathrm{II}, m)}(x; α)` as `β → +∞`. -/
theorem tendsto_xJacobiII_to_xLaguerreII (m n : ℕ) (α x : ℝ) :
    Tendsto (fun β : ℝ ↦ β ^ (n + m) * (xJacobiII ℝ α β m n).eval (1 - 2 * x / β))
      atTop (𝓝 ((-2 : ℝ) ^ (n + m) * (xLaguerreII ℝ α m n).eval x)) := by
  let y : ℝ → ℝ := fun β ↦ 1 - 2 * x / β
  have hPm : Tendsto (fun β : ℝ ↦ β ^ m * (monicJacobi ℝ (-α) β m).eval (y β)) atTop
      (𝓝 ((-2 : ℝ) ^ m * (monicLaguerre ℝ (-α) m).eval x)) :=
    Polynomial.tendsto_monicJacobi_to_monicLaguerre (-α) x m
  have hPn : Tendsto (fun β : ℝ ↦ β ^ n * (monicJacobi ℝ α β n).eval (y β)) atTop
      (𝓝 ((-2 : ℝ) ^ n * (monicLaguerre ℝ α n).eval x)) :=
    Polynomial.tendsto_monicJacobi_to_monicLaguerre α x n
  have hT2 := (hPm.mul hPn).const_mul α
  have hT1 : Tendsto (fun β : ℝ ↦ if n = 0 then (0 : ℝ)
      else (2 * (n : ℝ) * x) * (β ^ m * (monicJacobi ℝ (-α) β m).eval (y β)) *
        (β ^ (n - 1) * (monicJacobi ℝ (α + 1) (β + 1) (n - 1)).eval (y β)))
      atTop (𝓝 (-((-2 : ℝ) ^ (n + m) * (n : ℝ) * x * (monicLaguerre ℝ (-α) m).eval x *
        (monicLaguerre ℝ (α + 1) (n - 1)).eval x))) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [ite_true, Nat.cast_zero, mul_zero, zero_mul, neg_zero]; exact tendsto_const_nhds
    · simp only [hn.ne', ite_false]
      have hPn1 := Polynomial.tendsto_monicJacobi_to_monicLaguerre_shift (α + 1) 1 x (n - 1)
      have hm := (hPm.const_mul (2 * (n : ℝ) * x)).mul hPn1
      have hpow : 2 * (n : ℝ) * x * ((-2 : ℝ) ^ m * (monicLaguerre ℝ (-α) m).eval x) *
            ((-2 : ℝ) ^ (n - 1) * (monicLaguerre ℝ (α + 1) (n - 1)).eval x) =
          -((-2 : ℝ) ^ (n + m) * (n : ℝ) * x * (monicLaguerre ℝ (-α) m).eval x *
            (monicLaguerre ℝ (α + 1) (n - 1)).eval x) := by
        rw [show n + m = m + (n - 1) + 1 by omega, pow_succ, pow_add]; ring
      rwa [hpow] at hm
  have hT3 : Tendsto (fun β : ℝ ↦ if m = 0 then (0 : ℝ)
      else (2 * (m : ℝ) * x) * (β ^ (m - 1) * (monicJacobi ℝ (-α + 1) (β + 1) (m - 1)).eval (y β)) *
        (β ^ n * (monicJacobi ℝ α β n).eval (y β)))
      atTop (𝓝 (-((-2 : ℝ) ^ (n + m) * (m : ℝ) * x * (monicLaguerre ℝ (-α + 1) (m - 1)).eval x *
        (monicLaguerre ℝ α n).eval x))) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [ite_true, Nat.cast_zero, mul_zero, zero_mul, neg_zero]; exact tendsto_const_nhds
    · simp only [hm.ne', ite_false]
      have hPm1 := Polynomial.tendsto_monicJacobi_to_monicLaguerre_shift (-α + 1) 1 x (m - 1)
      have hm' := (hPm1.const_mul (2 * (m : ℝ) * x)).mul hPn
      have hpow : 2 * (m : ℝ) * x * ((-2 : ℝ) ^ (m - 1) *
            (monicLaguerre ℝ (-α + 1) (m - 1)).eval x) *
            ((-2 : ℝ) ^ n * (monicLaguerre ℝ α n).eval x) =
          -((-2 : ℝ) ^ (n + m) * (m : ℝ) * x * (monicLaguerre ℝ (-α + 1) (m - 1)).eval x *
            (monicLaguerre ℝ α n).eval x) := by
        rw [show n + m = n + (m - 1) + 1 by omega, pow_succ, pow_add]; ring
      rwa [hpow] at hm'
  have hcomb := ((hT1.sub hT2).sub hT3).const_mul (((m : ℝ) - (n : ℝ) - α)⁻¹)
  have htarget : ((m : ℝ) - (n : ℝ) - α)⁻¹ *
        (-((-2 : ℝ) ^ (n + m) * (n : ℝ) * x * (monicLaguerre ℝ (-α) m).eval x *
            (monicLaguerre ℝ (α + 1) (n - 1)).eval x) -
          α * ((-2 : ℝ) ^ m * (monicLaguerre ℝ (-α) m).eval x *
            ((-2 : ℝ) ^ n * (monicLaguerre ℝ α n).eval x)) -
          -((-2 : ℝ) ^ (n + m) * (m : ℝ) * x * (monicLaguerre ℝ (-α + 1) (m - 1)).eval x *
            (monicLaguerre ℝ α n).eval x)) =
      (-2 : ℝ) ^ (n + m) * (xLaguerreII ℝ α m n).eval x := by
    have hmix := congrArg (eval x) (mul_X_monicLaguerre_sub_mul_eq ℝ α m)
    simp only [eval_sub, eval_mul, eval_C, eval_X] at hmix
    rw [xLaguerreII_def]; simp only [eval_mul, eval_sub, eval_C, eval_X]
    rw [show (m : ℝ) - (n : ℝ) - α = -(α + (n : ℝ) - (m : ℝ)) by ring, inv_neg,
      pow_add (-2 : ℝ) n m]
    linear_combination -((-2 : ℝ) ^ n * (-2 : ℝ) ^ m * (α + (n : ℝ) - (m : ℝ))⁻¹ *
      (monicLaguerre ℝ α n).eval x) * hmix
  rw [htarget] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  rw [xJacobiII_def]; simp only [eval_mul, eval_sub, eval_C, eval_one, eval_X]
  change _ = β ^ (n + m) * (((m : ℝ) - (n : ℝ) - α)⁻¹ *
    ((monicJacobi ℝ (-α) β m).eval (y β) *
      ((n : ℝ) * (1 - y β) * (monicJacobi ℝ (α + 1) (β + 1) (n - 1)).eval (y β) -
        α * (monicJacobi ℝ α β n).eval (y β)) -
      (m : ℝ) * (1 - y β) * (monicJacobi ℝ (-α + 1) (β + 1) (m - 1)).eval (y β) *
        (monicJacobi ℝ α β n).eval (y β)))
  rw [show 1 - y β = 2 * x / β by dsimp [y]; ring]
  have hp1 : (if n = 0 then (0 : ℝ)
      else (2 * (n : ℝ) * x) * (β ^ m * (monicJacobi ℝ (-α) β m).eval (y β)) *
        (β ^ (n - 1) * (monicJacobi ℝ (α + 1) (β + 1) (n - 1)).eval (y β))) =
      β ^ (n + m) * ((monicJacobi ℝ (-α) β m).eval (y β) *
        ((n : ℝ) * (2 * x / β) * (monicJacobi ℝ (α + 1) (β + 1) (n - 1)).eval (y β))) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp only [hn.ne', ite_false, show n + m = (n - 1) + m + 1 by omega, pow_succ, pow_add]
      field_simp [hβ.ne']
  have hp3 : (if m = 0 then (0 : ℝ)
      else (2 * (m : ℝ) * x) * (β ^ (m - 1) * (monicJacobi ℝ (-α + 1) (β + 1) (m - 1)).eval (y β)) *
        (β ^ n * (monicJacobi ℝ α β n).eval (y β))) =
      β ^ (n + m) * ((m : ℝ) * (2 * x / β) *
        (monicJacobi ℝ (-α + 1) (β + 1) (m - 1)).eval (y β) *
          (monicJacobi ℝ α β n).eval (y β)) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · simp only [hm.ne', ite_false, show n + m = n + (m - 1) + 1 by omega, pow_succ, pow_add]
      field_simp [hβ.ne']
  have hp2 : α * ((β ^ m * (monicJacobi ℝ (-α) β m).eval (y β)) *
        (β ^ n * (monicJacobi ℝ α β n).eval (y β))) =
      β ^ (n + m) * ((monicJacobi ℝ (-α) β m).eval (y β) *
        (α * (monicJacobi ℝ α β n).eval (y β))) := by rw [pow_add]; ring
  rw [hp1, hp2, hp3]; ring

/-- Type-III $X_m$-Jacobi to type-III $X_m$-Laguerre confluence limit: for `m + 1 ≤ n` and all
`α, x : ℝ`, `β ^ n * \widehat{P}_n^{(\mathrm{III}, m)}(1 - 2 x / β; α, β)` converges to
`(-2) ^ n * \widehat{L}_n^{(\mathrm{III}, m)}(x; α)` as `β → +∞`. -/
theorem tendsto_xJacobiIII_to_xLaguerreIII {m n : ℕ} (hn : m + 1 ≤ n) (α x : ℝ) :
    Tendsto (fun β : ℝ ↦ β ^ n * (xJacobiIII ℝ α β m n).eval (1 - 2 * x / β))
      atTop (𝓝 ((-2 : ℝ) ^ n * (xLaguerreIII ℝ α m n).eval x)) := by
  let y : ℝ → ℝ := fun β ↦ 1 - 2 * x / β
  have hrat := tendsto_ratio_linear (α + (n : ℝ) - (m : ℝ) - 1) (α + (n : ℝ) - 2 * (m : ℝ) - 1)
  have hden := tendsto_inv_one_add_div (α + (n : ℝ) - 2 * (m : ℝ) - 1)
  have hPm : Tendsto (fun β : ℝ ↦ β ^ m * (monicJacobi ℝ (-α) (-β) m).eval (y β)) atTop
      (𝓝 ((2 : ℝ) ^ m * (monicLaguerre ℝ (-α) m).eval (-x))) :=
    Polynomial.tendsto_monicJacobi_neg_to_monicLaguerre (-α) x m
  have hPnm : Tendsto (fun β : ℝ ↦ β ^ (n - m) *
      (monicJacobi ℝ (α - 1) (β + (-1 : ℝ)) (n - m)).eval (y β)) atTop
      (𝓝 ((-2 : ℝ) ^ (n - m) * (monicLaguerre ℝ (α - 1) (n - m)).eval x)) :=
    Polynomial.tendsto_monicJacobi_to_monicLaguerre_shift (α - 1) (-1) x (n - m)
  have hT1 := (hrat.mul hPm).mul hPnm
  have h1y2 : Tendsto (fun β : ℝ ↦ 4 * x - 4 * x ^ 2 / β) atTop (𝓝 (4 * x)) := by
    simpa using (tendsto_const_nhds (x := 4 * x)).sub (tendsto_const_nhds.div_atTop tendsto_id)
  have hT2 : Tendsto (fun β : ℝ ↦ if m = 0 then (0 : ℝ)
      else (β / (β + (α + (n : ℝ) - 2 * (m : ℝ) - 1))) * (m : ℝ) * (4 * x - 4 * x ^ 2 / β) *
        (β ^ (m - 1) * (monicJacobi ℝ (-α + 1) (-β + 1) (m - 1)).eval (y β)) *
        (β ^ (n - m - 1) * (monicJacobi ℝ α β (n - m - 1)).eval (y β)))
      atTop (𝓝 (-((-2 : ℝ) ^ n * (-1 : ℝ) ^ m * (m : ℝ) * x *
        (monicLaguerre ℝ (-α + 1) (m - 1)).eval (-x) *
        (monicLaguerre ℝ α (n - m - 1)).eval x))) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [ite_true, Nat.cast_zero, mul_zero, zero_mul, neg_zero]; exact tendsto_const_nhds
    · simp only [hm.ne', ite_false]
      have hPm1 := Polynomial.tendsto_monicJacobi_neg_to_monicLaguerre_shift (-α + 1) 1 x (m - 1)
      have hPnm1 := Polynomial.tendsto_monicJacobi_to_monicLaguerre α x (n - m - 1)
      have hm' := (((hden.mul_const (m : ℝ)).mul h1y2).mul hPm1).mul hPnm1
      have hpow : 1 * (m : ℝ) * (4 * x) *
            ((2 : ℝ) ^ (m - 1) * (monicLaguerre ℝ (-α + 1) (m - 1)).eval (-x)) *
            ((-2 : ℝ) ^ (n - m - 1) * (monicLaguerre ℝ α (n - m - 1)).eval x) =
          -((-2 : ℝ) ^ n * (-1 : ℝ) ^ m * (m : ℝ) * x *
            (monicLaguerre ℝ (-α + 1) (m - 1)).eval (-x) *
            (monicLaguerre ℝ α (n - m - 1)).eval x) := by
        have hn_pow : (-2 : ℝ) ^ n = (-2 : ℝ) ^ (m - 1) * (-2 : ℝ) ^ (n - m - 1) * 4 := by
          nth_rw 1 [show n = (m - 1) + (n - m - 1) + 2 by omega]; rw [pow_add, pow_add]; norm_num
        have hm_pow : (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m - 1) * (-1) := by
          nth_rw 1 [show m = (m - 1) + 1 by omega]; rw [pow_succ]
        rw [hn_pow, hm_pow, show (2 : ℝ) ^ (m - 1) = (-1 : ℝ) ^ (m - 1) * (-2 : ℝ) ^ (m - 1) by
          rw [← mul_pow]; norm_num]; ring
      rwa [hpow] at hm'
  have hcomb := hT1.add hT2
  have htarget : 1 * ((2 : ℝ) ^ m * (monicLaguerre ℝ (-α) m).eval (-x)) *
          ((-2 : ℝ) ^ (n - m) * (monicLaguerre ℝ (α - 1) (n - m)).eval x) +
        -((-2 : ℝ) ^ n * (-1 : ℝ) ^ m * (m : ℝ) * x *
          (monicLaguerre ℝ (-α + 1) (m - 1)).eval (-x) * (monicLaguerre ℝ α (n - m - 1)).eval x) =
      (-2 : ℝ) ^ n * (xLaguerreIII ℝ α m n).eval x := by
    rw [xLaguerreIII_of_ge ℝ α hn]
    simp only [eval_mul, eval_sub, eval_C, eval_X, eval_comp, eval_neg]
    have h2m : (-2 : ℝ) ^ n * (-1 : ℝ) ^ m = (2 : ℝ) ^ m * (-2 : ℝ) ^ (n - m) := by
      nth_rw 1 [show n = m + (n - m) by omega]
      rw [pow_add, mul_right_comm, ← mul_pow, show (-2 : ℝ) * (-1) = 2 by norm_num]
    linear_combination -((monicLaguerre ℝ (-α) m).eval (-x) *
      (monicLaguerre ℝ (α - 1) (n - m)).eval x) * h2m
  rw [htarget] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (max (0 : ℝ) (2 * (m : ℝ) + 1 - α - (n : ℝ)))] with β hβ
  have hβ0 : 0 < β := lt_of_le_of_lt (le_max_left _ _) hβ
  have hden_ne : β + (α + (n : ℝ) - 2 * (m : ℝ) - 1) ≠ 0 := by
    have := lt_of_le_of_lt (le_max_right _ _) hβ; linarith
  rw [xJacobiIII_of_ge ℝ α β hn]
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_one, eval_X]
  change _ = β ^ n * ((α + β + (n : ℝ) - 2 * (m : ℝ) - 1)⁻¹ *
    ((α + β + (n : ℝ) - (m : ℝ) - 1) * (monicJacobi ℝ (-α) (-β) m).eval (y β) *
        (monicJacobi ℝ (α - 1) (β - 1) (n - m)).eval (y β) +
      (m : ℝ) * (1 - (y β) ^ 2) * (monicJacobi ℝ (-α + 1) (-β + 1) (m - 1)).eval (y β) *
        (monicJacobi ℝ α β (n - m - 1)).eval (y β)))
  rw [show α + β + (n : ℝ) - 2 * (m : ℝ) - 1 = β + (α + (n : ℝ) - 2 * (m : ℝ) - 1) by ring,
    show α + β + (n : ℝ) - (m : ℝ) - 1 = β + (α + (n : ℝ) - (m : ℝ) - 1) by ring,
    show β - 1 = β + (-1 : ℝ) by ring,
    show 1 - (y β) ^ 2 = (4 * x - 4 * x ^ 2 / β) / β by dsimp [y]; field_simp [hβ0.ne']; ring]
  have hp1 : ((β + (α + (n : ℝ) - (m : ℝ) - 1)) / (β + (α + (n : ℝ) - 2 * (m : ℝ) - 1))) *
        (β ^ m * (monicJacobi ℝ (-α) (-β) m).eval (y β)) *
        (β ^ (n - m) * (monicJacobi ℝ (α - 1) (β + (-1 : ℝ)) (n - m)).eval (y β)) =
      β ^ n * (β + (α + (n : ℝ) - 2 * (m : ℝ) - 1))⁻¹ *
        ((β + (α + (n : ℝ) - (m : ℝ) - 1)) * (monicJacobi ℝ (-α) (-β) m).eval (y β) *
          (monicJacobi ℝ (α - 1) (β + (-1 : ℝ)) (n - m)).eval (y β)) := by
    have hb : β ^ n = β ^ m * β ^ (n - m) := by rw [← pow_add, show m + (n - m) = n by omega]
    rw [hb]; field_simp [hden_ne]
  have hp2 : (if m = 0 then (0 : ℝ)
      else (β / (β + (α + (n : ℝ) - 2 * (m : ℝ) - 1))) * (m : ℝ) * (4 * x - 4 * x ^ 2 / β) *
        (β ^ (m - 1) * (monicJacobi ℝ (-α + 1) (-β + 1) (m - 1)).eval (y β)) *
        (β ^ (n - m - 1) * (monicJacobi ℝ α β (n - m - 1)).eval (y β))) =
      β ^ n * (β + (α + (n : ℝ) - 2 * (m : ℝ) - 1))⁻¹ *
        ((m : ℝ) * ((4 * x - 4 * x ^ 2 / β) / β) *
          (monicJacobi ℝ (-α + 1) (-β + 1) (m - 1)).eval (y β) *
          (monicJacobi ℝ α β (n - m - 1)).eval (y β)) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · simp only [hm.ne', ite_false]
      have hb : β ^ n = β * β * β ^ (m - 1) * β ^ (n - m - 1) := by
        nth_rw 1 [show n = (m - 1) + (n - m - 1) + 1 + 1 by omega]
        rw [pow_succ, pow_succ, pow_add]; ring
      rw [hb]; field_simp [hden_ne, hβ0.ne']
  rw [hp1, hp2]; ring

end JacobiToLaguerreEOP

end Papers.arxiv_2310_16674
