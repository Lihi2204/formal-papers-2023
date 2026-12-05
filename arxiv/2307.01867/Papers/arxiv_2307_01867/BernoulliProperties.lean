module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Rzadkowski, "Normalized Gompertz
   wavelets and their application", arXiv:2307.01867, https://arxiv.org/abs/2307.01867. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Basic Properties of Bernoulli Numbers

Formalization of Section 3.3 of Grzegorz Rządkowski, *"Normalized Gompertz wavelets and their
application"* (`arXiv:2307.01867`, `Gompertz_G_Rzadkowski.tex`, lines 273–293):

- The exponential generating function `hasSum_bernoulli_egf` and `hasSum_bernoulli_egf_of_ne_zero`
  for Bernoulli numbers on the open disk `‖z‖ < 2 * π`, together with the specialization at
  `z = 0` (`hasSum_bernoulli_egf_zero`).
- Vanishing of odd Bernoulli numbers for `n ≥ 3` (`bernoulli_eq_zero_of_odd_ge_three`).
- Faulhaber's power-sum formula `sum_Ico_pow_eq_bernoulli` expressing
  `∑ k ∈ Finset.Ico 1 m, k ^ n` in terms of Bernoulli numbers for `m, n ≥ 1`.
- Euler's formula `riemannZeta_two_mul_eq_bernoulli` and `hasSum_inv_pow_two_mul_eq_bernoulli`
  relating `ζ(2 * n) = ∑_{k=1}^∞ 1 / k^{2n}` to `B_{2n}` for `n ≥ 1`, together with strict
  positivity `abs_bernoulli_two_mul_pos` (`0 < |B_{2n}|`) needed to normalize the Gompertz mother
  wavelets.
- Exact rational values `bernoulli_table_values` for `B_0, B_1, B_2, B_4, B_6, B_8, B_{10}` and the
  `n = 2` normalization consistency check `bernoulli_four_norm_factor_eq_one_eighth`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2307_01867

/-! ### Exponential Generating Function of Bernoulli Numbers -/

private lemma aeval_zero_bernoulli (n : ℕ) :
    Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli n) = (bernoulli n : ℂ) := by
  simp [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.bernoulli_eval_zero]

/-- Exponential generating series of the Bernoulli numbers on the open disk `‖z‖ < 2 * π`,
converging to the removable-singularity generating kernel `Bernoulli.bernoulliGenKernel 0 z`
(Section 3.3, lines 275–279). -/
theorem hasSum_bernoulli_egf {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ (bernoulli n : ℂ) * z ^ n / (n.factorial : ℂ))
      (Bernoulli.bernoulliGenKernel 0 z) := by
  have h := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial 0 hz
  exact h.congr_fun fun n ↦ by rw [aeval_zero_bernoulli]

/-- At `z = 0`, the Bernoulli exponential generating series sums to `1` (Section 3.3,
lines 275–279). -/
theorem hasSum_bernoulli_egf_zero :
    HasSum (fun n : ℕ ↦ (bernoulli n : ℂ) * (0 : ℂ) ^ n / (n.factorial : ℂ)) 1 := by
  have h := hasSum_bernoulli_egf (z := 0) (by simp [Real.pi_pos])
  rwa [Bernoulli.bernoulliGenKernel_zero] at h

/-- Away from `z = 0` on the open disk `‖z‖ < 2 * π`, the exponential generating series of the
Bernoulli numbers converges to `z / (exp z - 1)` (Section 3.3, lines 275–279). -/
theorem hasSum_bernoulli_egf_of_ne_zero {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ (bernoulli n : ℂ) * z ^ n / (n.factorial : ℂ))
      (z / (Complex.exp z - 1)) := by
  have h := hasSum_bernoulli_egf hz
  rwa [Bernoulli.bernoulliGenKernel_of_ne_zero 0 hz0, zero_mul, Complex.exp_zero, mul_one] at h

/-! ### Odd Vanishing and Faulhaber's Power-Sum Formula -/

/-- Every odd Bernoulli number `B_n` with `n ≥ 3` vanishes (Section 3.3, line 280). -/
theorem bernoulli_eq_zero_of_odd_ge_three {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    bernoulli n = 0 :=
  bernoulli_eq_zero_of_odd hodd (by omega)

/-- Faulhaber's formula for sums of powers `∑_{k=1}^{m-1} k^n` in terms of Bernoulli numbers for
`m, n ≥ 1` (Section 3.3, line 281). -/
theorem sum_Ico_pow_eq_bernoulli (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Ico 1 m, (k : ℚ) ^ n) =
      (1 / (n + 1 : ℚ)) * ∑ j ∈ Finset.range (n + 1),
        ((n + 1).choose j : ℚ) * bernoulli j * (m : ℚ) ^ (n + 1 - j) := by
  rw [Finset.sum_Ico_eq_sub _ hm, Finset.sum_range_one, Nat.cast_zero, zero_pow (by omega),
    sub_zero, sum_range_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### Euler's Formula for `ζ(2n)` and Nonvanishing of `B_{2n}` -/

/-- Euler's formula evaluating the Riemann zeta function at positive even integers `2 * n` in
terms of `B_{2n}` (Section 3.3, lines 284–285). -/
theorem riemannZeta_two_mul_eq_bernoulli {n : ℕ} (hn : 1 ≤ n) :
    riemannZeta (2 * (n : ℂ)) =
      (-1 : ℂ) ^ (n + 1) * (2 : ℂ) ^ (2 * n - 1) * (Real.pi : ℂ) ^ (2 * n) *
        (bernoulli (2 * n) : ℂ) / ((2 * n).factorial : ℂ) := by
  simpa using riemannZeta_two_mul_nat (by omega : n ≠ 0)

/-- Series form of Euler's formula
`∑_{k=1}^∞ 1 / k^{2n} = (-1)^{n+1} 2^{2n-1} π^{2n} B_{2n} / (2n)!` for `n ≥ 1`
(Section 3.3, lines 284–285). -/
theorem hasSum_inv_pow_two_mul_eq_bernoulli {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (2 * n))⁻¹)
      ((-1 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (2 * n - 1) * Real.pi ^ (2 * n) *
        (bernoulli (2 * n) : ℝ) / ((2 * n).factorial : ℝ)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_zeta_nat (by omega : n ≠ 0))
  rw [Finset.sum_range_one, Nat.cast_zero, zero_pow (by omega), div_zero, sub_zero] at h
  refine h.congr_fun fun k ↦ ?_
  push_cast
  rw [one_div]

/-- For every `n ≥ 1`, the even-index Bernoulli number `B_{2n}` is nonzero, so `|B_{2n}| > 0`
(Section 3.3, line 271 & lines 284–285). -/
theorem abs_bernoulli_two_mul_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < |(bernoulli (2 * n) : ℝ)| := by
  rw [abs_pos, Rat.cast_ne_zero]
  intro hzero
  have hzeta_zero : riemannZeta (2 * (n : ℂ)) = 0 := by
    rw [riemannZeta_two_mul_eq_bernoulli hn, hzero]
    simp
  have hre : 1 ≤ (2 * (n : ℂ)).re := by
    have hn_cast : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hre_eq : (2 * (n : ℂ)).re = 2 * (n : ℝ) := by norm_num
    linarith
  exact riemannZeta_ne_zero_of_one_le_re hre hzeta_zero

/-! ### Explicit Values of the First Few Nonzero Bernoulli Numbers -/

private lemma bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four]

private lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero, bernoulli_one,
    bernoulli_two, bernoulli_four_eq] at h
  rw [bernoulli_eq_zero_of_odd_ge_three (by decide) (by decide : 3 ≤ 3),
    bernoulli_eq_zero_of_odd_ge_three (by decide) (by decide : 3 ≤ 5)] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_eight_eq : bernoulli 8 = -1 / 30 := by
  have h := sum_bernoulli 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero, bernoulli_one,
    bernoulli_two, bernoulli_four_eq, bernoulli_six_eq] at h
  rw [bernoulli_eq_zero_of_odd_ge_three (by decide) (by decide : 3 ≤ 3),
    bernoulli_eq_zero_of_odd_ge_three (by decide) (by decide : 3 ≤ 5),
    bernoulli_eq_zero_of_odd_ge_three (by decide) (by decide : 3 ≤ 7)] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_ten_eq : bernoulli 10 = 5 / 66 := by
  have h := sum_bernoulli 11
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero, bernoulli_one,
    bernoulli_two, bernoulli_four_eq, bernoulli_six_eq, bernoulli_eight_eq] at h
  rw [bernoulli_eq_zero_of_odd_ge_three (by decide) (by decide : 3 ≤ 3),
    bernoulli_eq_zero_of_odd_ge_three (by decide) (by decide : 3 ≤ 5),
    bernoulli_eq_zero_of_odd_ge_three (by decide) (by decide : 3 ≤ 7),
    bernoulli_eq_zero_of_odd_ge_three (by decide) (by decide : 3 ≤ 9)] at h
  norm_num [Nat.choose] at h
  linarith

/-- Table of the first few nonzero Bernoulli numbers `B_0, B_1, B_2, B_4, B_6, B_8, B_{10}`
(Section 3.3, lines 288–290). -/
theorem bernoulli_table_values :
    bernoulli 0 = 1 ∧ bernoulli 1 = -1 / 2 ∧ bernoulli 2 = 1 / 6 ∧
      bernoulli 4 = -1 / 30 ∧ bernoulli 6 = 1 / 42 ∧ bernoulli 8 = -1 / 30 ∧
      bernoulli 10 = 5 / 66 :=
  ⟨bernoulli_zero, bernoulli_one, by norm_num [bernoulli_two], bernoulli_four_eq, bernoulli_six_eq,
    bernoulli_eight_eq, bernoulli_ten_eq⟩

/-- Consistency check for `n = 2` in the Gompertz wavelet normalization factor:
`(-1)^2 * B_4 * (1 - 2^4) / 4 = 1 / 8` (Section 3.3, lines 291–292). -/
theorem bernoulli_four_norm_factor_eq_one_eighth :
    (-1 : ℝ) ^ 2 * ((bernoulli 4 : ℝ) * (1 - (2 : ℝ) ^ 4)) / 4 = 1 / 8 := by
  norm_num [bernoulli_four_eq]

end Papers.arxiv_2307_01867
