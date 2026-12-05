module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "Binomial Fibonacci sums from Chebyshev polynomials", arXiv:2308.04567,
   https://arxiv.org/abs/2308.04567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04567.Prelims
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Combinatorial Sums and Beta-Integral Connections (Section 5)

Formalization of Section 5 (*Related combinatorial sums*) of Adegoke, Frontczak, and Goy
(`arXiv:2308.04567`), placed inside `namespace Papers.arxiv_2308_04567`.

All proofs run unconditionally in Lean with standard axioms (`propext`, `Classical.choice`,
`Quot.sound`):
* Euler's beta integral (`TauCeti.integral_rpow_mul_one_sub_rpow`) evaluates both the binomial
  weights in `thm26_combinatorial_sum` and the quadratic substitution `z = x ^ 2` transforming
  `∫ x in 0..1, x ^ (n + 1 - m) * (T ℝ (n + m)).eval x` into the alternating Chu--Guo sum.
* A polynomial derivative / Fundamental Theorem of Calculus recurrence for
  `chebMoment r d = ∫ x in 0..1, x ^ r * (T ℝ d).eval x` proves Chu--Guo Proposition 5 and
  the `m = 1, 2, 3, 4` Chu--Guo evaluations directly in Lean without unproved external results.
* Binomial expansion of `∫ x in 0..1, x ^ (n + 1 - m) * (1 + x) ^ k` paired with the lower-sign
  master identity (`main_id1`) yields the double-sum relation `thm27_double_sum`.

## Main declarations

* `Papers.arxiv_2308_04567.thm26_combinatorial_sum`, `thm26_four_binom_form`, `thm26_spec_zero`,
  `thm26_spec_n`, `thm26_comb_m0_chu_guo`: single-sum combinatorial identities relating shifted
  Girard--Waring coefficients to alternating Chu--Guo binomial-quotient sums.
* `Papers.arxiv_2308_04567.chu_guo_prop5`, `Papers.arxiv_2308_04567.chu_guo_eval_one`,
  `Papers.arxiv_2308_04567.chu_guo_eval_two`, `Papers.arxiv_2308_04567.chu_guo_eval_three`,
  `Papers.arxiv_2308_04567.chu_guo_eval_four`: Chu--Guo evaluations (`m = 0, 1, 2, 3, 4`).
* `Papers.arxiv_2308_04567.ex11_m1`, `Papers.arxiv_2308_04567.ex11_m2`,
  `Papers.arxiv_2308_04567.ex11_m3`, `Papers.arxiv_2308_04567.ex11_m4`: closed-form
  specializations for `m = 1, 2, 3, 4`.
* `Papers.arxiv_2308_04567.thm27_double_sum`, `thm27_spec_zero`, `thm27_spec_n`: double-sum
  combinatorial identities and their `m = 0`, `m = n` specializations.

## Source correspondence

* Section 5 (*Related combinatorial sums*) of `main.tex`
  (`arXiv:2308.04567`, lines 1071--1195): Theorem 26, four-binomial and
  `m = 0` relations (lines 1133, 1139), Chu--Guo Proposition 5 (line 1144), Example 11
  (lines 1148--1167), and Theorem 27.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_04567

open MeasureTheory ProbabilityTheory Polynomial Polynomial.Chebyshev

/-! ### Beta integrals for integer parameters and binomial inverses -/

private lemma beta_nat_add_one (a b : ℕ) :
    ProbabilityTheory.beta ((a : ℝ) + 1) ((b : ℝ) + 1) =
      1 / (((a + b + 1 : ℕ) : ℝ) * ((a + b).choose b : ℝ)) := by
  induction b generalizing a with
  | zero =>
    rw [Nat.cast_zero, zero_add, ProbabilityTheory.beta_one_right (by positivity)]
    simp
  | succ b ih =>
    have hb_sym : ProbabilityTheory.beta ((a : ℝ) + 1) (((b + 1 : ℕ) : ℝ) + 1) =
        (((b : ℝ) + 1) / ((a : ℝ) + (b : ℝ) + 2)) *
          ProbabilityTheory.beta ((a : ℝ) + 1) ((b : ℝ) + 1) := by
      rw [ProbabilityTheory.beta_comm, show (((b + 1 : ℕ) : ℝ) + 1) = ((b : ℝ) + 1) + 1 by
          push_cast; ring,
        ProbabilityTheory.beta_add_one_left (by positivity) (by positivity),
        ProbabilityTheory.beta_comm ((b : ℝ) + 1)]
      ring_nf
    rw [hb_sym, ih a]
    have hpas := Nat.add_one_mul_choose_eq (a + b) b
    have hpas_r : (((a + b + 1 : ℕ) : ℝ) * ((a + b).choose b : ℝ)) =
        (((a + (b + 1)).choose (b + 1) : ℕ) : ℝ) * ((b : ℝ) + 1) := by
      have hpas' : (a + b + 1) * (a + b).choose b =
          (a + (b + 1)).choose (b + 1) * (b + 1) := by
        rw [show a + (b + 1) = a + b + 1 by omega]
        exact hpas
      have := congrArg (Nat.cast (R := ℝ)) hpas'
      push_cast at this ⊢
      exact this
    have h1 : ((a : ℝ) + (b : ℝ) + 2) ≠ 0 := by positivity
    have h2 : ((b : ℝ) + 1) ≠ 0 := by positivity
    have h3 : ((a + b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h4 : ((a + b).choose b : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : b ≤ a + b)).ne'
    have h5 : ((a + (b + 1)).choose (b + 1) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : b + 1 ≤ a + (b + 1))).ne'
    have h6 : (((a + (b + 1) + 1 : ℕ) : ℝ)) = (a : ℝ) + (b : ℝ) + 2 := by
      push_cast; ring
    rw [h6]
    field_simp [h1, h2, h3, h4, h5]
    rw [mul_comm ((b : ℝ) + 1), ← hpas_r]

private lemma integral_pow_mul_one_sub_pow (a b : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b) =
      1 / (((a + b + 1 : ℕ) : ℝ) * ((a + b).choose b : ℝ)) := by
  have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow ha hb
  rw [beta_nat_add_one a b] at hbeta
  rw [← hbeta]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
  rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx
  have hx0 : 0 ≤ x := hx.1.le
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  simp [Real.rpow_natCast]

private lemma integral_pow_mul_one_sub_sq_pow (a b : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ (2 * a + 1) * (1 - x ^ 2) ^ b) =
      1 / (2 * (((a + b + 1 : ℕ) : ℝ) * ((a + b).choose b : ℝ))) := by
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := 1)
    (f := fun x : ℝ ↦ x ^ 2) (f' := fun x : ℝ ↦ 2 * x)
    (g := fun z : ℝ ↦ z ^ a * (1 - z) ^ b)
    (fun x _ ↦ by
      have h := hasDerivAt_pow 2 x
      simpa using h.congr_deriv (by ring : ((2 : ℕ) : ℝ) * x ^ (2 - 1) = 2 * x))
    (by fun_prop)
    (by fun_prop)
  have hlhs : (∫ x in (0 : ℝ)..1, ((fun z : ℝ ↦ z ^ a * (1 - z) ^ b) ∘ fun x ↦ x ^ 2) x * (2 * x)) =
      2 * ∫ x in (0 : ℝ)..1, x ^ (2 * a + 1) * (1 - x ^ 2) ^ b := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [Function.comp_apply]
    rw [← pow_mul, mul_comm 2 a, pow_succ]
    ring
  simp only [zero_pow (by norm_num : 2 ≠ 0), one_pow] at hsub
  rw [hlhs, integral_pow_mul_one_sub_pow] at hsub
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [hsub]
  ring

/-! ### Chebyshev moments `J(r, d) = ∫ x in 0..1, x ^ r * T_d(x)` and Chu--Guo evaluations -/

private noncomputable def chebMoment (r d : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ r * (T ℝ d).eval x

private lemma chebMoment_eq_choose_sum {n m : ℕ} (hm : m ≤ n + 1) :
    2 * ((n : ℝ) + 1) * chebMoment (n + 1 - m) (n + m) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (((n + m).choose (2 * k) : ℝ) / ((n.choose k : ℕ) : ℝ)) := by
  have hev : ∀ x : ℝ, x ^ (n + 1 - m) * (T ℝ ((n + m : ℕ) : ℤ)).eval x =
      ∑ k ∈ Finset.range ((n + m) / 2 + 1),
        (-1 : ℝ) ^ k * ((n + m).choose (2 * k) : ℝ) *
          (x ^ (2 * (n - k) + 1) * (1 - x ^ 2) ^ k) := by
    intro x
    rw [chebT_eq_sum_choose, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 * k ≤ n + m := by
      have := Finset.mem_range.mp hk
      omega
    have hneg : (x ^ 2 - 1) ^ k = (-1 : ℝ) ^ k * (1 - x ^ 2) ^ k := by
      rw [show x ^ 2 - 1 = (-1 : ℝ) * (1 - x ^ 2) by ring, mul_pow]
    rw [hneg]
    have hexp : (n + 1 - m) + (n + m - 2 * k) = 2 * (n - k) + 1 := by omega
    calc
      x ^ (n + 1 - m) * (((n + m).choose (2 * k) : ℝ) * ((-1 : ℝ) ^ k * (1 - x ^ 2) ^ k) *
          x ^ (n + m - 2 * k))
        = (-1 : ℝ) ^ k * ((n + m).choose (2 * k) : ℝ) *
            ((x ^ (n + 1 - m) * x ^ (n + m - 2 * k)) * (1 - x ^ 2) ^ k) := by ring
      _ = (-1 : ℝ) ^ k * ((n + m).choose (2 * k) : ℝ) *
            (x ^ (2 * (n - k) + 1) * (1 - x ^ 2) ^ k) := by rw [← pow_add, hexp]
  have hint : ∀ k ∈ Finset.range ((n + m) / 2 + 1), IntervalIntegrable
      (fun x : ℝ ↦ (-1 : ℝ) ^ k * ((n + m).choose (2 * k) : ℝ) *
        (x ^ (2 * (n - k) + 1) * (1 - x ^ 2) ^ k)) volume 0 1 := by
    intro k _
    exact Continuous.intervalIntegrable (by fun_prop) 0 1
  simp only [chebMoment]
  rw [show (fun x : ℝ ↦ x ^ (n + 1 - m) * (T ℝ ((n + m : ℕ) : ℤ)).eval x) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range ((n + m) / 2 + 1),
        (-1 : ℝ) ^ k * ((n + m).choose (2 * k) : ℝ) *
          (x ^ (2 * (n - k) + 1) * (1 - x ^ 2) ^ k) from funext hev,
    intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  have hterm : ∑ k ∈ Finset.range ((n + m) / 2 + 1),
      2 * ((n : ℝ) + 1) * ∫ x in (0 : ℝ)..1,
        (-1 : ℝ) ^ k * ((n + m).choose (2 * k) : ℝ) *
          (x ^ (2 * (n - k) + 1) * (1 - x ^ 2) ^ k) =
      ∑ k ∈ Finset.range ((n + m) / 2 + 1),
        (-1 : ℝ) ^ k * (((n + m).choose (2 * k) : ℝ) / ((n.choose k : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 * k ≤ n + m := by
      have := Finset.mem_range.mp hk
      omega
    have hkn : k ≤ n := by omega
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_sq_pow (n - k) k]
    have hnk : n - k + k = n := Nat.sub_add_cancel hkn
    rw [hnk]
    have hc : (n.choose k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hkn).ne'
    have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hc, hn_ne]
    push_cast
    ring
  rw [hterm]
  by_cases hle : (n + m) / 2 + 1 ≤ n + 1
  · refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono hle) ?_ (fun _ _ ↦ rfl)
    intro k hk
    simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega : n + m < 2 * k)]
    simp
  · refine (Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega : n + 1 ≤ (n + m) / 2 + 1))
        ?_ (fun _ _ ↦ rfl)).symm
    intro k hk
    simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega : n < k)]
    simp

private lemma chebT_deriv_antideriv_id (d : ℕ) (hd : 2 ≤ d) :
    Polynomial.derivative
        (Polynomial.C ((d : ℝ) - 1) * T ℝ ((d : ℤ) + 1) -
          Polynomial.C ((d : ℝ) + 1) * T ℝ ((d : ℤ) - 1)) =
      Polynomial.C (2 * ((d : ℝ) ^ 2 - 1)) * T ℝ d := by
  have hd1 : ((d + 1 : ℕ) : ℤ) = (d : ℤ) + 1 := by push_cast; ring
  have hdm1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
  have hU_rel : U ℝ (d : ℤ) - U ℝ ((d : ℤ) - 2) = 2 * T ℝ d := by
    have h1 := U_add_two ℝ ((d : ℤ) - 2)
    have h2 := U_eq_X_mul_U_add_T ℝ ((d : ℤ) - 1)
    have he1 : (d : ℤ) - 2 + 2 = (d : ℤ) := by omega
    have he2 : (d : ℤ) - 2 + 1 = (d : ℤ) - 1 := by omega
    have he3 : (d : ℤ) - 1 + 1 = (d : ℤ) := by omega
    rw [he1, he2] at h1
    rw [he3] at h2
    linear_combination 2 * h2 - h1
  have hdT1 : Polynomial.derivative (T ℝ ((d : ℤ) + 1)) =
      Polynomial.C ((d : ℝ) + 1) * U ℝ (d : ℤ) := by
    rw [← hd1, T_derivative_eq_U]
    simp only [hd1, add_sub_cancel_right]
    simp [Polynomial.C_add]
  have hdTm1 : Polynomial.derivative (T ℝ ((d : ℤ) - 1)) =
      Polynomial.C ((d : ℝ) - 1) * U ℝ ((d : ℤ) - 2) := by
    rw [← hdm1, T_derivative_eq_U]
    simp only [hdm1, show (d : ℤ) - 1 - 1 = (d : ℤ) - 2 by omega]
    simp [Polynomial.C_sub]
  rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.derivative_C_mul,
    hdT1, hdTm1]
  have hfac : Polynomial.C ((d : ℝ) - 1) * (Polynomial.C ((d : ℝ) + 1) * U ℝ (d : ℤ)) -
      Polynomial.C ((d : ℝ) + 1) * (Polynomial.C ((d : ℝ) - 1) * U ℝ ((d : ℤ) - 2)) =
      Polynomial.C (((d : ℝ) ^ 2 - 1)) * (U ℝ (d : ℤ) - U ℝ ((d : ℤ) - 2)) := by
    rw [show (d : ℝ) ^ 2 - 1 = ((d : ℝ) - 1) * ((d : ℝ) + 1) by ring, Polynomial.C_mul]
    ring
  rw [hfac, hU_rel, ← mul_assoc, ← Polynomial.C_ofNat, ← Polynomial.C_mul]
  congr 2
  ring

private lemma chebMoment_deriv_eval_eq (r d : ℕ) (hr : 1 ≤ r) (hd : 2 ≤ d) :
    2 * ((d : ℝ) ^ 2 - 1) * chebMoment r d +
        (r : ℝ) * (((d : ℝ) - 1) * chebMoment (r - 1) (d + 1) -
          ((d : ℝ) + 1) * chebMoment (r - 1) (d - 1)) = -2 := by
  let P : ℝ[X] :=
    Polynomial.C ((d : ℝ) - 1) * T ℝ ((d : ℤ) + 1) -
      Polynomial.C ((d : ℝ) + 1) * T ℝ ((d : ℤ) - 1)
  let g : ℝ → ℝ := fun x ↦ x ^ r * P.eval x
  let g' : ℝ → ℝ := fun x ↦
    (r : ℝ) * x ^ (r - 1) * P.eval x + x ^ r * (2 * ((d : ℝ) ^ 2 - 1) * (T ℝ d).eval x)
  have hg_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' x) x := by
    intro x _
    have hpoly : HasDerivAt (fun y : ℝ ↦ P.eval y) (2 * ((d : ℝ) ^ 2 - 1) * (T ℝ d).eval x) x := by
      have hp := P.hasDerivAt x
      have hpd : P.derivative = Polynomial.C (2 * ((d : ℝ) ^ 2 - 1)) * T ℝ d :=
        chebT_deriv_antideriv_id d hd
      rw [hpd, Polynomial.eval_mul, Polynomial.eval_C] at hp
      exact hp
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ r) ((r : ℝ) * x ^ (r - 1)) x :=
      hasDerivAt_pow r x
    exact hpow.mul hpoly
  have hcP : Continuous (fun x : ℝ ↦ P.eval x) := P.continuous
  have hcg : Continuous g' := by
    dsimp [g']
    exact (((continuous_const.mul (continuous_pow (r - 1))).mul hcP).add
      ((continuous_pow r).mul (continuous_const.mul (T ℝ d).continuous)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv (hcg.intervalIntegrable 0 1)
  have hdm1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
  have hd1 : ((d + 1 : ℕ) : ℤ) = (d : ℤ) + 1 := by push_cast; ring
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [zero_pow (by omega : r ≠ 0), zero_mul]
  have hg1 : g 1 = -2 := by
    dsimp [g, P]
    simp only [one_pow, one_mul, eval_sub, eval_mul, eval_C]
    rw [← hdm1, ← hd1, T_eval_one, T_eval_one]
    ring
  have hsplit : ∫ x in (0 : ℝ)..1, g' x =
      (r : ℝ) * (((d : ℝ) - 1) * chebMoment (r - 1) (d + 1) -
          ((d : ℝ) + 1) * chebMoment (r - 1) (d - 1)) +
        2 * ((d : ℝ) ^ 2 - 1) * chebMoment r d := by
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ (r : ℝ) * ((d : ℝ) - 1) *
        (x ^ (r - 1) * (T ℝ (d + 1 : ℕ)).eval x)) volume 0 1 :=
      (((continuous_pow (r - 1)).mul (T ℝ (d + 1 : ℕ)).continuous).const_mul _).intervalIntegrable
        0 1
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ (r : ℝ) * ((d : ℝ) + 1) *
        (x ^ (r - 1) * (T ℝ (d - 1 : ℕ)).eval x)) volume 0 1 :=
      (((continuous_pow (r - 1)).mul (T ℝ (d - 1 : ℕ)).continuous).const_mul _).intervalIntegrable
        0 1
    have hi3 : IntervalIntegrable (fun x : ℝ ↦ 2 * ((d : ℝ) ^ 2 - 1) *
        (x ^ r * (T ℝ d).eval x)) volume 0 1 :=
      (((continuous_pow r).mul (T ℝ d).continuous).const_mul _).intervalIntegrable 0 1
    have hg'_eq : g' = fun x ↦
        ((r : ℝ) * ((d : ℝ) - 1) * (x ^ (r - 1) * (T ℝ (d + 1 : ℕ)).eval x) -
          (r : ℝ) * ((d : ℝ) + 1) * (x ^ (r - 1) * (T ℝ (d - 1 : ℕ)).eval x)) +
          2 * ((d : ℝ) ^ 2 - 1) * (x ^ r * (T ℝ d).eval x) := by
      ext x
      dsimp [g', P]
      simp only [eval_sub, eval_mul, eval_C]
      rw [← hdm1, ← hd1]
      ring
    rw [hg'_eq, intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    simp only [chebMoment]
    ring
  rw [hftc, hg1, hg0, sub_zero] at hsplit
  linarith

private lemma chebMoment_two_mul_step (r d : ℕ) (hr : 1 ≤ r) (hd : 1 ≤ d) :
    2 * chebMoment r d = chebMoment (r - 1) (d + 1) + chebMoment (r - 1) (d - 1) := by
  have hd1 : ((d + 1 : ℕ) : ℤ) = (d : ℤ) + 1 := by push_cast; ring
  have hdm1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
  have heq : (fun x : ℝ ↦ 2 * (x ^ r * (T ℝ d).eval x)) =
      fun x : ℝ ↦ x ^ (r - 1) * (T ℝ (d + 1 : ℕ)).eval x +
        x ^ (r - 1) * (T ℝ (d - 1 : ℕ)).eval x := by
    ext x
    have hrec := congrArg (Polynomial.eval x) (T_add_two ℝ ((d : ℤ) - 1))
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hrec
    have he2 : (d : ℤ) - 1 + 2 = ((d + 1 : ℕ) : ℤ) := by push_cast; ring
    have he1 : (d : ℤ) - 1 + 1 = (d : ℤ) := by omega
    rw [he2, he1, ← hdm1] at hrec
    have hxr : x ^ r = x ^ (r - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel hr]
    rw [hxr]
    linear_combination -x ^ (r - 1) * hrec
  simp only [chebMoment, ← intervalIntegral.integral_const_mul, heq]
  exact intervalIntegral.integral_add
    (((continuous_pow (r - 1)).mul (T ℝ (d + 1 : ℕ)).continuous).intervalIntegrable 0 1)
    (((continuous_pow (r - 1)).mul (T ℝ (d - 1 : ℕ)).continuous).intervalIntegrable 0 1)

private lemma chebMoment_step_same_diff (r d : ℕ) (hr : 1 ≤ r) (hd : 2 ≤ d) :
    ((d : ℝ) + (r : ℝ) + 1) * ((d : ℝ) - 1) * chebMoment r d =
      -1 + (r : ℝ) * (d : ℝ) * chebMoment (r - 1) (d - 1) := by
  have h1 := chebMoment_deriv_eval_eq r d hr hd
  have h2 := chebMoment_two_mul_step r d hr (by omega)
  linear_combination (h1 + (r : ℝ) * ((d : ℝ) - 1) * h2) / 2

private lemma chebMoment_step_inc_diff (r d : ℕ) (hr : 1 ≤ r) (hd : 2 ≤ d) :
    ((d : ℝ) - (r : ℝ) - 1) * ((d : ℝ) + 1) * chebMoment r d =
      -1 - (r : ℝ) * (d : ℝ) * chebMoment (r - 1) (d + 1) := by
  have h1 := chebMoment_deriv_eval_eq r d hr hd
  have h2 := chebMoment_two_mul_step r d hr (by omega)
  linear_combination (h1 - (r : ℝ) * ((d : ℝ) + 1) * h2) / 2

private lemma reciprocal_choose_sum_rec (n : ℕ) :
    2 * ((n : ℝ) + 1) * (∑ k ∈ Finset.range (n + 2), (1 : ℝ) / (((n + 1).choose k : ℕ) : ℝ)) =
      ((n : ℝ) + 2) * (∑ k ∈ Finset.range (n + 1), (1 : ℝ) / ((n.choose k : ℕ) : ℝ)) +
        2 * ((n : ℝ) + 1) := by
  let R : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.range (m + 1), (1 : ℝ) / ((m.choose k : ℕ) : ℝ)
  change 2 * ((n : ℝ) + 1) * R (n + 1) = ((n : ℝ) + 2) * R n + 2 * ((n : ℝ) + 1)
  have hid1 : ∀ k : ℕ, k ≤ n →
      ((n + 1 : ℕ) : ℝ) / (((n + 1).choose k : ℕ) : ℝ) =
        (((n + 1 - k : ℕ) : ℝ)) / ((n.choose k : ℕ) : ℝ) := by
    intro k hk
    have hpas : (n + 1 - k) * (n + 1).choose k = (n + 1) * n.choose k := by
      have hm := Nat.add_one_mul_choose_eq n (n - k)
      have hs1 : (n - k) + 1 = n + 1 - k := by omega
      have hs2 : n.choose (n - k) = n.choose k := Nat.choose_symm hk
      have hs3 : (n + 1).choose (n + 1 - k) = (n + 1).choose k :=
        Nat.choose_symm (by omega : k ≤ n + 1)
      rw [hs1, hs2, hs3] at hm
      linarith [hm]
    have hpas_r : ((n + 1 - k : ℕ) : ℝ) * ((n + 1).choose k : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by
      exact_mod_cast hpas
    have hc1 : ((n + 1).choose k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : k ≤ n + 1)).ne'
    have hc2 : (n.choose k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hk).ne'
    rw [div_eq_div_iff hc1 hc2]
    linear_combination -hpas_r
  have hid2 : ∀ k : ℕ, 1 ≤ k → k ≤ n + 1 →
      ((n + 1 : ℕ) : ℝ) / (((n + 1).choose k : ℕ) : ℝ) =
        (k : ℝ) / ((n.choose (k - 1) : ℕ) : ℝ) := by
    intro k hk1 hk2
    have hpas := Nat.add_one_mul_choose_eq n (k - 1)
    rw [show k - 1 + 1 = k by omega] at hpas
    have hpas_r : ((n + 1 : ℕ) : ℝ) * (n.choose (k - 1) : ℝ) =
        ((n + 1).choose k : ℝ) * (k : ℝ) := by
      exact_mod_cast hpas
    have hc1 : ((n + 1).choose k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hk2).ne'
    have hc2 : (n.choose (k - 1) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : k - 1 ≤ n)).ne'
    rw [div_eq_div_iff hc1 hc2]
    linear_combination hpas_r
  have hsum1 : ((n : ℝ) + 1) * R (n + 1) =
      ((n : ℝ) + 1) +
        ∑ k ∈ Finset.range (n + 1), (((n + 1 - k : ℕ) : ℝ)) / ((n.choose k : ℕ) : ℝ) := by
    dsimp [R]
    rw [Finset.mul_sum, Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, div_one, mul_one]
    rw [add_comm _ ((n : ℝ) + 1)]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_one_div, ← hid1 k hkn]
    push_cast; rfl
  have hsum2 : ((n : ℝ) + 1) * R (n + 1) =
      ((n : ℝ) + 1) + ∑ k ∈ Finset.range (n + 1), (((k + 1 : ℕ) : ℝ)) / ((n.choose k : ℕ) : ℝ) := by
    dsimp [R]
    rw [Finset.mul_sum, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, div_one, mul_one]
    rw [add_comm _ ((n : ℝ) + 1)]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_one_div]
    have h2 := hid2 (k + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h2
    rw [← h2]
    push_cast; rfl
  have hcomb : 2 * ((n : ℝ) + 1) * R (n + 1) =
      2 * ((n : ℝ) + 1) + ∑ k ∈ Finset.range (n + 1),
        (((n + 1 - k : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ)) / ((n.choose k : ℕ) : ℝ) := by
    have h := congrArg₂ (· + ·) hsum1 hsum2
    have hadd : (((n : ℝ) + 1) + ∑ k ∈ Finset.range (n + 1),
        (((n + 1 - k : ℕ) : ℝ)) / ((n.choose k : ℕ) : ℝ)) +
        (((n : ℝ) + 1) + ∑ k ∈ Finset.range (n + 1),
          (((k + 1 : ℕ) : ℝ)) / ((n.choose k : ℕ) : ℝ)) =
        2 * ((n : ℝ) + 1) + ∑ k ∈ Finset.range (n + 1),
          (((n + 1 - k : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ)) / ((n.choose k : ℕ) : ℝ) := by
      rw [show (((n : ℝ) + 1) + ∑ k ∈ Finset.range (n + 1),
            (((n + 1 - k : ℕ) : ℝ)) / ((n.choose k : ℕ) : ℝ)) +
          (((n : ℝ) + 1) + ∑ k ∈ Finset.range (n + 1),
            (((k + 1 : ℕ) : ℝ)) / ((n.choose k : ℕ) : ℝ)) =
          2 * ((n : ℝ) + 1) + (∑ k ∈ Finset.range (n + 1),
            (((n + 1 - k : ℕ) : ℝ)) / ((n.choose k : ℕ) : ℝ) +
            ∑ k ∈ Finset.range (n + 1),
            (((k + 1 : ℕ) : ℝ)) / ((n.choose k : ℕ) : ℝ)) by ring,
        ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ (add_div _ _ _).symm
    linarith
  have hnum : ∑ k ∈ Finset.range (n + 1),
      (((n + 1 - k : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ)) / ((n.choose k : ℕ) : ℝ) =
      ((n : ℝ) + 2) * R n := by
    dsimp [R]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    push_cast [Nat.cast_sub (by omega : k ≤ n + 1)]
    ring
  rw [hcomb, hnum]
  ring

/-- Chu--Guo evaluation (`m = 1`): `∑ k ∈ range (n + 1), (-1)^k * C(n + 1, 2k) / C(n, k) =
2 - ∑ k ∈ range (n + 1), 1 / C(n, k)` for all `n : ℕ`. -/
theorem chu_guo_eval_one (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (((n + 1).choose (2 * k) : ℝ) /
        ((n.choose k : ℕ) : ℝ)) =
      2 - ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / ((n.choose k : ℕ) : ℝ) := by
  let S1 : ℕ → ℝ := fun m ↦ 2 * ((m : ℝ) + 1) * chebMoment m (m + 1)
  have hS_rec : ∀ m : ℕ, 1 ≤ m →
      2 * (m : ℝ) * S1 m = -2 + ((m : ℝ) + 1) * S1 (m - 1) := by
    intro m hm
    have hstep := chebMoment_step_same_diff m (m + 1) hm (by omega)
    dsimp [S1]
    have hm_r : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    rw [show m + 1 - 1 = m by omega] at hstep
    rw [Nat.sub_add_cancel hm, hm_r]
    push_cast at hstep
    linear_combination 2 * hstep
  have hmain : ∀ m : ℕ,
      S1 m = 2 - ∑ k ∈ Finset.range (m + 1), (1 : ℝ) / ((m.choose k : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero =>
      dsimp [S1, chebMoment]
      simp only [Nat.cast_zero, zero_add, mul_one, pow_zero, one_mul, Nat.cast_one, T_one, eval_X,
        Finset.sum_singleton, Nat.choose_self, div_one]
      have hi : ∫ x in (0 : ℝ)..1, x = (1 / 2 : ℝ) := by simp
      rw [hi]
      norm_num
    | succ m ih =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hr := hS_rec (m + 1) hm1
      simp only [Nat.add_sub_cancel] at hr
      rw [ih] at hr
      have hRr := reciprocal_choose_sum_rec m
      apply mul_left_cancel₀ (show (2 * ((m + 1 : ℕ) : ℝ)) ≠ 0 by positivity)
      push_cast at hr hRr ⊢
      linarith
  have hch := chebMoment_eq_choose_sum (n := n) (m := 1) (by omega)
  rw [Nat.add_sub_cancel] at hch
  rw [← hch]
  exact hmain n

/-- Alternating binomial-quotient sum at shift `m = 0`:
`∑ k ∈ range (n + 1), (-1)^k * C(n, 2k) / C(n, k) = n + 1 - (n / 2) * ∑ 1 / C(n, k)`
for all `n : ℕ`. -/
theorem chu_guo_prop5 (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (((n.choose (2 * k) : ℝ)) / ((n.choose k : ℕ) : ℝ)) =
      (n : ℝ) + 1 - ((n : ℝ) / 2) *
        ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / ((n.choose k : ℕ) : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp [Finset.sum_range_succ]
      norm_num
    · have hn2 : 2 ≤ n := by omega
      have hstep := chebMoment_step_inc_diff (n + 1) n (by omega) hn2
      simp only [Nat.add_sub_cancel] at hstep
      have heq1 := chu_guo_eval_one n
      have hch1 := chebMoment_eq_choose_sum (n := n) (m := 1) (by omega)
      rw [Nat.add_sub_cancel] at hch1
      rw [← hch1] at heq1
      have hch0 := chebMoment_eq_choose_sum (n := n) (m := 0) (by omega)
      simp only [Nat.sub_zero, Nat.add_zero] at hch0
      rw [← hch0]
      push_cast at hstep
      linear_combination -hstep + ((n : ℝ) / 2) * heq1

/-- Chu--Guo evaluation (`m = 2`): for `1 ≤ n`,
`∑ k ∈ range (n + 1), (-1)^k * C(n + 2, 2k) / C(n, k) = -2 / n`. -/
theorem chu_guo_eval_two {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (((n + 2).choose (2 * k) : ℝ) /
        ((n.choose k : ℕ) : ℝ)) = -2 / (n : ℝ) := by
  have hstep := chebMoment_step_inc_diff n (n + 1) hn (by omega)
  have hch := chebMoment_eq_choose_sum (n := n) (m := 2) (by omega)
  rw [show n + 1 - 2 = n - 1 by omega] at hch
  rw [← hch]
  push_cast at hstep
  have hstep' : -((n : ℝ) * ((n : ℝ) + 1) * chebMoment (n - 1) (n + 2)) = 1 := by
    linear_combination -hstep
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  rw [show 2 * ((n : ℝ) + 1) * chebMoment (n - 1) (n + 2) =
      (-2 / (n : ℝ)) * (-((n : ℝ) * ((n : ℝ) + 1) * chebMoment (n - 1) (n + 2))) by
    field_simp [hn_ne], hstep', mul_one]

/-- Chu--Guo evaluation (`m = 3`): for `2 ≤ n`,
`∑ k ∈ Finset.range (n + 1), (-1)^k * C(n + 3, 2k) / C(n, k) = -2 * (n - 3) / (n * (n - 1))`. -/
theorem chu_guo_eval_three {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (((n + 3).choose (2 * k) : ℝ) /
        ((n.choose k : ℕ) : ℝ)) =
      -2 * ((n : ℝ) - 3) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hstep := chebMoment_step_inc_diff (n - 1) (n + 2) (by omega) (by omega)
  have hev2 := chu_guo_eval_two (n := n) (by omega)
  rw [← chebMoment_eq_choose_sum (n := n) (m := 2) (by omega)] at hev2
  rw [← chebMoment_eq_choose_sum (n := n) (m := 3) (by omega)]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm2 : 2 * ((n : ℝ) + 1) * chebMoment (n - 1) (n + 2) = -2 / (n : ℝ) := by
    simpa [show n + 1 - 2 = n - 1 by omega] using hev2
  rw [show n - 1 - 1 = n - 2 by omega, show n + 2 + 1 = n + 3 by omega] at hstep
  rw [show n + 1 - 3 = n - 2 by omega]
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hstep
  have hstep1 : 2 * ((n : ℝ) + 3) * chebMoment (n - 1) (n + 2) =
      -1 - ((n : ℝ) - 1) * ((n : ℝ) + 2) * chebMoment (n - 2) (n + 3) := by
    linear_combination hstep
  have hstep2 : ((n : ℝ) - 1) * ((n : ℝ) + 2) * (2 * ((n : ℝ) + 1) * chebMoment (n - 2) (n + 3)) =
      -2 * ((n : ℝ) + 1) -
        2 * ((n : ℝ) + 3) * (2 * ((n : ℝ) + 1) * chebMoment (n - 1) (n + 2)) := by
    linear_combination 2 * ((n : ℝ) + 1) * hstep1
  rw [hm2] at hstep2
  have hfac : ((n : ℝ) - 1) * ((n : ℝ) + 2) ≠ 0 := mul_ne_zero hn1_ne (by positivity)
  apply mul_left_cancel₀ hfac
  rw [hstep2]
  field_simp [hn_ne, hn1_ne]
  ring

/-- Chu--Guo evaluation (`m = 4`): for `3 ≤ n`,
`∑ k ∈ Finset.range (n + 1), (-1)^k * C(n + 4, 2k) / C(n, k) =
-2 * (n^2 - 7*n + 16) / ((n - 2) * (n - 1) * n)`. -/
theorem chu_guo_eval_four {n : ℕ} (hn : 3 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (((n + 4).choose (2 * k) : ℝ) /
        ((n.choose k : ℕ) : ℝ)) =
      -2 * ((n : ℝ) ^ 2 - 7 * (n : ℝ) + 16) / (((n : ℝ) - 2) * ((n : ℝ) - 1) * (n : ℝ)) := by
  have hstep := chebMoment_step_inc_diff (n - 2) (n + 3) (by omega) (by omega)
  have hev3 := chu_guo_eval_three (n := n) (by omega)
  rw [← chebMoment_eq_choose_sum (n := n) (m := 3) (by omega)] at hev3
  rw [← chebMoment_eq_choose_sum (n := n) (m := 4) (by omega)]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hnr : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := by linarith
  have hm3 : 2 * ((n : ℝ) + 1) * chebMoment (n - 2) (n + 3) =
      -2 * ((n : ℝ) - 3) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    simpa [show n + 1 - 3 = n - 2 by omega] using hev3
  rw [show n - 2 - 1 = n - 3 by omega, show n + 3 + 1 = n + 4 by omega] at hstep
  rw [show n + 1 - 4 = n - 3 by omega]
  push_cast [Nat.cast_sub (by omega : 2 ≤ n)] at hstep
  have hstep1 : 4 * ((n : ℝ) + 4) * chebMoment (n - 2) (n + 3) =
      -1 - ((n : ℝ) - 2) * ((n : ℝ) + 3) * chebMoment (n - 3) (n + 4) := by
    linear_combination hstep
  have hstep2 : ((n : ℝ) - 2) * ((n : ℝ) + 3) * (2 * ((n : ℝ) + 1) * chebMoment (n - 3) (n + 4)) =
      -2 * ((n : ℝ) + 1) -
        4 * ((n : ℝ) + 4) * (2 * ((n : ℝ) + 1) * chebMoment (n - 2) (n + 3)) := by
    linear_combination 2 * ((n : ℝ) + 1) * hstep1
  rw [hm3] at hstep2
  have hfac : ((n : ℝ) - 2) * ((n : ℝ) + 3) ≠ 0 := mul_ne_zero hn2_ne (by positivity)
  apply mul_left_cancel₀ hfac
  rw [hstep2]
  field_simp [hn_ne, hn1_ne, hn2_ne]
  ring

/-! ### Shifted Girard--Waring combinatorial sums and specializations -/

/-- For `0 < n + m` and `m ≤ n + 1` (equivalently `0 < n + m ≤ 2n + 1`), the weighted binomial
sum equals `(1 / (2(n+1)(n+m))) * ∑ (-1)^k C(n+m, 2k) / C(n, k)`. -/
theorem thm26_combinatorial_sum {n m : ℕ} (hpos : 0 < n + m) (hm : m ≤ n + 1) :
    ∑ k ∈ Finset.range (n + m + 1),
        (-2 : ℝ) ^ k / (((n + m + k : ℝ) * (n - m + k + 2 : ℤ))) *
          (((n + m + k).choose (n + m - k) : ℝ) / ((n + 1 - m + k).choose k : ℝ)) =
      (1 / (2 * ((n : ℝ) + 1) * ((n : ℝ) + (m : ℝ)))) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (((n + m).choose (2 * k) : ℝ) / ((n.choose k : ℕ) : ℝ)) := by
  have hT := sum_neg_two_pow_mul_one_sub_chebT (R := ℝ) hpos
  have hint_lhs : ∀ k ∈ Finset.range (n + m + 1), IntervalIntegrable
      (fun x : ℝ ↦ (-2 : ℝ) ^ k * (((n + m : ℕ) : ℝ) / (((n + m : ℕ) : ℝ) + (k : ℝ))) *
        (((n + m + k).choose (n + m - k) : ℝ)) * (x ^ (n + 1 - m) * (1 - x) ^ k)) volume 0 1 :=
    fun k _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 1
  have hint_eq : ∫ x in (0 : ℝ)..1, x ^ (n + 1 - m) * (T ℝ (n + m : ℕ)).eval x =
      ∑ k ∈ Finset.range (n + m + 1),
        (-2 : ℝ) ^ k * (((n + m : ℕ) : ℝ) / (((n + m : ℕ) : ℝ) + (k : ℝ))) *
          (((n + m + k).choose (n + m - k) : ℝ)) *
          ∫ x in (0 : ℝ)..1, x ^ (n + 1 - m) * (1 - x) ^ k := by
    have hfun : (fun x : ℝ ↦ x ^ (n + 1 - m) * (T ℝ (n + m : ℕ)).eval x) =
        fun x : ℝ ↦ ∑ k ∈ Finset.range (n + m + 1),
          (-2 : ℝ) ^ k * (((n + m : ℕ) : ℝ) / (((n + m : ℕ) : ℝ) + (k : ℝ))) *
            (((n + m + k).choose (n + m - k) : ℝ)) * (x ^ (n + 1 - m) * (1 - x) ^ k) := by
      ext x
      rw [← hT x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfun, intervalIntegral.integral_finsetSum hint_lhs]
    refine Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
  have hB : ∫ x in (0 : ℝ)..1, x ^ (n + 1 - m) * (T ℝ (n + m : ℕ)).eval x =
      (1 / (2 * ((n : ℝ) + 1))) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (((n + m).choose (2 * k) : ℝ) / ((n.choose k : ℕ) : ℝ)) := by
    have h := chebMoment_eq_choose_sum (n := n) (m := m) hm
    dsimp [chebMoment] at h
    have h2n : 2 * ((n : ℝ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ h2n
    rw [show ((n + m : ℕ) : ℤ) = (n : ℤ) + (m : ℤ) by push_cast; ring] at ⊢
    rw [h]
    field_simp [h2n]
  rw [hB] at hint_eq
  have hsum_eq : ∑ k ∈ Finset.range (n + m + 1),
      (-2 : ℝ) ^ k * (((n + m : ℕ) : ℝ) / (((n + m : ℕ) : ℝ) + (k : ℝ))) *
        (((n + m + k).choose (n + m - k) : ℝ)) *
        ∫ x in (0 : ℝ)..1, x ^ (n + 1 - m) * (1 - x) ^ k =
      ((n : ℝ) + (m : ℝ)) *
        ∑ k ∈ Finset.range (n + m + 1),
          (-2 : ℝ) ^ k / (((n + m + k : ℝ) * (n - m + k + 2 : ℤ))) *
            (((n + m + k).choose (n + m - k) : ℝ) / ((n + 1 - m + k).choose k : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_pow_mul_one_sub_pow (n + 1 - m) k]
    have hcast1 : ((n + 1 - m + k + 1 : ℕ) : ℝ) = ((n - m + k + 2 : ℤ) : ℝ) := by
      have hz : ((n + 1 - m + k + 1 : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) + (k : ℤ) + 2 := by
        have := Int.ofNat_sub hm
        omega
      exact_mod_cast hz
    rw [hcast1]
    have hdn1 : ((n : ℝ) + (m : ℝ) + (k : ℝ)) ≠ 0 := by exact_mod_cast (by omega : n + m + k ≠ 0)
    have hdn2 : (((n : ℤ) - (m : ℤ) + (k : ℤ) + 2) : ℝ) ≠ 0 := by
      have : (n : ℤ) - (m : ℤ) + (k : ℤ) + 2 ≥ 1 := by omega
      exact_mod_cast (by omega : (n : ℤ) - (m : ℤ) + (k : ℤ) + 2 ≠ 0)
    have hdc : ((n + 1 - m + k).choose k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k ≤ n + 1 - m + k)).ne'
    push_cast
    field_simp [hdn1, hdn2, hdc]
  rw [hsum_eq] at hint_eq
  have hnm : (n : ℝ) + (m : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  apply mul_left_cancel₀ hnm
  have hr : ((n : ℝ) + (m : ℝ)) *
      ((1 / (2 * ((n : ℝ) + 1) * ((n : ℝ) + (m : ℝ)))) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (((n + m).choose (2 * k) : ℝ) / ((n.choose k : ℕ) : ℝ))) =
      1 / (2 * ((n : ℝ) + 1)) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (((n + m).choose (2 * k) : ℝ) / ((n.choose k : ℕ) : ℝ)) := by
    field_simp [hnm]
  exact hint_eq.symm.trans hr.symm

/-- Four-binomial-coefficient reformulation: for `0 < n + m` and `m ≤ n + 1`, multiplying by
`n + m` and rewriting via `ratio_mul_choose_eq_triple_choose`. -/
theorem thm26_four_binom_form {n m : ℕ} (hpos : 0 < n + m) (hm : m ≤ n + 1) :
    ∑ k ∈ Finset.range (n + m + 1),
        (-2 : ℝ) ^ k / ((n - m + k + 2 : ℤ) : ℝ) *
          ((((n + m + k - 1).choose k : ℝ) / ((n + 1 - m + k).choose k : ℝ)) *
            (((n + m).choose k : ℝ) / ((2 * k).choose k : ℝ))) =
      (1 / (2 * ((n : ℝ) + 1))) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (((n + m).choose (2 * k) : ℝ) / ((n.choose k : ℕ) : ℝ)) := by
  have h := congrArg (((n : ℝ) + (m : ℝ)) * ·) (thm26_combinatorial_sum hpos hm)
  have hnm : (n : ℝ) + (m : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [Finset.mul_sum] at h
  have hrewrite : ∑ k ∈ Finset.range (n + m + 1),
      ((n : ℝ) + (m : ℝ)) *
        ((-2 : ℝ) ^ k / ((n + m + k : ℝ) * (n - m + k + 2 : ℤ)) *
          (((n + m + k).choose (n + m - k) : ℝ) / ((n + 1 - m + k).choose k : ℝ))) =
      ∑ k ∈ Finset.range (n + m + 1),
        (-2 : ℝ) ^ k / ((n - m + k + 2 : ℤ) : ℝ) *
          ((((n + m + k - 1).choose k : ℝ) / ((n + 1 - m + k).choose k : ℝ)) *
            (((n + m).choose k : ℝ) / ((2 * k).choose k : ℝ))) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have htr := ratio_mul_choose_eq_triple_choose (K := ℝ) hpos hk_le
    have hz : ((n - m + k + 2 : ℤ) : ℝ) = (n : ℝ) - (m : ℝ) + (k : ℝ) + 2 := by push_cast; ring
    have h1 : ((n : ℝ) + (m : ℝ)) *
        ((-2 : ℝ) ^ k / ((n + m + k : ℝ) * (n - m + k + 2 : ℤ)) *
          (((n + m + k).choose (n + m - k) : ℝ) / ((n + 1 - m + k).choose k : ℝ))) =
        (((-2 : ℝ) ^ k / (n - m + k + 2 : ℤ)) / ((n + 1 - m + k).choose k : ℝ)) *
          ((((n + m : ℕ) : ℝ) / (((n + m : ℕ) : ℝ) + (k : ℝ))) *
            ((n + m + k).choose (n + m - k) : ℝ)) := by
      have hd1 : (n : ℝ) + (m : ℝ) + (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : n + m + k ≠ 0)
      have hd2 : ((n - m + k + 2 : ℤ) : ℝ) ≠ 0 := by
        rw [hz]
        have : (n : ℤ) - (m : ℤ) + (k : ℤ) + 2 ≥ 1 := by omega
        exact_mod_cast (by omega : (n : ℤ) - (m : ℤ) + (k : ℤ) + 2 ≠ 0)
      have hd3 : ((n + 1 - m + k).choose k : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k ≤ n + 1 - m + k)).ne'
      push_cast
      field_simp [hd1, hd2, hd3]
    have h2 : (((-2 : ℝ) ^ k / (n - m + k + 2 : ℤ)) / ((n + 1 - m + k).choose k : ℝ)) *
        (((n + m + k - 1).choose k : ℝ) * ((n + m).choose k : ℝ) / ((2 * k).choose k : ℝ)) =
        (-2 : ℝ) ^ k / ((n - m + k + 2 : ℤ) : ℝ) *
          ((((n + m + k - 1).choose k : ℝ) / ((n + 1 - m + k).choose k : ℝ)) *
            (((n + m).choose k : ℝ) / ((2 * k).choose k : ℝ))) := by
      ring
    rw [h1, htr, h2]
  rw [hrewrite] at h
  rw [h]
  field_simp [hnm]

private lemma add_one_mul_add_choose_eq (n k : ℕ) :
    ((n : ℝ) + 1) * ((n + 1 + k).choose k : ℝ) =
      ((n : ℝ) + (k : ℝ) + 1) * ((n + k).choose k : ℝ) := by
  have hpas := Nat.add_one_mul_choose_eq (n + k) n
  have h1 : (n + k).choose n = (n + k).choose k := by
    rw [← Nat.choose_symm (by omega : k ≤ n + k), Nat.add_sub_cancel]
  have h2 : (n + k + 1).choose (n + 1) = (n + 1 + k).choose k := by
    rw [show n + 1 + k = n + k + 1 by omega, ← Nat.choose_symm (by omega : k ≤ n + k + 1),
      show n + k + 1 - k = n + 1 by omega]
  rw [h1, h2] at hpas
  have hc := congrArg (Nat.cast (R := ℝ)) hpas
  push_cast at hc ⊢
  linarith

/-- Specialization of the shifted combinatorial identity at `m = 0` (`1 ≤ n`). -/
theorem thm26_spec_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
        (-2 : ℝ) ^ k / (((n + k : ℝ) * ((n + k + 1 : ℝ)) * ((n + k + 2 : ℝ)))) *
          (((n + k).choose (n - k) : ℝ) / ((n + k).choose k : ℝ)) =
      (1 / (2 * (n : ℝ) * ((n : ℝ) + 1) ^ 2)) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * ((n.choose (2 * k) : ℝ) / ((n.choose k : ℕ) : ℝ)) := by
  have h := thm26_combinatorial_sum (n := n) (m := 0) (by omega) (by omega)
  simp only [add_zero, Nat.sub_zero, Nat.cast_zero, sub_zero] at h
  have hsum : ∑ k ∈ Finset.range (n + 1),
      (-2 : ℝ) ^ k / (((n + k : ℝ) * ((n + k + 1 : ℝ)) * ((n + k + 2 : ℝ)))) *
        (((n + k).choose (n - k) : ℝ) / ((n + k).choose k : ℝ)) =
      (1 / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1),
        (-2 : ℝ) ^ k / (((n + k : ℝ) * ((n + k + 2 : ℤ) : ℝ))) *
          (((n + k).choose (n - k) : ℝ) / ((n + 1 + k).choose k : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrel := add_one_mul_add_choose_eq n k
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : ((n + k).choose k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k ≤ n + k)).ne'
    have h3 : ((n + 1 + k).choose k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k ≤ n + 1 + k)).ne'
    have hnk2 : ((n + k + 2 : ℤ) : ℝ) = (n : ℝ) + (k : ℝ) + 2 := by push_cast; ring
    rw [hnk2]
    rcases eq_or_ne ((n : ℝ) + (k : ℝ)) 0 with hnk0 | hnk_ne
    · have : n = 0 := by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        exact_mod_cast (by linarith : (n : ℝ) = 0)
      omega
    · have hnk1_ne : (n : ℝ) + (k : ℝ) + 1 ≠ 0 := by positivity
      have hnk2_ne : (n : ℝ) + (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [h1, h2, h3, hnk_ne, hnk1_ne, hnk2_ne]
      linear_combination ((n + k).choose (n - k) : ℝ) * hrel
  rw [hsum, h]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn_ne, hn1_ne]

/-- Specialization of the shifted combinatorial identity at `m = n` (`1 ≤ n`). -/
theorem thm26_spec_n {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (2 * n + 1),
        (-2 : ℝ) ^ k / (((2 * (n : ℝ) + (k : ℝ)) * ((k : ℝ) + 1) * ((k : ℝ) + 2))) *
          (((2 * n + k).choose (2 * n - k) : ℝ)) =
      (1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (((2 * n).choose (2 * k) : ℝ) / ((n.choose k : ℕ) : ℝ)) := by
  have h := thm26_combinatorial_sum (n := n) (m := n) (by omega) (by omega)
  rw [show n + n = 2 * n by omega, show n + 1 - n = 1 by omega] at h
  have hlhs : ∑ k ∈ Finset.range (2 * n + 1),
      (-2 : ℝ) ^ k / (((2 * (n : ℝ) + (k : ℝ)) * ((k : ℝ) + 1) * ((k : ℝ) + 2))) *
        (((2 * n + k).choose (2 * n - k) : ℝ)) =
      ∑ k ∈ Finset.range (2 * n + 1),
        (-2 : ℝ) ^ k / (((n + n + k : ℝ) * ((n : ℤ) - (n : ℤ) + (k : ℤ) + 2 : ℤ))) *
          (((2 * n + k).choose (2 * n - k) : ℝ) / ((1 + k).choose k : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc1 : (1 + k).choose k = k + 1 := by
      rw [show 1 + k = k + 1 by omega, ← Nat.choose_symm (by omega : k ≤ k + 1),
        show k + 1 - k = 1 by omega, Nat.choose_one_right]
    rw [hc1]
    have hcz : (((n : ℤ) - (n : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) = (k : ℝ) + 2 := by
      push_cast; ring
    have hcn : (n : ℝ) + (n : ℝ) + (k : ℝ) = 2 * (n : ℝ) + (k : ℝ) := by ring
    rw [hcz, hcn]
    have hd1 : 2 * (n : ℝ) + (k : ℝ) ≠ 0 := by positivity
    have hd2 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hd3 : (k : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp [hd1, hd2, hd3]
  rw [hlhs, h]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn_ne, hn1_ne]
  ring

/-- Closed-form Chu--Guo identity at shift `m = 0` (`1 ≤ n`):
`∑ (-2)^k / ((n+k)(n+k+1)(n+k+2)) * C(n,k)/C(2k,k) = 1/(2n(n+1)) - 1/(4(n+1)^2) * ∑ 1/C(n,k)`. -/
theorem thm26_comb_m0_chu_guo {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
        (-2 : ℝ) ^ k / (((n + k : ℝ) * ((n + k + 1 : ℝ)) * ((n + k + 2 : ℝ)))) *
          ((n.choose k : ℝ) / ((2 * k).choose k : ℝ)) =
      1 / (2 * (n : ℝ) * ((n : ℝ) + 1)) -
        (1 / (4 * ((n : ℝ) + 1) ^ 2)) *
          ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / ((n.choose k : ℕ) : ℝ) := by
  have h4 := thm26_four_binom_form (n := n) (m := 0) (by omega) (by omega)
  simp only [add_zero, Nat.cast_zero, sub_zero, Nat.sub_zero] at h4
  have h1 := chu_guo_prop5 n
  have hlhs : ∑ k ∈ Finset.range (n + 1),
      (-2 : ℝ) ^ k / (((n + k : ℝ) * ((n + k + 1 : ℝ)) * ((n + k + 2 : ℝ)))) *
        ((n.choose k : ℝ) / ((2 * k).choose k : ℝ)) =
      (1 / ((n : ℝ) * ((n : ℝ) + 1))) *
        ∑ k ∈ Finset.range (n + 1),
          (-2 : ℝ) ^ k / ((n + k + 2 : ℤ) : ℝ) *
            ((((n + k - 1).choose k : ℝ) / ((n + 1 + k).choose k : ℝ)) *
              ((n.choose k : ℝ) / ((2 * k).choose k : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpas := Nat.add_one_mul_choose_eq (n + k - 1) (n - 1)
    have hs1 : n + k - 1 + 1 = n + k := by omega
    have hs2 : n - 1 + 1 = n := by omega
    rw [hs1, hs2] at hpas
    have hsym1 : (n + k - 1).choose (n - 1) = (n + k - 1).choose k := by
      rw [← Nat.choose_symm (by omega : k ≤ n + k - 1), show n + k - 1 - k = n - 1 by omega]
    have hsym2 : (n + k).choose n = (n + k).choose k := by
      rw [← Nat.choose_symm (by omega : k ≤ n + k), Nat.add_sub_cancel]
    rw [hsym1, hsym2] at hpas
    have hnat1 : ((n + k : ℝ)) * ((n + k - 1).choose k : ℝ) = ((n + k).choose k : ℝ) * (n : ℝ) := by
      exact_mod_cast hpas
    have hnat2 := add_one_mul_add_choose_eq n k
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hnk_ne : (n : ℝ) + (k : ℝ) ≠ 0 := by positivity
    have hnk1_ne : (n : ℝ) + (k : ℝ) + 1 ≠ 0 := by positivity
    have hnk2_ne : (n : ℝ) + (k : ℝ) + 2 ≠ 0 := by positivity
    have hc2k : ((2 * k).choose k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k ≤ 2 * k)).ne'
    have hcnk1 : ((n + 1 + k).choose k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k ≤ n + 1 + k)).ne'
    have hcnk : ((n + k).choose k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k ≤ n + k)).ne'
    have hcast_z : ((n + k + 2 : ℤ) : ℝ) = (n : ℝ) + (k : ℝ) + 2 := by push_cast; ring
    rw [hcast_z]
    field_simp [hn_ne, hn1_ne, hnk_ne, hnk1_ne, hnk2_ne, hc2k, hcnk1, hcnk]
    calc
      (n : ℝ) * (n.choose k : ℝ) * ((n : ℝ) + 1) * ((n + 1 + k).choose k : ℝ)
        = (n : ℝ) * (n.choose k : ℝ) * (((n : ℝ) + 1) * ((n + 1 + k).choose k : ℝ)) := by ring
      _ = (n : ℝ) * (n.choose k : ℝ) * (((n : ℝ) + (k : ℝ) + 1) * ((n + k).choose k : ℝ)) := by
          rw [hnat2]
      _ = ((n : ℝ) + (k : ℝ) + 1) * (n.choose k : ℝ) * (((n + k).choose k : ℝ) * (n : ℝ)) := by
          ring
      _ = ((n : ℝ) + (k : ℝ) + 1) * (n.choose k : ℝ) *
          (((n : ℝ) + (k : ℝ)) * ((n + k - 1).choose k : ℝ)) := by rw [← hnat1]
      _ = _ := by ring
  rw [hlhs, h4, h1]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn_ne, hn1_ne]
  ring

/-- Shifted combinatorial sum evaluation at `m = 1` (`0 ≤ n`). -/
theorem ex11_m1 (n : ℕ) :
    ∑ k ∈ Finset.range (n + 2),
        (-2 : ℝ) ^ k / ((n + 1 + k : ℝ) ^ 2) *
          (((n + 1 + k).choose (n + 1 - k) : ℝ) / ((n + k).choose k : ℝ)) =
      (1 / (2 * ((n : ℝ) + 1) ^ 2)) *
        (2 - ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / ((n.choose k : ℕ) : ℝ)) := by
  have h := thm26_combinatorial_sum (n := n) (m := 1) (by omega) (by omega)
  rw [chu_guo_eval_one n] at h
  have hlhs : ∑ k ∈ Finset.range (n + 2),
      (-2 : ℝ) ^ k / ((n + 1 + k : ℝ) ^ 2) *
        (((n + 1 + k).choose (n + 1 - k) : ℝ) / ((n + k).choose k : ℝ)) =
      ∑ k ∈ Finset.range (n + 1 + 1),
        (-2 : ℝ) ^ k / (((n + 1 + k : ℝ) * (((n : ℤ) - (1 : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ))) *
          (((n + 1 + k).choose (n + 1 - k) : ℝ) / ((n + 1 - 1 + k).choose k : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_sub_cancel]
    have hz : (((n : ℤ) - (1 : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) = (n : ℝ) + 1 + (k : ℝ) := by
      push_cast; ring
    rw [hz]
    ring
  rw [hlhs]
  have h' : ∑ k ∈ Finset.range (n + 1 + 1),
        (-2 : ℝ) ^ k / (((n + 1 + k : ℝ) * (((n : ℤ) - (1 : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ))) *
          (((n + 1 + k).choose (n + 1 - k) : ℝ) / ((n + 1 - 1 + k).choose k : ℝ)) =
      1 / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 1)) *
        (2 - ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / ((n.choose k : ℕ) : ℝ)) := by
    simpa [Nat.cast_add, Nat.cast_one] using h
  rw [h']
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hn1]

/-- Shifted combinatorial sum evaluation at `m = 2` (`1 ≤ n`). -/
theorem ex11_m2 {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 3),
        (-2 : ℝ) ^ k / (((n + k : ℝ) * ((n + 2 + k : ℝ)))) *
          (((n + 2 + k).choose (n + 2 - k) : ℝ) / ((n - 1 + k).choose k : ℝ)) =
      -1 / ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have h := thm26_combinatorial_sum (n := n) (m := 2) (by omega) (by omega)
  rw [chu_guo_eval_two hn] at h
  have hlhs : ∑ k ∈ Finset.range (n + 3),
      (-2 : ℝ) ^ k / (((n + k : ℝ) * ((n + 2 + k : ℝ)))) *
        (((n + 2 + k).choose (n + 2 - k) : ℝ) / ((n - 1 + k).choose k : ℝ)) =
      ∑ k ∈ Finset.range (n + 2 + 1),
        (-2 : ℝ) ^ k / (((n + 2 + k : ℝ) * (((n : ℤ) - (2 : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ))) *
          (((n + 2 + k).choose (n + 2 - k) : ℝ) / ((n + 1 - 2 + k).choose k : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hm1 : n + 1 - 2 + k = n - 1 + k := by omega
    have hz : (((n : ℤ) - (2 : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) = (n : ℝ) + (k : ℝ) := by
      push_cast; ring
    rw [hm1, hz]
    ring
  rw [hlhs]
  have h' : ∑ k ∈ Finset.range (n + 2 + 1),
        (-2 : ℝ) ^ k / (((n + 2 + k : ℝ) * (((n : ℤ) - (2 : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ))) *
          (((n + 2 + k).choose (n + 2 - k) : ℝ) / ((n + 1 - 2 + k).choose k : ℝ)) =
      1 / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) * (-2 / (n : ℝ)) := by
    simpa [Nat.cast_add, Nat.cast_ofNat] using h
  rw [h']
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hn_ne, hn1_ne, hn2_ne]

/-- Shifted combinatorial sum evaluation at `m = 3` (`2 ≤ n`). -/
theorem ex11_m3 {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range (n + 4),
        (-2 : ℝ) ^ k / (((n - 1 + k : ℝ) * ((n + 3 + k : ℝ)))) *
          (((n + 3 + k).choose (n + 3 - k) : ℝ) / ((n - 2 + k).choose k : ℝ)) =
      (3 - (n : ℝ)) / (((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 3)) := by
  have h := thm26_combinatorial_sum (n := n) (m := 3) (by omega) (by omega)
  rw [chu_guo_eval_three hn] at h
  have hlhs : ∑ k ∈ Finset.range (n + 4),
      (-2 : ℝ) ^ k / (((n - 1 + k : ℝ) * ((n + 3 + k : ℝ)))) *
        (((n + 3 + k).choose (n + 3 - k) : ℝ) / ((n - 2 + k).choose k : ℝ)) =
      ∑ k ∈ Finset.range (n + 3 + 1),
        (-2 : ℝ) ^ k / (((n + 3 + k : ℝ) * (((n : ℤ) - (3 : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ))) *
          (((n + 3 + k).choose (n + 3 - k) : ℝ) / ((n + 1 - 3 + k).choose k : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hm1 : n + 1 - 3 + k = n - 2 + k := by omega
    have hz : (((n : ℤ) - (3 : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) = (n : ℝ) - 1 + (k : ℝ) := by
      push_cast; ring
    rw [hm1, hz]
    ring
  rw [hlhs]
  have h' : ∑ k ∈ Finset.range (n + 3 + 1),
        (-2 : ℝ) ^ k / (((n + 3 + k : ℝ) * (((n : ℤ) - (3 : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ))) *
          (((n + 3 + k).choose (n + 3 - k) : ℝ) / ((n + 1 - 3 + k).choose k : ℝ)) =
      1 / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 3)) *
        (-2 * ((n : ℝ) - 3) / ((n : ℝ) * ((n : ℝ) - 1))) := by
    simpa [Nat.cast_add, Nat.cast_ofNat] using h
  rw [h']
  have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn1p_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn3_ne : (n : ℝ) + 3 ≠ 0 := by positivity
  field_simp [hn_ne, hn1_ne, hn1p_ne, hn3_ne]
  ring

/-- Shifted combinatorial sum evaluation at `m = 4` (`3 ≤ n`). -/
theorem ex11_m4 {n : ℕ} (hn : 3 ≤ n) :
    ∑ k ∈ Finset.range (n + 5),
        (-2 : ℝ) ^ k / (((n - 2 + k : ℝ) * ((n + 4 + k : ℝ)))) *
          (((n + 4 + k).choose (n + 4 - k) : ℝ) / ((n - 3 + k).choose k : ℝ)) =
      (-(n : ℝ) ^ 2 + 7 * (n : ℝ) - 16) /
        (((n : ℝ) - 2) * ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 4)) := by
  have h := thm26_combinatorial_sum (n := n) (m := 4) (by omega) (by omega)
  rw [chu_guo_eval_four hn] at h
  have hlhs : ∑ k ∈ Finset.range (n + 5),
      (-2 : ℝ) ^ k / (((n - 2 + k : ℝ) * ((n + 4 + k : ℝ)))) *
        (((n + 4 + k).choose (n + 4 - k) : ℝ) / ((n - 3 + k).choose k : ℝ)) =
      ∑ k ∈ Finset.range (n + 4 + 1),
        (-2 : ℝ) ^ k / (((n + 4 + k : ℝ) * (((n : ℤ) - (4 : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ))) *
          (((n + 4 + k).choose (n + 4 - k) : ℝ) / ((n + 1 - 4 + k).choose k : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hm1 : n + 1 - 4 + k = n - 3 + k := by omega
    have hz : (((n : ℤ) - (4 : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) = (n : ℝ) - 2 + (k : ℝ) := by
      push_cast; ring
    rw [hm1, hz]
    ring
  rw [hlhs]
  have h' : ∑ k ∈ Finset.range (n + 4 + 1),
        (-2 : ℝ) ^ k / (((n + 4 + k : ℝ) * (((n : ℤ) - (4 : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ))) *
          (((n + 4 + k).choose (n + 4 - k) : ℝ) / ((n + 1 - 4 + k).choose k : ℝ)) =
      1 / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 4)) *
        (-2 * ((n : ℝ) ^ 2 - 7 * (n : ℝ) + 16) / (((n : ℝ) - 2) * ((n : ℝ) - 1) * (n : ℝ))) := by
    simpa [Nat.cast_add, Nat.cast_ofNat] using h
  rw [h']
  have hnr : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := by linarith
  have hn1p_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn4_ne : (n : ℝ) + 4 ≠ 0 := by positivity
  field_simp [hn_ne, hn1_ne, hn2_ne, hn1p_ne, hn4_ne]
  ring

/-! ### Theorem 27 (`comb_thm2`): double-sum relation via `(1 + x) ^ k` -/

private lemma integral_pow_mul_one_add_pow (r k : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ r * (1 + x) ^ k) =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) / ((r + 1 + j : ℕ) : ℝ) := by
  have heq : (fun x : ℝ ↦ x ^ r * (1 + x) ^ k) =
      fun x : ℝ ↦ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * x ^ (r + j) := by
    ext x
    rw [add_comm 1 x, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, pow_add]
    ring
  have hint : ∀ j ∈ Finset.range (k + 1), IntervalIntegrable
      (fun x : ℝ ↦ (k.choose j : ℝ) * x ^ (r + j)) volume 0 1 :=
    fun j _ ↦ ((continuous_pow (r + j)).const_mul _).intervalIntegrable 0 1
  rw [heq, intervalIntegral.integral_finsetSum hint]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, sub_zero, Nat.cast_add, Nat.cast_one]
  ring

/-- Double-sum combinatorial identity obtained by integrating `(1 + x)^k` against `x^(n + 1 - m)`
for `m ≤ n + 1` and `0 < n + m` (excluding `n = m = 0` where `n + m = 0`): equals
`(-1)^{n+m} / (2(n+1)(n+m)) * ∑ (-1)^k C(n+m, 2k) / C(n, k)`. -/
theorem thm27_double_sum {n m : ℕ} (hpos : 0 < n + m) (hm : m ≤ n + 1) :
    ∑ j ∈ Finset.range (n + m + 1), ∑ k ∈ Finset.range (n + m - j + 1),
        (-2 : ℝ) ^ (k + j) / (((n + m + k + j : ℝ) * (n - m + j + 2 : ℤ))) *
          (((n + m + k + j).choose (n + m - k - j) : ℝ) * ((k + j).choose j : ℝ)) =
      ((-1 : ℝ) ^ (n + m) / (2 * ((n : ℝ) + 1) * ((n : ℝ) + (m : ℝ)))) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (((n + m).choose (2 * k) : ℝ) / ((n.choose k : ℕ) : ℝ)) := by
  have hT : ∀ x : ℝ, ∑ k ∈ Finset.range (n + m + 1),
      (-2 : ℝ) ^ k * (((n + m : ℕ) : ℝ) / (((n + m : ℕ) : ℝ) + (k : ℝ))) *
        ((n + m + k).choose (n + m - k) : ℝ) * (1 + x) ^ k =
      (-1 : ℝ) ^ (n + m) * (T ℝ ((n + m : ℕ) : ℤ)).eval x :=
    fun x ↦ (sum_neg_two_pow_waring_chebT (R := ℝ) hpos x).2
  have hint_lhs : ∀ l ∈ Finset.range (n + m + 1), IntervalIntegrable
      (fun x : ℝ ↦ (-2 : ℝ) ^ l * (((n + m : ℕ) : ℝ) / (((n + m : ℕ) : ℝ) + (l : ℝ))) *
        (((n + m + l).choose (n + m - l) : ℝ)) * (x ^ (n + 1 - m) * (1 + x) ^ l)) volume 0 1 :=
    fun l _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 1
  have hint_eq : ∫ x in (0 : ℝ)..1,
      (-1 : ℝ) ^ (n + m) * (x ^ (n + 1 - m) * (T ℝ ((n + m : ℕ) : ℤ)).eval x) =
      ∑ l ∈ Finset.range (n + m + 1),
        (-2 : ℝ) ^ l * (((n + m : ℕ) : ℝ) / (((n + m : ℕ) : ℝ) + (l : ℝ))) *
          (((n + m + l).choose (n + m - l) : ℝ)) *
          ∫ x in (0 : ℝ)..1, x ^ (n + 1 - m) * (1 + x) ^ l := by
    have hfun : (fun x : ℝ ↦
        (-1 : ℝ) ^ (n + m) * (x ^ (n + 1 - m) * (T ℝ ((n + m : ℕ) : ℤ)).eval x)) =
        fun x : ℝ ↦ ∑ l ∈ Finset.range (n + m + 1),
          (-2 : ℝ) ^ l * (((n + m : ℕ) : ℝ) / (((n + m : ℕ) : ℝ) + (l : ℝ))) *
            (((n + m + l).choose (n + m - l) : ℝ)) * (x ^ (n + 1 - m) * (1 + x) ^ l) := by
      ext x
      have hx := (hT x).symm
      rw [show (-1 : ℝ) ^ (n + m) * (x ^ (n + 1 - m) * (T ℝ ((n + m : ℕ) : ℤ)).eval x) =
          x ^ (n + 1 - m) * ((-1 : ℝ) ^ (n + m) * (T ℝ ((n + m : ℕ) : ℤ)).eval x) by ring,
        hx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hfun, intervalIntegral.integral_finsetSum hint_lhs]
    refine Finset.sum_congr rfl fun l _ ↦ intervalIntegral.integral_const_mul _ _
  have hB : ∫ x in (0 : ℝ)..1,
      (-1 : ℝ) ^ (n + m) * (x ^ (n + 1 - m) * (T ℝ ((n + m : ℕ) : ℤ)).eval x) =
      ((-1 : ℝ) ^ (n + m) / (2 * ((n : ℝ) + 1))) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (((n + m).choose (2 * k) : ℝ) / ((n.choose k : ℕ) : ℝ)) := by
    rw [intervalIntegral.integral_const_mul]
    have h := chebMoment_eq_choose_sum (n := n) (m := m) hm
    dsimp [chebMoment] at h
    have h2n : 2 * ((n : ℝ) + 1) ≠ 0 := by positivity
    have hmom : (∫ x in (0 : ℝ)..1, x ^ (n + 1 - m) * (T ℝ ((n + m : ℕ) : ℤ)).eval x) =
        (1 / (2 * ((n : ℝ) + 1))) *
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * (((n + m).choose (2 * k) : ℝ) / ((n.choose k : ℕ) : ℝ)) := by
      apply mul_left_cancel₀ h2n
      rw [show ((n + m : ℕ) : ℤ) = (n : ℤ) + (m : ℤ) by push_cast; ring] at ⊢
      rw [h]
      field_simp [h2n]
    rw [hmom]
    ring
  rw [hB] at hint_eq
  let F : ℕ → ℕ → ℝ := fun j l ↦
    (-2 : ℝ) ^ l / (((n + m + l : ℝ) * (n - m + j + 2 : ℤ))) *
      (((n + m + l).choose (n + m - l) : ℝ) * (l.choose j : ℝ))
  have hswap1 : ∑ l ∈ Finset.range (n + m + 1),
      (-2 : ℝ) ^ l * (((n + m : ℕ) : ℝ) / (((n + m : ℕ) : ℝ) + (l : ℝ))) *
        (((n + m + l).choose (n + m - l) : ℝ)) *
        ∫ x in (0 : ℝ)..1, x ^ (n + 1 - m) * (1 + x) ^ l =
      ((n : ℝ) + (m : ℝ)) *
        ∑ l ∈ Finset.range (n + m + 1), ∑ j ∈ Finset.range (l + 1), F j l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_pow_mul_one_add_pow (n + 1 - m) l, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcast : ((n + 1 - m + 1 + j : ℕ) : ℝ) = ((n - m + j + 2 : ℤ) : ℝ) := by
      have hm_z : ((n + 1 - m : ℕ) : ℤ) = (n : ℤ) + 1 - (m : ℤ) := Int.ofNat_sub hm
      have hz : ((n + 1 - m + 1 + j : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) + (j : ℤ) + 2 := by
        omega
      exact_mod_cast hz
    dsimp [F]
    rw [hcast]
    have h1 : (n : ℝ) + (m : ℝ) + (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : n + m + l ≠ 0)
    have h2 : (((n : ℤ) - (m : ℤ) + (j : ℤ) + 2) : ℝ) ≠ 0 := by
      exact_mod_cast (by omega : (n : ℤ) - (m : ℤ) + (j : ℤ) + 2 ≠ 0)
    push_cast
    field_simp [h1, h2]
  have hswap2 : ∑ l ∈ Finset.range (n + m + 1), ∑ j ∈ Finset.range (l + 1), F j l =
      ∑ j ∈ Finset.range (n + m + 1), ∑ k ∈ Finset.range (n + m - j + 1), F j (k + j) := by
    have h1 : ∀ l ∈ Finset.range (n + m + 1),
        ∑ j ∈ Finset.range (l + 1), F j l =
          ∑ j ∈ Finset.range (n + m + 1), (if j ≤ l then F j l else 0) := by
      intro l hl
      have hl_le : l + 1 ≤ n + m + 1 := by
        have := Finset.mem_range.mp hl
        omega
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun hj ↦ ⟨by omega, Nat.lt_succ_iff.mp hj⟩, fun ⟨_, hj⟩ ↦ Nat.lt_succ_iff.mpr hj⟩
    have h1' : ∑ l ∈ Finset.range (n + m + 1), ∑ j ∈ Finset.range (l + 1), F j l =
        ∑ l ∈ Finset.range (n + m + 1),
          ∑ j ∈ Finset.range (n + m + 1), (if j ≤ l then F j l else 0) :=
      Finset.sum_congr rfl fun l hl ↦ h1 l hl
    rw [h1', Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ n + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : ∑ l ∈ Finset.range (n + m + 1), (if j ≤ l then F j l else 0) =
        ∑ l ∈ Finset.Icc j (n + m), F j l := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext l
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hsub]
    have hIcc : Finset.Icc j (n + m) = (Finset.range (n + m - j + 1)).image (fun k ↦ k + j) := by
      ext l
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨l - j, by omega, by omega⟩, fun ⟨k, hk, hl⟩ ↦ by omega⟩
    rw [hIcc, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
  have hF_eq : ∑ j ∈ Finset.range (n + m + 1), ∑ k ∈ Finset.range (n + m - j + 1), F j (k + j) =
      ∑ j ∈ Finset.range (n + m + 1), ∑ k ∈ Finset.range (n + m - j + 1),
        (-2 : ℝ) ^ (k + j) / (((n + m + k + j : ℝ) * (n - m + j + 2 : ℤ))) *
          (((n + m + k + j).choose (n + m - k - j) : ℝ) * ((k + j).choose j : ℝ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [F]
    rw [show n + m - (k + j) = n + m - k - j by omega,
      show n + m + (k + j) = n + m + k + j by omega]
    push_cast
    ring
  rw [hswap1, hswap2, hF_eq] at hint_eq
  have hnm : (n : ℝ) + (m : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  apply mul_left_cancel₀ hnm
  have hr : ((n : ℝ) + (m : ℝ)) *
      (((-1 : ℝ) ^ (n + m) / (2 * ((n : ℝ) + 1) * ((n : ℝ) + (m : ℝ)))) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (((n + m).choose (2 * k) : ℝ) / ((n.choose k : ℕ) : ℝ))) =
      ((-1 : ℝ) ^ (n + m) / (2 * ((n : ℝ) + 1))) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (((n + m).choose (2 * k) : ℝ) / ((n.choose k : ℕ) : ℝ)) := by
    field_simp [hnm]
  exact hint_eq.symm.trans hr.symm

/-- Specialization of the double-sum combinatorial identity at `m = 0` for `1 ≤ n`. -/
theorem thm27_spec_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n - j + 1),
        (-2 : ℝ) ^ (k + j) / (((n + k + j : ℝ) * ((n + j + 2 : ℝ)))) *
          (((n + k + j).choose (n - k - j) : ℝ) * ((k + j).choose j : ℝ)) =
      ((-1 : ℝ) ^ n / (2 * (n : ℝ) * ((n : ℝ) + 1))) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * ((n.choose (2 * k) : ℝ) / ((n.choose k : ℕ) : ℝ)) := by
  have h := thm27_double_sum (n := n) (m := 0) (by omega) (by omega)
  simp only [add_zero, Nat.cast_zero, sub_zero] at h
  have hlhs : ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n - j + 1),
      (-2 : ℝ) ^ (k + j) / (((n + k + j : ℝ) * ((n + j + 2 : ℝ)))) *
        (((n + k + j).choose (n - k - j) : ℝ) * ((k + j).choose j : ℝ)) =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n - j + 1),
        (-2 : ℝ) ^ (k + j) / (((n + k + j : ℝ) * ((n + j + 2 : ℤ) : ℝ))) *
          (((n + k + j).choose (n - k - j) : ℝ) * ((k + j).choose j : ℝ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hz : (((n : ℤ) + (j : ℤ) + 2 : ℤ) : ℝ) = (n : ℝ) + (j : ℝ) + 2 := by push_cast; ring
    rw [hz]
  rw [hlhs, h]
  ring

/-- Specialization of the double-sum combinatorial identity at `m = n` for `1 ≤ n`. -/
theorem thm27_spec_n {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (2 * n + 1), ∑ k ∈ Finset.range (2 * n - j + 1),
        (-2 : ℝ) ^ (k + j) / (((2 * (n : ℝ) + (k : ℝ) + (j : ℝ)) * ((j : ℝ) + 2))) *
          (((2 * n + k + j).choose (2 * n - k - j) : ℝ) * ((k + j).choose j : ℝ)) =
      (1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (((2 * n).choose (2 * k) : ℝ) / ((n.choose k : ℕ) : ℝ)) := by
  have h := thm27_double_sum (n := n) (m := n) (by omega) (by omega)
  have hev : (-1 : ℝ) ^ (n + n) = 1 := by
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hev, show n + n = 2 * n by omega] at h
  have hlhs : ∑ j ∈ Finset.range (2 * n + 1), ∑ k ∈ Finset.range (2 * n - j + 1),
      (-2 : ℝ) ^ (k + j) / (((2 * (n : ℝ) + (k : ℝ) + (j : ℝ)) * ((j : ℝ) + 2))) *
        (((2 * n + k + j).choose (2 * n - k - j) : ℝ) * ((k + j).choose j : ℝ)) =
      ∑ j ∈ Finset.range (2 * n + 1), ∑ k ∈ Finset.range (2 * n - j + 1),
        (-2 : ℝ) ^ (k + j) / (((n + n + k + j : ℝ) * ((n : ℤ) - (n : ℤ) + (j : ℤ) + 2 : ℤ))) *
          (((2 * n + k + j).choose (2 * n - k - j) : ℝ) * ((k + j).choose j : ℝ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hz : (((n : ℤ) - (n : ℤ) + (j : ℤ) + 2 : ℤ) : ℝ) = (j : ℝ) + 2 := by push_cast; ring
    have hn2 : (n : ℝ) + (n : ℝ) + (k : ℝ) + (j : ℝ) = 2 * (n : ℝ) + (k : ℝ) + (j : ℝ) := by ring
    rw [hz, hn2]
  rw [hlhs, h]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn_ne, hn1_ne]
  ring

end Papers.arxiv_2308_04567

