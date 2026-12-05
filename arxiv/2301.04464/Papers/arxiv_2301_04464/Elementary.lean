module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vlad-Titus Spătaru, "Runs of Consecutive
   Integers Having the Same Number of Divisors", arXiv:2301.04464,
   https://arxiv.org/abs/2301.04464, DOI: https://doi.org/10.46787/pump.v6i0.3621. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Chebyshev
public import Papers.arxiv_2301_04464.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Elementary Bound for Runs of Consecutive Equal-Divisor Integers

This module formalizes Section 2 of Vlad-Titus Spătaru, "Runs of Consecutive Integers Having the
Same Number of Divisors", proving the elementary asymptotic bound
`log ℓ_N ≪ sqrt (log N * log (log N))` (`log_longestEqualDivisorsRun_le_sqrt_elementary` and
`log_longestEqualDivisorsRun_isBigO_sqrt_elementary`).

## Main declarations

- `two_pow_le_lcmUpto_succ`: elementary Chebyshev-type lower bound `2 ^ n ≤ lcm(1, ..., n + 1)`.
- `mertens_second_bound` and `mertens_second_explicit_error`: quantitative Mertens second sum
  error bound and logarithmic upper bound `∑_{p ≤ n} 1 / p ≤ C₁ * log (log n)`.
- `lcmUpto_log_dvd_of_equal_divisors`, `div_four_le_of_equal_divisors`: any run of `k ≥ 3`
  consecutive integers with equal divisor count `D` satisfies `lcmUpto (Nat.log 2 k) ∣ D` and
  `(k : ℝ) / 4 ≤ D`.
- `elemDivisorRunAux`, `elemDivisorRunAux_def`, `elemDivisorRunAux_eq`: the auxiliary function
  `f_N(k) = log (k / 4) / (C₂ * log (log N)) - C₁ * log (log k)`, its monotonicity on
  `[exp (C₁ * C₂ * log (log N)), ∞)`, and the elementary inequalities leading to `thm:1`.
- `log_longestEqualDivisorsRun_le_sqrt_elementary`,
  `log_longestEqualDivisorsRun_isBigO_sqrt_elementary`: elementary proof that
  `log ℓ_N ≪ sqrt (log N * log (log N))`.

## Source correspondence

`main.tex` (Section 2, ):
- : `two_pow_le_lcmUpto_succ`
- : `mertens_second_explicit_error`, `mertens_second_bound`
- `D ≥ k / 4`: `lcmUpto_log_dvd_of_equal_divisors`, `div_four_le_of_equal_divisors`
- : `cardDistinctFactors_prod_ge_elemDivisorRunAux`
- , : `log_ge_elemDivisorRunAux_mul_log`
- Monotonicity of `f_N` on `I_N`: `elemDivisorRunAux_monotoneOn`
-  and  (elementary proof):
  `log_longestEqualDivisorsRun_le_sqrt_elementary`,
  `log_longestEqualDivisorsRun_isBigO_sqrt_elementary`

## Formalization Notes

None.
-/

@[expose] public section

open Finset Filter
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace Papers.arxiv_2301_04464

/-! ### Preliminary Lemmas (`lem:1` and `lem:2`) -/

/-- For every positive integer `n`, `2 ^ n ≤ lcm(1, ..., n + 1)`. -/
theorem two_pow_le_lcmUpto_succ {n : ℕ} (hn : 1 ≤ n) : 2 ^ n ≤ Nat.lcmUpto (n + 1) := by
  by_cases hn6 : n ≤ 6
  · interval_cases n <;> decide
  · have hn7 : 7 ≤ n := by omega
    exact (Chebyshev.two_pow_le_lcmUpto hn7).trans
      (Nat.le_of_dvd (Nat.lcmUpto_pos (n + 1)) (Nat.lcmUpto_dvd_lcmUpto (Nat.le_succ n)))

/-- Explicit refined second Mertens bound for integers `n ≥ 2`:
`|∑_{p ≤ n} 1 / p - log (log n) - meisselMertensConstant| ≤ 15 / log n`. -/
theorem mertens_second_explicit_error {n : ℕ} (hn : 2 ≤ n) :
    |∑ p ∈ Nat.primesLE n, (1 : ℝ) / (p : ℝ) - Real.log (Real.log (n : ℝ)) -
        EulerProduct.meisselMertensConstant| ≤ 15 / Real.log (n : ℝ) := by
  have hreal : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hreal
  simpa [EulerProduct.mertensSecondSum_eq, Nat.floor_natCast] using h

/-- Mertens' second bound in big-O form: there exists `C₁ > 0` such that for all integers `n ≥ 3`,
`∑_{p ≤ n} 1 / p ≤ C₁ * log (log n)`. -/
theorem mertens_second_bound :
    ∃ C₁ > (0 : ℝ), ∀ n : ℕ, 3 ≤ n →
      ∑ p ∈ Nat.primesLE n, (1 : ℝ) / (p : ℝ) ≤ C₁ * Real.log (Real.log (n : ℝ)) := by
  have hlog3 : 0 < Real.log (Real.log (3 : ℝ)) := by
    have hexp1 : Real.exp 1 < (3 : ℝ) := by
      have hexp := Real.exp_one_lt_d9
      linarith
    have hlog_gt1 : 1 < Real.log (3 : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp1
    exact Real.log_pos hlog_gt1
  have hlog3_pos : 0 < Real.log (3 : ℝ) := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  let C₁ : ℝ := 1 + (|EulerProduct.meisselMertensConstant| + 15 / Real.log 3) /
    Real.log (Real.log 3)
  have hC₁_pos : 0 < C₁ := by
    have hnum : 0 ≤ |EulerProduct.meisselMertensConstant| + 15 / Real.log 3 := by positivity
    have hdiv : 0 ≤ (|EulerProduct.meisselMertensConstant| + 15 / Real.log 3) /
        Real.log (Real.log 3) := div_nonneg hnum hlog3.le
    linarith
  refine ⟨C₁, hC₁_pos, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := by omega
  have h3n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_ge : Real.log 3 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) h3n
  have hlogn_pos : 0 < Real.log (n : ℝ) := hlog3_pos.trans_le hlogn_ge
  have hlln_ge : Real.log (Real.log 3) ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log hlog3_pos hlogn_ge
  have herr := (abs_le.mp (mertens_second_explicit_error hn2)).2
  have hconst_le : |EulerProduct.meisselMertensConstant| + 15 / Real.log (n : ℝ) ≤
      |EulerProduct.meisselMertensConstant| + 15 / Real.log 3 := by
    gcongr
  have hdiv_le : (|EulerProduct.meisselMertensConstant| + 15 / Real.log 3) ≤
      ((|EulerProduct.meisselMertensConstant| + 15 / Real.log 3) / Real.log (Real.log 3)) *
        Real.log (Real.log (n : ℝ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog3]
    exact mul_le_mul_of_nonneg_left hlln_ge (by positivity)
  have hB : EulerProduct.meisselMertensConstant ≤ |EulerProduct.meisselMertensConstant| :=
    le_abs_self _
  calc ∑ p ∈ Nat.primesLE n, (1 : ℝ) / (p : ℝ)
      ≤ Real.log (Real.log (n : ℝ)) + EulerProduct.meisselMertensConstant +
          15 / Real.log (n : ℝ) := by linarith
    _ ≤ Real.log (Real.log (n : ℝ)) +
          (|EulerProduct.meisselMertensConstant| + 15 / Real.log 3) := by linarith
    _ ≤ Real.log (Real.log (n : ℝ)) +
          ((|EulerProduct.meisselMertensConstant| + 15 / Real.log 3) / Real.log (Real.log 3)) *
            Real.log (Real.log (n : ℝ)) := by linarith
    _ = C₁ * Real.log (Real.log (n : ℝ)) := by ring

/-! ### Lower Bound on Constant Divisor Count (`D ≥ k / 4`) -/

private lemma padicValNat_add_eq_of_mod_eq {n t i K : ℕ} (hiK : i < K)
    (hmod : (n + t) % 2 ^ K = 2 ^ i) : padicValNat 2 (n + t) = i := by
  have h2i_lt : 2 ^ i < 2 ^ K := Nat.pow_lt_pow_right (by omega) hiK
  have hpos : 0 < n + t := by
    by_contra! h0
    have hz : n + t = 0 := by omega
    rw [hz, Nat.zero_mod] at hmod
    have h2i_pos : 0 < 2 ^ i := by positivity
    omega
  have hdvd_i : 2 ^ i ∣ n + t := by
    rw [← Nat.mod_add_div (n + t) (2 ^ K), hmod]
    exact dvd_add dvd_rfl (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hiK.le) _)
  have hnot_dvd : ¬ 2 ^ (i + 1) ∣ n + t := by
    intro h
    have hmod_dvd : 2 ^ (i + 1) ∣ (n + t) % 2 ^ K := by
      have hd1 : 2 ^ (i + 1) ∣ 2 ^ K := Nat.pow_dvd_pow 2 hiK
      exact (Nat.dvd_mod_iff hd1).mpr h
    rw [hmod] at hmod_dvd
    have hle := Nat.le_of_dvd (by positivity) hmod_dvd
    have hlt : 2 ^ i < 2 ^ (i + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self i)
    omega
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_of_dvd_of_not_dvd hdvd_i hnot_dvd

/-- If `k ≥ 3` consecutive integers `n + 1, ..., n + k` all have `D` divisors, then
`lcmUpto (Nat.log 2 k) ∣ D`. -/
theorem lcmUpto_log_dvd_of_equal_divisors {n k D : ℕ} (hk : 3 ≤ k)
    (heq : ∀ i ∈ Finset.Icc 1 k, (n + i).divisors.card = D) :
    Nat.lcmUpto (Nat.log 2 k) ∣ D := by
  set K := Nat.log 2 k
  have hK1 : 1 ≤ K := Nat.log_pos (by omega) (by omega : 2 ≤ k)
  have hpowK : 2 ^ K ≤ k := Nat.pow_log_le_self 2 (by omega : k ≠ 0)
  refine Finset.lcm_dvd fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rcases hm with ⟨hm1, hmK⟩
  by_cases hm_eq : m = 1
  · subst hm_eq; exact one_dvd D
  · set i := m - 1
    have hi1 : 1 ≤ i := by omega
    have hiK : i < K := by omega
    have h2i_lt : 2 ^ i < 2 ^ K := Nat.pow_lt_pow_right (by omega) hiK
    have h2K_pos : 0 < 2 ^ K := by positivity
    let r : ℕ := (2 ^ K + 2 ^ i - (n + 1) % 2 ^ K) % 2 ^ K
    have hr_lt : r < 2 ^ K := Nat.mod_lt _ h2K_pos
    let t : ℕ := r + 1
    have ht_mem : t ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hmod_nt : (n + t) % 2 ^ K = 2 ^ i := by
      have hnt_eq : n + t = (n + 1) + r := by omega
      rw [hnt_eq, Nat.add_mod]
      have h1 : (n + 1) % 2 ^ K < 2 ^ K := Nat.mod_lt _ h2K_pos
      rw [Nat.mod_eq_of_lt hr_lt]
      by_cases hle : 2 ^ K + 2 ^ i - (n + 1) % 2 ^ K < 2 ^ K
      · have hmod_r : r = 2 ^ K + 2 ^ i - (n + 1) % 2 ^ K := Nat.mod_eq_of_lt hle
        rw [hmod_r]
        have h_sub_le : (n + 1) % 2 ^ K ≤ 2 ^ K + 2 ^ i := h1.le.trans (Nat.le_add_right _ _)
        rw [Nat.add_sub_cancel' h_sub_le, Nat.add_mod_left, Nat.mod_eq_of_lt h2i_lt]
      · have hge : (n + 1) % 2 ^ K ≤ 2 ^ i := by
          by_contra! hgt
          have : 2 ^ K + 2 ^ i - (n + 1) % 2 ^ K < 2 ^ K := by
            have h1lt : (n + 1) % 2 ^ K ≤ 2 ^ K := h1.le
            omega
          exact hle this
        have hsub : 2 ^ K + 2 ^ i - (n + 1) % 2 ^ K =
            2 ^ K + (2 ^ i - (n + 1) % 2 ^ K) := by omega
        have hmod_r : r = 2 ^ i - (n + 1) % 2 ^ K := by
          rw [show r = (2 ^ K + 2 ^ i - (n + 1) % 2 ^ K) % 2 ^ K from rfl, hsub,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod_r, Nat.add_sub_cancel' hge, Nat.mod_eq_of_lt h2i_lt]
    have hval : padicValNat 2 (n + t) = i := padicValNat_add_eq_of_mod_eq hiK hmod_nt
    have hnt_ne : n + t ≠ 0 := by omega
    have hcard : D = (n + t).divisors.card := (heq t ht_mem).symm
    rw [hcard, Nat.card_divisors hnt_ne]
    have h2_mem : 2 ∈ (n + t).primeFactors := by
      refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hnt_ne⟩
      have hd : 2 ^ i ∣ n + t := by
        rw [← Nat.mod_add_div (n + t) (2 ^ K), hmod_nt]
        exact dvd_add dvd_rfl (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hiK.le) _)
      exact dvd_trans (dvd_pow_self 2 (by omega)) hd
    have hfac2 : (n + t).factorization 2 + 1 = m := by
      have hfac_eq : (n + t).factorization 2 = padicValNat 2 (n + t) := by
        refine le_antisymm ?_ ?_
        · rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity Nat.prime_two.ne_one hnt_ne]
          exact (Nat.prime_two.pow_dvd_iff_le_factorization hnt_ne).mpr le_rfl
        · rw [← Nat.prime_two.pow_dvd_iff_le_factorization hnt_ne, Nat.padicValNat_def]
          exact pow_multiplicity_dvd 2 (n + t)
      rw [hfac_eq, hval]
      omega
    rw [← hfac2]
    exact Finset.dvd_prod_of_mem (fun p ↦ (n + t).factorization p + 1) h2_mem

/-- If `k ≥ 3` consecutive positive integers `n + 1, ..., n + k` all have `D` divisors, then
`(k : ℝ) / 4 ≤ D`. -/
theorem div_four_le_of_equal_divisors {n k D : ℕ} (hk : 3 ≤ k)
    (heq : ∀ i ∈ Finset.Icc 1 k, (n + i).divisors.card = D) :
    (k : ℝ) / 4 ≤ (D : ℝ) := by
  set K := Nat.log 2 k
  have hK1 : 1 ≤ K := Nat.log_pos (by omega) (by omega : 2 ≤ k)
  have hD_pos : 0 < D := by
    rw [← heq 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
    exact Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hdvd : Nat.lcmUpto K ∣ D := lcmUpto_log_dvd_of_equal_divisors hk heq
  have h2K_le_D : 2 ^ (K - 1) ≤ D := by
    by_cases hK2 : K = 1
    · rw [hK2]; simp only [tsub_self, pow_zero]; exact hD_pos
    · have hK1_ge : 1 ≤ K - 1 := by omega
      have h1 := two_pow_le_lcmUpto_succ hK1_ge
      rw [Nat.sub_add_cancel hK1] at h1
      exact h1.trans (Nat.le_of_dvd hD_pos hdvd)
  have hk_lt : k < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by omega) k
  have hk_le : k ≤ 4 * 2 ^ (K - 1) := by
    have hpow : 2 ^ (K + 1) = 4 * 2 ^ (K - 1) := by
      have : K + 1 = 2 + (K - 1) := by omega
      rw [this, pow_add]
      ring
    omega
  have hk_le_D : k ≤ 4 * D := hk_le.trans (Nat.mul_le_mul_left 4 h2K_le_D)
  have hk_real : (k : ℝ) ≤ 4 * (D : ℝ) := by exact_mod_cast hk_le_D
  linarith

/-! ### Auxiliary Function `f_N(k)` and Core Elementary Estimates (`eq:1`–`eq:4`) -/

/-- Auxiliary function `f_N(k) = log (k / 4) / (C₂ * log (log N)) - C₁ * log (log k)`
controlling the distinct-prime-factor lower bound in the elementary divisor-run estimate. -/
noncomputable def elemDivisorRunAux (C₁ C₂ : ℝ) (N : ℕ) (k : ℝ) : ℝ :=
  Real.log (k / 4) / (C₂ * Real.log (Real.log (N : ℝ))) - C₁ * Real.log (Real.log k)

/-- Defining equation for `elemDivisorRunAux`. -/
lemma elemDivisorRunAux_def (C₁ C₂ : ℝ) (N : ℕ) (k : ℝ) :
    elemDivisorRunAux C₁ C₂ N k =
      Real.log (k / 4) / (C₂ * Real.log (Real.log (N : ℝ))) - C₁ * Real.log (Real.log k) := rfl

/-- Evaluation equation for `elemDivisorRunAux`. -/
@[simp, grind =] lemma elemDivisorRunAux_eq (C₁ C₂ : ℝ) (N : ℕ) (k : ℝ) :
    elemDivisorRunAux C₁ C₂ N k =
      Real.log (k / 4) / (C₂ * Real.log (Real.log (N : ℝ))) - C₁ * Real.log (Real.log k) := rfl

private lemma log_logb_two_add_one_le :
    ∃ C₂ > (0 : ℝ), ∀ N : ℕ, 4 ≤ N →
      Real.log (Real.log (N : ℝ) / Real.log 2 + 1) ≤ C₂ * Real.log (Real.log (N : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hll4 : 0 < Real.log (Real.log (4 : ℝ)) := by
    have hexp1 : Real.exp 1 < (4 : ℝ) := by
      have hexp := Real.exp_one_lt_d9
      linarith
    have hgt1 : 1 < Real.log (4 : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp1
    exact Real.log_pos hgt1
  let K : ℝ := 1 / Real.log 2 + 1 / Real.log (4 : ℝ)
  have hK_pos : 0 < K := by positivity
  let C₂ : ℝ := 1 + |Real.log K| / Real.log (Real.log (4 : ℝ))
  have hC₂_pos : 0 < C₂ := by
    have : 0 ≤ |Real.log K| / Real.log (Real.log (4 : ℝ)) := by positivity
    linarith
  refine ⟨C₂, hC₂_pos, fun N hN ↦ ?_⟩
  have h4N : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN_ge : Real.log (4 : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) h4N
  have hlogN_pos : 0 < Real.log (N : ℝ) := hlog4.trans_le hlogN_ge
  have hllN_ge : Real.log (Real.log (4 : ℝ)) ≤ Real.log (Real.log (N : ℝ)) :=
    Real.log_le_log hlog4 hlogN_ge
  have hinner : Real.log (N : ℝ) / Real.log 2 + 1 ≤ K * Real.log (N : ℝ) := by
    calc Real.log (N : ℝ) / Real.log 2 + 1
        = (1 / Real.log 2) * Real.log (N : ℝ) + 1 := by ring
      _ ≤ (1 / Real.log 2) * Real.log (N : ℝ) + (1 / Real.log (4 : ℝ)) * Real.log (N : ℝ) := by
          gcongr
          rw [one_div_mul_eq_div, one_le_div hlog4]
          exact hlogN_ge
      _ = K * Real.log (N : ℝ) := by simp only [K]; ring
  have hpos_inner : 0 < Real.log (N : ℝ) / Real.log 2 + 1 := by
    have : 0 ≤ Real.log (N : ℝ) / Real.log 2 := div_nonneg hlogN_pos.le hlog2.le
    linarith
  have hlog_step : Real.log (Real.log (N : ℝ) / Real.log 2 + 1) ≤
      Real.log K + Real.log (Real.log (N : ℝ)) := by
    calc Real.log (Real.log (N : ℝ) / Real.log 2 + 1)
        ≤ Real.log (K * Real.log (N : ℝ)) := Real.log_le_log hpos_inner hinner
      _ = Real.log K + Real.log (Real.log (N : ℝ)) := Real.log_mul hK_pos.ne' hlogN_pos.ne'
  have habs : Real.log K ≤ (|Real.log K| / Real.log (Real.log (4 : ℝ))) *
      Real.log (Real.log (N : ℝ)) := by
    have h1 : Real.log K ≤ |Real.log K| := le_abs_self _
    have h2 : |Real.log K| ≤ (|Real.log K| / Real.log (Real.log (4 : ℝ))) *
        Real.log (Real.log (N : ℝ)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hll4]
      exact mul_le_mul_of_nonneg_left hllN_ge (abs_nonneg _)
    linarith
  calc Real.log (Real.log (N : ℝ) / Real.log 2 + 1)
      ≤ Real.log K + Real.log (Real.log (N : ℝ)) := hlog_step
    _ ≤ (|Real.log K| / Real.log (Real.log (4 : ℝ))) * Real.log (Real.log (N : ℝ)) +
          Real.log (Real.log (N : ℝ)) := by linarith
    _ = C₂ * Real.log (Real.log (N : ℝ)) := by ring

private lemma cardDistinctFactors_ge_div_log_of_le {m N D : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (hN2 : 2 ≤ N) (hD : m.divisors.card = D) :
    Real.log (D : ℝ) / Real.log (Real.log (N : ℝ) / Real.log 2 + 1) ≤ (ω m : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_ge1 : 1 ≤ Real.log (N : ℝ) / Real.log 2 := by
    rw [one_le_div hlog2]
    exact Real.log_le_log (by norm_num) hN_ge2
  have hbase_gt1 : 1 < Real.log (N : ℝ) / Real.log 2 + 1 := by linarith
  have hlog_base_pos : 0 < Real.log (Real.log (N : ℝ) / Real.log 2 + 1) := Real.log_pos hbase_gt1
  have hfac_le : ∀ p ∈ m.primeFactors,
      ((m.factorization p + 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 + 1 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hlogp : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp2
    have hpow_le : p ^ (m.factorization p) ≤ N :=
      (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)).trans hmN
    have hpow_real : (p : ℝ) ^ (m.factorization p) ≤ (N : ℝ) := by exact_mod_cast hpow_le
    have hfac_mul : ((m.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow_real
    have hfac_le_logb : ((m.factorization p : ℕ) : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      calc ((m.factorization p : ℕ) : ℝ) * Real.log 2
          ≤ ((m.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_left hlogp (Nat.cast_nonneg _)
        _ ≤ Real.log (N : ℝ) := hfac_mul
    push_cast
    linarith
  have hD_le : (D : ℝ) ≤ (Real.log (N : ℝ) / Real.log 2 + 1) ^ ω m := by
    rw [← hD, Nat.card_divisors hm0, ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
      Nat.cast_prod]
    calc ∏ p ∈ m.primeFactors, ((m.factorization p + 1 : ℕ) : ℝ)
        ≤ ∏ _ ∈ m.primeFactors, (Real.log (N : ℝ) / Real.log 2 + 1) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfac_le
      _ = (Real.log (N : ℝ) / Real.log 2 + 1) ^ m.primeFactors.card := by simp
  have hD_pos : 0 < (D : ℝ) := by
    rw [← hD]
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm0⟩
  have hlogD : Real.log (D : ℝ) ≤ (ω m : ℝ) * Real.log (Real.log (N : ℝ) / Real.log 2 + 1) := by
    calc Real.log (D : ℝ)
        ≤ Real.log ((Real.log (N : ℝ) / Real.log 2 + 1) ^ ω m) := Real.log_le_log hD_pos hD_le
      _ = (ω m : ℝ) * Real.log (Real.log (N : ℝ) / Real.log 2 + 1) := by rw [Real.log_pow]
  rwa [div_le_iff₀ hlog_base_pos]

/-- Lower bound on the distinct prime factors of `∏_{i=1}^k (n + i)`: if `k ≥ 4`, `N ≥ 4`, and
`n + 1, ..., n + k ≤ N` all have the same number of divisors, then
`ω ((n + 1)⋯(n + k)) ≥ k * elemDivisorRunAux C₁ C₂ N k` for Mertens constant `C₁` and
double-logarithmic constant `C₂`. -/
theorem cardDistinctFactors_prod_ge_elemDivisorRunAux {C₁ C₂ : ℝ}
    (hMert : ∀ m : ℕ, 3 ≤ m →
      ∑ p ∈ Nat.primesLE m, (1 : ℝ) / (p : ℝ) ≤ C₁ * Real.log (Real.log m))
    (hLog : ∀ M : ℕ, 4 ≤ M →
      Real.log (Real.log (M : ℝ) / Real.log 2 + 1) ≤ C₂ * Real.log (Real.log (M : ℝ)))
    {n k N : ℕ} (hk : 4 ≤ k) (hN : 4 ≤ N)
    (hle : ∀ i ∈ Finset.Icc 1 k, n + i ≤ N)
    (heq : ∀ i ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 k,
      (n + i).divisors.card = (n + j).divisors.card) :
    (k : ℝ) * elemDivisorRunAux C₁ C₂ N k ≤
      (ω (∏ i ∈ Finset.Icc 1 k, (n + i)) : ℝ) := by
  set D := (n + 1).divisors.card
  have heqD : ∀ i ∈ Finset.Icc 1 k, (n + i).divisors.card = D := fun i hi ↦
    heq i hi 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hD_ge : (k : ℝ) / 4 ≤ (D : ℝ) := div_four_le_of_equal_divisors (by omega) heqD
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk4_pos : 0 < (k : ℝ) / 4 := by linarith
  have hk4_ge1 : 1 ≤ (k : ℝ) / 4 := by linarith
  have hlog_k4_nonneg : 0 ≤ Real.log ((k : ℝ) / 4) := Real.log_nonneg hk4_ge1
  have hlogD_ge : Real.log ((k : ℝ) / 4) ≤ Real.log (D : ℝ) :=
    Real.log_le_log hk4_pos hD_ge
  have hD_nonneg : 0 ≤ Real.log (D : ℝ) := hlog_k4_nonneg.trans hlogD_ge
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    have hexp1 : Real.exp 1 < (N : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp1
  have hllN_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN_gt1
  have hlogb_ge : 1 < Real.log (N : ℝ) / Real.log 2 + 1 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : 1 ≤ Real.log (N : ℝ) / Real.log 2 := by
      rw [one_le_div hlog2]
      exact Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlog_base_pos : 0 < Real.log (Real.log (N : ℝ) / Real.log 2 + 1) := Real.log_pos hlogb_ge
  have hω_each : ∀ i ∈ Finset.Icc 1 k,
      Real.log ((k : ℝ) / 4) / (C₂ * Real.log (Real.log (N : ℝ))) ≤ (ω (n + i) : ℝ) := by
    intro i hi
    have hi_le : n + i ≤ N := hle i hi
    have hi1 : 1 ≤ n + i := by rw [Finset.mem_Icc] at hi; omega
    have h1 := cardDistinctFactors_ge_div_log_of_le hi1 hi_le (by omega) (heqD i hi)
    have h2 : Real.log ((k : ℝ) / 4) / (C₂ * Real.log (Real.log (N : ℝ))) ≤
        Real.log (D : ℝ) / Real.log (Real.log (N : ℝ) / Real.log 2 + 1) :=
      div_le_div₀ hD_nonneg hlogD_ge hlog_base_pos (hLog N hN)
    exact h2.trans h1
  have hsum_ω : (k : ℝ) * (Real.log ((k : ℝ) / 4) / (C₂ * Real.log (Real.log (N : ℝ)))) ≤
      ((∑ i ∈ Finset.Icc 1 k, ω (n + i) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    calc (k : ℝ) * (Real.log ((k : ℝ) / 4) / (C₂ * Real.log (Real.log (N : ℝ))))
        = ∑ _ ∈ Finset.Icc 1 k,
            (Real.log ((k : ℝ) / 4) / (C₂ * Real.log (Real.log (N : ℝ)))) := by
          simp [Finset.sum_const, Nat.card_Icc]
      _ ≤ ∑ i ∈ Finset.Icc 1 k, (ω (n + i) : ℝ) := Finset.sum_le_sum hω_each
  have hmert_k : ∑ p ∈ Nat.primesLE k, (k : ℝ) / (p : ℝ) ≤
      (k : ℝ) * (C₁ * Real.log (Real.log (k : ℝ))) := by
    calc ∑ p ∈ Nat.primesLE k, (k : ℝ) / (p : ℝ)
        = (k : ℝ) * ∑ p ∈ Nat.primesLE k, (1 : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (k : ℝ) * (C₁ * Real.log (Real.log (k : ℝ))) :=
          mul_le_mul_of_nonneg_left (hMert k (by omega)) (Nat.cast_nonneg k)
  have hprod := cardDistinctFactors_prod_Icc_ge n k
  rw [elemDivisorRunAux_eq]
  linarith

private lemma nat_ge_factorial_of_cardDistinctFactors_ge {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ ω a) :
    Nat.factorial b ≤ a := by
  have hcard : b ≤ a.primeFactors.card := by
    rwa [← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard
  have hprod_s : ∏ p ∈ s, p ∣ a := by
    exact (Finset.prod_dvd_prod_of_subset _ _ id hs_sub).trans (Nat.prod_primeFactors_dvd a)
  have hb_le_prod : Nat.factorial b ≤ ∏ p ∈ s, p := by
    have hprimes : ∀ p ∈ s, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hs_sub hp)
    have hlt_pow : ∀ m : ℕ, ∀ t : Finset ℕ, t.card = m → (∀ p ∈ t, p.Prime) →
        Nat.factorial m ≤ ∏ p ∈ t, p := by
      intro m
      induction m with
      | zero =>
        intro t ht _
        rw [Finset.card_eq_zero.mp ht]
        simp
      | succ m ih =>
        intro t ht htp
        have ht_ne : t.Nonempty := Finset.card_pos.mp (by rw [ht]; omega)
        set q := t.max' ht_ne
        have hq_mem : q ∈ t := Finset.max'_mem t ht_ne
        have hcard_erase : (t.erase q).card = m := by
          rw [Finset.card_erase_of_mem hq_mem, ht, Nat.add_sub_cancel]
        have hih := ih (t.erase q) hcard_erase fun p hp ↦ htp p (Finset.mem_of_mem_erase hp)
        have hq_ge : m + 1 ≤ q := by
          have himg : t ⊆ Finset.Icc 2 q := fun x hx ↦
            Finset.mem_Icc.mpr ⟨(htp x hx).two_le, t.le_max' x hx⟩
          have hcard_le := Finset.card_le_card himg
          rw [ht, Nat.card_Icc] at hcard_le
          omega
        calc Nat.factorial (m + 1) = (m + 1) * Nat.factorial m := Nat.factorial_succ m
          _ ≤ q * ∏ p ∈ t.erase q, p := Nat.mul_le_mul hq_ge hih
          _ = ∏ p ∈ t, p := Finset.mul_prod_erase t id hq_mem
    exact hlt_pow b s hs_card hprimes
  exact hb_le_prod.trans (Nat.le_of_dvd (by omega) hprod_s)

private lemma mul_log_sub_mono : MonotoneOn (fun t : ℝ ↦ t * Real.log t - t) (Set.Ici 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1) ?_ (f' := fun t ↦ Real.log t) ?_ ?_
  · refine (Continuous.continuousOn (by fun_prop)).sub continuousOn_id
  · intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := zero_lt_one.trans hx
    exact ((Real.hasDerivAt_mul_log hx_pos.ne').sub (hasDerivAt_id x)).congr_deriv
      (by ring) |>.hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact Real.log_nonneg hx.le

/-- Stirling-type lower bound on `log N`: if `1 ≤ k`, `1 ≤ k * y`, `n + 1, ..., n + k ≤ N`, and
`ω ((n + 1)⋯(n + k)) ≥ k * y`, then `log N ≥ y * log (k * y) - y`. -/
theorem log_ge_elemDivisorRunAux_mul_log {n k N : ℕ} {y : ℝ} (hk : 1 ≤ k)
    (hky : 1 ≤ (k : ℝ) * y) (hle : ∀ i ∈ Finset.Icc 1 k, n + i ≤ N)
    (hω : (k : ℝ) * y ≤ (ω (∏ i ∈ Finset.Icc 1 k, (n + i)) : ℝ)) :
    y * Real.log ((k : ℝ) * y) - y ≤ Real.log (N : ℝ) := by
  set P := ∏ i ∈ Finset.Icc 1 k, (n + i)
  have hP_pos : 1 ≤ P :=
    Finset.one_le_prod fun i hi ↦ by rw [Finset.mem_Icc] at hi; omega
  have hP_le : P ≤ N ^ k := by
    calc P = ∏ i ∈ Finset.Icc 1 k, (n + i) := rfl
      _ ≤ ∏ _ ∈ Finset.Icc 1 k, N := Finset.prod_le_prod fun i hi ↦ hle i hi
      _ = N ^ k := by simp [Nat.card_Icc]
  let b : ℕ := ⌈(k : ℝ) * y⌉₊
  have hb_pos : 1 ≤ b := Nat.ceil_pos.mpr (by linarith)
  have hb_le_ω : b ≤ ω P := Nat.ceil_le.mpr hω
  have hfac_le_P : Nat.factorial b ≤ P := nat_ge_factorial_of_cardDistinctFactors_ge hP_pos hb_le_ω
  have hfac_le_Nk : ((Nat.factorial b : ℕ) : ℝ) ≤ (N : ℝ) ^ k := by
    exact_mod_cast hfac_le_P.trans hP_le
  have hN_pos : 0 < (N : ℝ) := by
    have h1 : 1 ≤ n + 1 := by omega
    exact_mod_cast (h1.trans (hle 1 (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlog_fac_le : Real.log ((Nat.factorial b : ℕ) : ℝ) ≤ (k : ℝ) * Real.log (N : ℝ) := by
    calc Real.log ((Nat.factorial b : ℕ) : ℝ)
        ≤ Real.log ((N : ℝ) ^ k) :=
          Real.log_le_log (by exact_mod_cast Nat.factorial_pos b) hfac_le_Nk
      _ = (k : ℝ) * Real.log (N : ℝ) := Real.log_pow (N : ℝ) k
  have hstirling : (k : ℝ) * y * Real.log ((k : ℝ) * y) - (k : ℝ) * y ≤
      Real.log ((Nat.factorial b : ℕ) : ℝ) := by
    have hb_ge : (k : ℝ) * y ≤ (b : ℝ) := Nat.le_ceil _
    have hb_ne : b ≠ 0 := by omega
    have hstir := Stirling.le_log_factorial_stirling hb_ne
    have hlogb : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast hb_pos)
    have hlog2pi : 0 ≤ Real.log (2 * Real.pi) :=
      Real.log_nonneg (by linarith [Real.two_le_pi])
    have hst1 : (b : ℝ) * Real.log (b : ℝ) - (b : ℝ) ≤
        Real.log ((Nat.factorial b : ℕ) : ℝ) := by linarith
    have hmono := mul_log_sub_mono hky (hky.trans hb_ge) hb_ge
    exact hmono.trans hst1
  have hk_mul : (k : ℝ) * (y * Real.log ((k : ℝ) * y) - y) ≤ (k : ℝ) * Real.log (N : ℝ) := by
    calc (k : ℝ) * (y * Real.log ((k : ℝ) * y) - y)
        = (k : ℝ) * y * Real.log ((k : ℝ) * y) - (k : ℝ) * y := by ring
      _ ≤ Real.log ((Nat.factorial b : ℕ) : ℝ) := hstirling
      _ ≤ (k : ℝ) * Real.log (N : ℝ) := hlog_fac_le
  exact (mul_le_mul_iff_right₀ hk_pos).mp hk_mul

/-! ### Monotonicity of `f_N` on `I_N` and Contradiction Finishing `thm:1` -/

/-- Monotonicity of `f_N` on `I_N = [exp (C₁ * C₂ * log (log N)), ∞)` when `N ≥ 4`, `0 < C₁`,
and `0 < C₂`. -/
theorem elemDivisorRunAux_monotoneOn {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    {N : ℕ} (hN : 4 ≤ N) :
    MonotoneOn (elemDivisorRunAux C₁ C₂ N)
      (Set.Ici (Real.exp (C₁ * C₂ * Real.log (Real.log (N : ℝ))))) := by
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    have hexp1 : Real.exp 1 < (N : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp1
  have hllN_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN_gt1
  set A : ℝ := C₁ * C₂ * Real.log (Real.log (N : ℝ))
  have hA_pos : 0 < A := by positivity
  have hexpA_gt1 : 1 < Real.exp A := Real.one_lt_exp_iff.mpr hA_pos
  have hcont : ContinuousOn (elemDivisorRunAux C₁ C₂ N) (Set.Ici (Real.exp A)) := by
    refine ContinuousOn.sub ?_ ?_
    · refine (Real.continuousOn_log.comp (continuousOn_id.div_const 4) fun x hx ↦ ?_).div_const _
      have hx1 : 1 < x := hexpA_gt1.trans_le hx
      have hx0 : 0 < x := zero_lt_one.trans hx1
      change x / 4 ≠ 0
      positivity
    · refine continuousOn_const.mul (Real.continuousOn_log.comp
        (Real.continuousOn_log.mono fun x hx ↦ (zero_lt_one.trans (hexpA_gt1.trans_le hx)).ne')
        fun x hx ↦ (Real.log_pos (hexpA_gt1.trans_le hx)).ne')
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (Real.exp A)) hcont
    (f' := fun x ↦ x⁻¹ / (C₂ * Real.log (Real.log (N : ℝ))) - C₁ * ((Real.log x)⁻¹ * x⁻¹))
    ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    have hx1 : 1 < x := hexpA_gt1.trans hx
    have hx_pos : 0 < x := zero_lt_one.trans hx1
    have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (t / 4) / (C₂ * Real.log (Real.log (N : ℝ))))
        ((x⁻¹) / (C₂ * Real.log (Real.log (N : ℝ)))) x := by
      have hdiv : HasDerivAt (fun t : ℝ ↦ t / 4) (1 / 4 : ℝ) x :=
        (hasDerivAt_id x).div_const 4
      have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t / 4)) ((1 / 4) / (x / 4)) x :=
        hdiv.log (by positivity)
      refine (hlog.div_const (C₂ * Real.log (Real.log (N : ℝ)))).congr_deriv ?_
      have hxne : x ≠ 0 := hx_pos.ne'
      field_simp
    have hd2 : HasDerivAt (fun t : ℝ ↦ C₁ * Real.log (Real.log t))
        (C₁ * ((Real.log x)⁻¹ * x⁻¹)) x := by
      refine ((Real.hasDerivAt_log hx_pos.ne').log hlogx_pos.ne').const_mul C₁ |>.congr_deriv ?_
      ring
    exact (hd1.sub hd2).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx1 : 1 < x := hexpA_gt1.trans hx
    have hx_pos : 0 < x := zero_lt_one.trans hx1
    have hlogx_ge : A ≤ Real.log x := by
      rw [← Real.log_exp A]
      exact Real.log_le_log (Real.exp_pos A) hx.le
    have hlogx_pos : 0 < Real.log x := hA_pos.trans_le hlogx_ge
    have hC₂llN_pos : 0 < C₂ * Real.log (Real.log (N : ℝ)) := mul_pos hC₂ hllN_pos
    have h1 : C₁ * (Real.log x)⁻¹ ≤ 1 / (C₂ * Real.log (Real.log (N : ℝ))) := by
      have hinv : (Real.log x)⁻¹ ≤ A⁻¹ := inv_anti₀ hA_pos hlogx_ge
      calc C₁ * (Real.log x)⁻¹
          ≤ C₁ * A⁻¹ := mul_le_mul_of_nonneg_left hinv hC₁.le
        _ = 1 / (C₂ * Real.log (Real.log (N : ℝ))) := by
            simp only [A]
            have hC₁ne : C₁ ≠ 0 := hC₁.ne'
            have hC₂ne : C₂ ≠ 0 := hC₂.ne'
            have hllne : Real.log (Real.log (N : ℝ)) ≠ 0 := hllN_pos.ne'
            field_simp
    have h2 : 0 ≤ x⁻¹ * (1 / (C₂ * Real.log (Real.log (N : ℝ))) - C₁ * (Real.log x)⁻¹) :=
      mul_nonneg (inv_nonneg.mpr hx_pos.le) (sub_nonneg.mpr h1)
    linarith [show x⁻¹ / (C₂ * Real.log (Real.log (N : ℝ))) - C₁ * ((Real.log x)⁻¹ * x⁻¹) =
      x⁻¹ * (1 / (C₂ * Real.log (Real.log (N : ℝ))) - C₁ * (Real.log x)⁻¹) by ring]

private lemma isLittleO_rpow_rpow_atTop {a b : ℝ} (hab : a < b) :
    (fun x : ℝ ↦ x ^ a) =o[atTop] fun x : ℝ ↦ x ^ b := by
  refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx h0
    exact absurd h0 (Real.rpow_pos_of_pos hx b).ne'
  · have hsub : (fun x : ℝ ↦ x ^ a / x ^ b) =ᶠ[atTop] fun x ↦ x ^ (a - b) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      exact (Real.rpow_sub hx a b).symm
    rw [Filter.tendsto_congr' hsub]
    have hneg : a - b < 0 := sub_neg.mpr hab
    simpa [neg_sub] using tendsto_rpow_neg_atTop (neg_pos.mpr hneg)

/-- Elementary upper bound for `log (longestEqualDivisorsRun N)`: there exist `C > 0` and
`N₀ ≥ 4` such that `log (longestEqualDivisorsRun N) ≤ C * sqrt (log N * log (log N))` for all
`N ≥ N₀`. -/
theorem log_longestEqualDivisorsRun_le_sqrt_elementary :
    ∃ C > (0 : ℝ), ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀,
      Real.log (longestEqualDivisorsRun N : ℝ) ≤
        C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := by
  obtain ⟨C₁, hC₁, hMert⟩ := mertens_second_bound
  obtain ⟨C₂, hC₂, hLog⟩ := log_logb_two_add_one_le
  let C : ℝ := max (Real.sqrt C₂) (C₁ * C₂) + 1
  have hC_pos : 0 < C := by positivity
  have hC_gt_sqrt : Real.sqrt C₂ < C := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hC_gt_prod : C₁ * C₂ < C := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hC_sq_gt : 1 < C ^ 2 / C₂ := by
    have hsq : C₂ < C ^ 2 := by
      have := Real.sq_sqrt hC₂.le
      nlinarith [Real.sqrt_nonneg C₂]
    exact (one_lt_div hC₂).mpr hsq
  have hdelta_pos : 0 < C ^ 2 / C₂ - 1 := sub_pos.mpr hC_sq_gt
  have htend_N : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htend_logN : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp htend_N
  have htend_llN : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp htend_logN
  have htend_prod_sqrt :
      Tendsto (fun N : ℕ ↦ Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))))
        atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_
    rw [Filter.tendsto_atTop_atTop] at htend_logN htend_llN
    obtain ⟨N₁, hN₁⟩ := htend_logN (max B 1)
    obtain ⟨N₂, hN₂⟩ := htend_llN (max B 1)
    refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
    have h1 := hN₁ N ((le_max_left _ _).trans hN)
    have h2 := hN₂ N ((le_max_right _ _).trans hN)
    have hB1 : B ≤ max B 1 := le_max_left B 1
    have h0 : 0 ≤ max B 1 := le_trans (by norm_num) (le_max_right B 1)
    have hsq : max B 1 ^ 2 ≤ Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by nlinarith
    exact hB1.trans (Real.le_sqrt_of_sq_le hsq)
  have hlogN_ge_pow : ∀ᶠ N : ℕ in atTop,
      Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) ^ ((1 : ℝ) / 4) := by
    filter_upwards [htend_logN.eventually_ge_atTop ((8 : ℝ) ^ (8 : ℕ))] with N hlogN
    have hx_nonneg : 0 ≤ Real.log (N : ℝ) := le_trans (by norm_num) hlogN
    have hx_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by norm_num) hlogN
    have h1 : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) ^ ((1 : ℝ) / 8) / (1 / 8 : ℝ) :=
      Real.log_le_rpow_div hx_nonneg (by norm_num)
    have h8_le : (8 : ℝ) ≤ Real.log (N : ℝ) ^ ((1 : ℝ) / 8) := by
      calc (8 : ℝ) = ((8 : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ Real.log (N : ℝ) ^ ((1 : ℝ) / 8) :=
            Real.rpow_le_rpow (by norm_num) hlogN (by norm_num)
    have hsq_eq : Real.log (N : ℝ) ^ ((1 : ℝ) / 8) * Real.log (N : ℝ) ^ ((1 : ℝ) / 8) =
        Real.log (N : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hx_pos]
      norm_num
    nlinarith [show Real.log (N : ℝ) ^ ((1 : ℝ) / 8) / (1 / 8 : ℝ) =
      8 * Real.log (N : ℝ) ^ ((1 : ℝ) / 8) by ring,
      show 0 ≤ Real.log (N : ℝ) ^ ((1 : ℝ) / 8) by positivity]
  have ho8_pow : ∀ᶠ N : ℕ in atTop,
      Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) ^ ((1 : ℝ) / 8) := by
    filter_upwards [htend_logN.eventually_ge_atTop ((16 : ℝ) ^ (16 : ℕ))] with N hlogN
    have hx_nonneg : 0 ≤ Real.log (N : ℝ) := le_trans (by norm_num) hlogN
    have hx_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by norm_num) hlogN
    have h1 : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) ^ ((1 : ℝ) / 16) / (1 / 16 : ℝ) :=
      Real.log_le_rpow_div hx_nonneg (by norm_num)
    have h16_le : (16 : ℝ) ≤ Real.log (N : ℝ) ^ ((1 : ℝ) / 16) := by
      calc (16 : ℝ) = ((16 : ℝ) ^ (16 : ℕ)) ^ ((1 : ℝ) / 16) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ Real.log (N : ℝ) ^ ((1 : ℝ) / 16) :=
            Real.rpow_le_rpow (by norm_num) hlogN (by norm_num)
    have hsq_eq : Real.log (N : ℝ) ^ ((1 : ℝ) / 16) * Real.log (N : ℝ) ^ ((1 : ℝ) / 16) =
        Real.log (N : ℝ) ^ ((1 : ℝ) / 8) := by
      rw [← Real.rpow_add hx_pos]
      norm_num
    nlinarith [show Real.log (N : ℝ) ^ ((1 : ℝ) / 16) / (1 / 16 : ℝ) =
      16 * Real.log (N : ℝ) ^ ((1 : ℝ) / 16) by ring,
      show 0 ≤ Real.log (N : ℝ) ^ ((1 : ℝ) / 16) by positivity]
  have h_sqrt_ratio_big : ∀ᶠ N : ℕ in atTop,
      Real.log (N : ℝ) ^ ((1 : ℝ) / 4) ≤
        Real.sqrt (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by
    filter_upwards [hlogN_ge_pow, htend_logN.eventually_ge_atTop 1,
      htend_llN.eventually_gt_atTop 0] with N hll hlogN hll_pos
    refine Real.le_sqrt_of_sq_le ?_
    have hx : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le hlogN
    calc (Real.log (N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2
        = Real.log (N : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hx.le]
          norm_num
      _ = Real.log (N : ℝ) / Real.log (N : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [eq_div_iff (Real.rpow_pos_of_pos hx _).ne', ← Real.rpow_add hx]
          norm_num
      _ ≤ Real.log (N : ℝ) / Real.log (N : ℝ) ^ ((1 : ℝ) / 4) := by
          refine div_le_div_of_nonneg_left hx.le (Real.rpow_pos_of_pos hx _) ?_
          exact Real.rpow_le_rpow_of_exponent_le hlogN (by norm_num)
      _ ≤ Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
          exact div_le_div_of_nonneg_left hx.le hll_pos hll
  have h_f_exp_large : ∀ᶠ N : ℕ in atTop,
      Real.exp 1 < elemDivisorRunAux C₁ C₂ N
        (Real.exp (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))))) := by
    have ho_18_14 : (fun N : ℕ ↦ C₁ * (|Real.log C| + Real.log (N : ℝ) ^ ((1 : ℝ) / 8)))
        =o[atTop] fun N : ℕ ↦ (C / (2 * C₂)) * Real.log (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have hc : (fun _ : ℕ ↦ C₁ * |Real.log C|) =o[atTop]
          fun N : ℕ ↦ Real.log (N : ℝ) ^ ((1 : ℝ) / 4) :=
        Asymptotics.isLittleO_const_left.mpr (Or.inr (by
          have ht : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) ^ ((1 : ℝ) / 4)) atTop atTop :=
            (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp htend_logN
          exact tendsto_norm_atTop_atTop.comp ht))
      have hp : (fun N : ℕ ↦ C₁ * Real.log (N : ℝ) ^ ((1 : ℝ) / 8)) =o[atTop]
          fun N : ℕ ↦ Real.log (N : ℝ) ^ ((1 : ℝ) / 4) :=
        ((isLittleO_rpow_rpow_atTop (by norm_num : (1 : ℝ) / 8 < 1 / 4)).comp_tendsto
          htend_logN).const_mul_left _
      have hsum := (hc.add hp).const_mul_right (by positivity : C / (2 * C₂) ≠ 0)
      refine hsum.congr' ?_ EventuallyEq.rfl
      filter_upwards with N
      ring
    have h_diff_tend : Tendsto (fun N : ℕ ↦
        (C / C₂) * Real.log (N : ℝ) ^ ((1 : ℝ) / 4)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp htend_logN).const_mul_atTop
        (by positivity)
    filter_upwards [h_sqrt_ratio_big, ho8_pow, htend_logN.eventually_ge_atTop 1,
      htend_llN.eventually_ge_atTop 1,
      ho_18_14.bound zero_lt_one,
      (htend_llN.const_mul_atTop hC₂).eventually_ge_atTop (Real.log 4),
      h_diff_tend.eventually_gt_atTop (2 * (Real.exp 1 + 1))]
      with N hsqrt_r hll8 hlogN hllN ho_bd hll_ge hmain_gt
    have hlogN_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le hlogN
    have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := zero_lt_one.trans_le hllN
    have hsq_ge1 : 1 ≤ Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    have hsq_le_logN : Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤
        Real.log (N : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hle := Real.log_le_self hlogN_pos.le
      nlinarith
    have hlog_sq_le :
        Real.log (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) ≤
          |Real.log C| + Real.log (N : ℝ) ^ ((1 : ℝ) / 8) := by
      have hsq_pos : 0 < Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := by
        positivity
      rw [Real.log_mul hC_pos.ne' hsq_pos.ne']
      have h1_sq : Real.log (Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) ≤
          Real.log (Real.log (N : ℝ)) := Real.log_le_log hsq_pos hsq_le_logN
      have hC_le : Real.log C ≤ |Real.log C| := le_abs_self _
      linarith
    have h_div_sqrt : Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) /
        Real.log (Real.log (N : ℝ)) =
        Real.sqrt (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by
      rw [Real.sqrt_div hlogN_pos.le, Real.sqrt_mul hlogN_pos.le]
      have hne : Real.sqrt (Real.log (Real.log (N : ℝ))) ≠ 0 := (Real.sqrt_pos.mpr hll_pos).ne'
      field_simp
      rw [Real.sq_sqrt hll_pos.le]
    have hx₀_eq : elemDivisorRunAux C₁ C₂ N
        (Real.exp (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))))) =
        (C / C₂) * Real.sqrt (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) -
          Real.log 4 / (C₂ * Real.log (Real.log (N : ℝ))) -
          C₁ * Real.log (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) := by
      have hx_log : Real.log (Real.exp (C * Real.sqrt (Real.log (N : ℝ) *
          Real.log (Real.log (N : ℝ))))) =
          C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := Real.log_exp _
      rw [elemDivisorRunAux_eq, Real.log_div (Real.exp_pos _).ne' (by norm_num), hx_log]
      have hC₂ne : C₂ ≠ 0 := hC₂.ne'
      have hllne : Real.log (Real.log (N : ℝ)) ≠ 0 := hll_pos.ne'
      calc (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) - Real.log 4) /
            (C₂ * Real.log (Real.log (N : ℝ))) -
            C₁ * Real.log (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))))
          = (C / C₂) * (Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) /
              Real.log (Real.log (N : ℝ))) -
              Real.log 4 / (C₂ * Real.log (Real.log (N : ℝ))) -
              C₁ * Real.log (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) := by
            field_simp
        _ = _ := by rw [h_div_sqrt]
    have hlog4_div_le1 : Real.log 4 / (C₂ * Real.log (Real.log (N : ℝ))) ≤ 1 := by
      rw [div_le_one (mul_pos hC₂ hll_pos)]
      linarith
    have h_small_bound : C₁ * (|Real.log C| + Real.log (N : ℝ) ^ ((1 : ℝ) / 8)) ≤
        (C / (2 * C₂)) * Real.log (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have hnonneg1 : 0 ≤ C₁ * (|Real.log C| + Real.log (N : ℝ) ^ ((1 : ℝ) / 8)) := by positivity
      have hnonneg2 : 0 ≤ (C / (2 * C₂)) * Real.log (N : ℝ) ^ ((1 : ℝ) / 4) := by positivity
      rw [Real.norm_of_nonneg hnonneg1, one_mul, Real.norm_of_nonneg hnonneg2] at ho_bd
      exact ho_bd
    have h_first_ge : (C / C₂) * Real.log (N : ℝ) ^ ((1 : ℝ) / 4) ≤
        (C / C₂) * Real.sqrt (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hsqrt_r (by positivity)
    have h_c1_le : C₁ * Real.log (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) ≤
        C₁ * (|Real.log C| + Real.log (N : ℝ) ^ ((1 : ℝ) / 8)) :=
      mul_le_mul_of_nonneg_left hlog_sq_le hC₁.le
    have h_half_eq : (C / C₂) * Real.log (N : ℝ) ^ ((1 : ℝ) / 4) -
        (C / (2 * C₂)) * Real.log (N : ℝ) ^ ((1 : ℝ) / 4) =
        ((C / C₂) * Real.log (N : ℝ) ^ ((1 : ℝ) / 4)) / 2 := by ring
    rw [hx₀_eq]
    linarith
  have h_small_sum :
      ∀ᶠ N : ℕ in atTop,
        (C * Real.log 4 / C₂) * Real.sqrt (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) +
          C₁ * C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) *
            Real.log (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) <
          (C ^ 2 / C₂ - 1) * Real.log (N : ℝ) := by
    have hterm1 : (fun N : ℕ ↦
        (C * Real.log 4 / C₂) * Real.sqrt (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))))
        =o[atTop] fun N : ℕ ↦ Real.log (N : ℝ) := by
      have hlo : (fun N : ℕ ↦ Real.sqrt (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))))
          =o[atTop] fun N : ℕ ↦ Real.log (N : ℝ) := by
        refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
        · filter_upwards [htend_logN.eventually_gt_atTop 1] with N hN h0
          linarith
        · have hsub : (fun N : ℕ ↦
              Real.sqrt (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) / Real.log (N : ℝ))
              =ᶠ[atTop] fun N ↦
                (Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))))⁻¹ := by
            filter_upwards [htend_logN.eventually_gt_atTop 1, htend_llN.eventually_gt_atTop 0]
              with N hN hllN
            have hN0 : 0 ≤ Real.log (N : ℝ) := (zero_lt_one.trans hN).le
            rw [Real.sqrt_div hN0, Real.sqrt_mul hN0]
            have hsn : Real.sqrt (Real.log (N : ℝ)) ≠ 0 :=
              (Real.sqrt_pos.mpr (zero_lt_one.trans hN)).ne'
            have hsl : Real.sqrt (Real.log (Real.log (N : ℝ))) ≠ 0 :=
              (Real.sqrt_pos.mpr hllN).ne'
            field_simp
            rw [Real.sq_sqrt hN0]
          rw [Filter.tendsto_congr' hsub]
          exact tendsto_inv_atTop_zero.comp htend_prod_sqrt
      exact hlo.const_mul_left _
    have hterm2 : (fun N : ℕ ↦
        C₁ * C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) *
          Real.log (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))))
        =o[atTop] fun N : ℕ ↦ Real.log (N : ℝ) := by
      have hbound_o : ∀ᶠ N : ℕ in atTop,
          ‖C₁ * C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) *
            Real.log (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))))‖ ≤
            C₁ * C * Real.log (N : ℝ) ^ ((3 : ℝ) / 4) *
              (|Real.log C| + Real.log (N : ℝ) ^ ((1 : ℝ) / 8)) := by
        filter_upwards [hlogN_ge_pow, ho8_pow,
          htend_logN.eventually_ge_atTop 1, htend_llN.eventually_ge_atTop 1]
          with N hll4 hll8 hlogN hllN
        have hlogN_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le hlogN
        have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := zero_lt_one.trans_le hllN
        have hsq_ge1 : 1 ≤ Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) :=
          Real.le_sqrt_of_sq_le (by nlinarith)
        have hsq_le_34 : Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤
            Real.log (N : ℝ) ^ ((3 : ℝ) / 4) := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          calc Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))
              ≤ Real.log (N : ℝ) * Real.log (N : ℝ) ^ ((1 : ℝ) / 4) := by gcongr
            _ = Real.log (N : ℝ) ^ ((5 : ℝ) / 4) := by
                calc Real.log (N : ℝ) * Real.log (N : ℝ) ^ ((1 : ℝ) / 4)
                    = Real.log (N : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 4) := by
                      rw [Real.rpow_add hlogN_pos, Real.rpow_one]
                  _ = Real.log (N : ℝ) ^ ((5 : ℝ) / 4) := by norm_num
            _ ≤ Real.log (N : ℝ) ^ ((3 : ℝ) / 2) :=
                Real.rpow_le_rpow_of_exponent_le hlogN (by norm_num)
            _ = (Real.log (N : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 := by
                rw [← Real.rpow_two, ← Real.rpow_mul hlogN_pos.le]
                norm_num
        have hsq_le_logN : Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤
            Real.log (N : ℝ) := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          have hle := Real.log_le_self hlogN_pos.le
          nlinarith
        have hlog_sq_le :
            |Real.log (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))))| ≤
              |Real.log C| + Real.log (N : ℝ) ^ ((1 : ℝ) / 8) := by
          rw [Real.log_mul hC_pos.ne' (by positivity)]
          have h0_sq : 0 ≤ Real.log (Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) :=
            Real.log_nonneg hsq_ge1
          have h1_sq : Real.log (Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) ≤
              Real.log (Real.log (N : ℝ)) := Real.log_le_log (by positivity) hsq_le_logN
          calc |Real.log C + Real.log (Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))))|
              ≤ |Real.log C| +
                  |Real.log (Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))))| :=
                abs_add_le _ _
            _ = |Real.log C| +
                  Real.log (Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) := by
                rw [abs_of_nonneg h0_sq]
            _ ≤ |Real.log C| + Real.log (N : ℝ) ^ ((1 : ℝ) / 8) := by linarith
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_pos hC₁, abs_of_pos hC_pos, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsq_le_34 (by positivity)) hlog_sq_le
          (abs_nonneg _) (by positivity)
      have ho_78 : (fun N : ℕ ↦
          C₁ * C * Real.log (N : ℝ) ^ ((3 : ℝ) / 4) *
            (|Real.log C| + Real.log (N : ℝ) ^ ((1 : ℝ) / 8)))
          =o[atTop] fun N : ℕ ↦ Real.log (N : ℝ) := by
        have ho1 : (fun N : ℕ ↦ (C₁ * C * |Real.log C|) * Real.log (N : ℝ) ^ ((3 : ℝ) / 4))
            =o[atTop] fun N : ℕ ↦ Real.log (N : ℝ) := by
          have hbase : (fun x : ℝ ↦ x ^ ((3 : ℝ) / 4)) =o[atTop] fun x ↦ x := by
            simpa using isLittleO_rpow_rpow_atTop (by norm_num : (3 : ℝ) / 4 < 1)
          exact (hbase.comp_tendsto htend_logN).const_mul_left (C₁ * C * |Real.log C|)
        have ho2 : (fun N : ℕ ↦ (C₁ * C) * Real.log (N : ℝ) ^ ((7 : ℝ) / 8))
            =o[atTop] fun N : ℕ ↦ Real.log (N : ℝ) := by
          have hbase : (fun x : ℝ ↦ x ^ ((7 : ℝ) / 8)) =o[atTop] fun x ↦ x := by
            simpa using isLittleO_rpow_rpow_atTop (by norm_num : (7 : ℝ) / 8 < 1)
          exact (hbase.comp_tendsto htend_logN).const_mul_left (C₁ * C)
        have h_eq_78 : (fun N : ℕ ↦
              (C₁ * C * |Real.log C|) * Real.log (N : ℝ) ^ ((3 : ℝ) / 4) +
                (C₁ * C) * Real.log (N : ℝ) ^ ((7 : ℝ) / 8))
            =ᶠ[atTop] fun N : ℕ ↦
              C₁ * C * Real.log (N : ℝ) ^ ((3 : ℝ) / 4) *
                (|Real.log C| + Real.log (N : ℝ) ^ ((1 : ℝ) / 8)) := by
          filter_upwards [htend_logN.eventually_gt_atTop 0] with N hN
          have hpow : Real.log (N : ℝ) ^ ((3 : ℝ) / 4) * Real.log (N : ℝ) ^ ((1 : ℝ) / 8) =
              Real.log (N : ℝ) ^ ((7 : ℝ) / 8) := by
            rw [← Real.rpow_add hN]
            norm_num
          rw [← hpow]
          ring
        exact (ho1.add ho2).congr' h_eq_78 EventuallyEq.rfl
      have hbigO : (fun N : ℕ ↦
          C₁ * C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) *
            Real.log (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))))
          =O[atTop] fun N : ℕ ↦
            C₁ * C * Real.log (N : ℝ) ^ ((3 : ℝ) / 4) *
              (|Real.log C| + Real.log (N : ℝ) ^ ((1 : ℝ) / 8)) := by
        rw [Asymptotics.isBigO_iff]
        refine ⟨1, ?_⟩
        filter_upwards [hbound_o, htend_logN.eventually_gt_atTop 0] with N hN hlogN_pos
        have hnonneg : 0 ≤ C₁ * C * Real.log (N : ℝ) ^ ((3 : ℝ) / 4) *
            (|Real.log C| + Real.log (N : ℝ) ^ ((1 : ℝ) / 8)) := by positivity
        rw [one_mul, Real.norm_of_nonneg hnonneg]
        exact hN
      exact hbigO.trans_isLittleO ho_78
    have htot := hterm1.add hterm2
    filter_upwards [htot.bound (half_pos hdelta_pos), htend_logN.eventually_gt_atTop 0]
      with N hN hlogN
    have h1 : ‖(C * Real.log 4 / C₂) * Real.sqrt (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) +
        C₁ * C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) *
          Real.log (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))))‖ ≤
        (C ^ 2 / C₂ - 1) / 2 * Real.log (N : ℝ) := by
      simpa [Real.norm_eq_abs, abs_of_pos hlogN] using hN
    have h2 := (le_abs_self _).trans h1
    have h3 : (C ^ 2 / C₂ - 1) / 2 * Real.log (N : ℝ) < (C ^ 2 / C₂ - 1) * Real.log (N : ℝ) := by
      nlinarith
    exact h2.trans_lt h3
  have h_N_large : ∀ᶠ N : ℕ in atTop,
      4 ≤ N ∧
      1 < Real.log (Real.log (N : ℝ)) ∧
      Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) ∧
      4 ≤ Real.exp (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) ∧
      Real.exp 1 < elemDivisorRunAux C₁ C₂ N
        (Real.exp (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))))) ∧
      (C * Real.log 4 / C₂) * Real.sqrt (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) +
        C₁ * C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) *
          Real.log (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) <
        (C ^ 2 / C₂ - 1) * Real.log (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 4, htend_llN.eventually_gt_atTop 1,
      htend_logN.eventually_gt_atTop 0,
      htend_prod_sqrt.eventually_ge_atTop (Real.log 4 / C),
      h_f_exp_large, h_small_sum] with N hN4 hllN hlogN hsqrt_big hf_exp hsum_lt
    refine ⟨hN4, hllN, (Real.log_le_self hlogN.le), ?_, hf_exp, hsum_lt⟩
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4), Real.exp_le_exp]
    calc Real.log 4 = C * (Real.log 4 / C) := by
          have := hC_pos.ne'
          field_simp
      _ ≤ C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hsqrt_big hC_pos.le
  rw [Filter.eventually_atTop] at h_N_large
  obtain ⟨N₀, hN₀⟩ := h_N_large
  refine ⟨C, hC_pos, max N₀ 4, le_max_right _ _, fun N hN ↦ ?_⟩
  obtain ⟨hN4, hllN_gt1, hllN_le_logN, hexp4, hf_exp, hcontra⟩ :=
    hN₀ N ((le_max_left N₀ 4).trans hN)
  by_contra! hgt
  set k := longestEqualDivisorsRun N
  have hk_gt :
      Real.exp (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) < (k : ℝ) := by
    by_cases hk0 : k = 0
    · simp only [hk0, Nat.cast_zero, Real.log_zero] at hgt
      have hsqrt_nonneg : 0 ≤ C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := by
        positivity
      linarith
    · have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      rw [← Real.exp_log hk_pos, Real.exp_lt_exp]
      exact hgt
  have hk4 : 4 ≤ k := by
    have hk_real : (4 : ℝ) ≤ (k : ℝ) := hexp4.trans hk_gt.le
    exact_mod_cast hk_real
  obtain ⟨n, hlt, heq⟩ := exists_consecutive_eq_divisors_card (N := N)
  have hle_N : ∀ i ∈ Finset.Icc 1 k, n + i ≤ N := fun i hi ↦ (hlt i hi).le
  have h_eq1 : (k : ℝ) * elemDivisorRunAux C₁ C₂ N k ≤
      (ω (∏ i ∈ Finset.Icc 1 k, (n + i)) : ℝ) :=
    cardDistinctFactors_prod_ge_elemDivisorRunAux hMert hLog hk4 hN4 hle_N heq
  set x₀ : ℝ := Real.exp (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))))
  have hx₀_in : x₀ ∈ Set.Ici (Real.exp (C₁ * C₂ * Real.log (Real.log (N : ℝ)))) := by
    rw [Set.mem_Ici, Real.exp_le_exp]
    have hllN_pos : 0 < Real.log (Real.log (N : ℝ)) := zero_lt_one.trans hllN_gt1
    have hsqrt_ge : Real.log (Real.log (N : ℝ)) ≤
        Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := by
      have hsq :
          Real.log (Real.log (N : ℝ)) ^ 2 ≤ Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by
        nlinarith
      exact (Real.le_sqrt_of_sq_le hsq)
    calc C₁ * C₂ * Real.log (Real.log (N : ℝ))
        ≤ C * Real.log (Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_gt_prod.le hllN_pos.le
      _ ≤ C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hsqrt_ge hC_pos.le
  have hk_in : (k : ℝ) ∈ Set.Ici (Real.exp (C₁ * C₂ * Real.log (Real.log (N : ℝ)))) :=
    Set.mem_Ici.mpr ((Set.mem_Ici.mp hx₀_in).trans hk_gt.le)
  have hf_mono : elemDivisorRunAux C₁ C₂ N x₀ ≤ elemDivisorRunAux C₁ C₂ N k :=
    elemDivisorRunAux_monotoneOn hC₁ hC₂ hN4 hx₀_in hk_in hk_gt.le
  have hf_gt_e : Real.exp 1 < elemDivisorRunAux C₁ C₂ N k := hf_exp.trans_le hf_mono
  have hf_pos : 0 < elemDivisorRunAux C₁ C₂ N k := (Real.exp_pos 1).trans hf_gt_e
  have hkf_ge1 : 1 ≤ (k : ℝ) * elemDivisorRunAux C₁ C₂ N k := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    nlinarith
  have h_eq3 := log_ge_elemDivisorRunAux_mul_log (by omega : 1 ≤ k) hkf_ge1 hle_N h_eq1
  have hlog_kf : 1 + Real.log (k : ℝ) ≤ Real.log ((k : ℝ) * elemDivisorRunAux C₁ C₂ N k) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    rw [Real.log_mul hk_pos.ne' hf_pos.ne']
    have hlog_f : 1 < Real.log (elemDivisorRunAux C₁ C₂ N k) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hf_gt_e
    linarith
  have hlogN_ge_flogk : elemDivisorRunAux C₁ C₂ N k * Real.log (k : ℝ) ≤ Real.log (N : ℝ) := by
    nlinarith [h_eq3, hlog_kf, hf_pos]
  have hllN_pos : 0 < Real.log (Real.log (N : ℝ)) := zero_lt_one.trans hllN_gt1
  have hlogN_pos : 0 < Real.log (N : ℝ) := hllN_pos.trans_le hllN_le_logN
  have h_div_sqrt : Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) /
      Real.log (Real.log (N : ℝ)) =
      Real.sqrt (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by
    rw [Real.sqrt_div hlogN_pos.le, Real.sqrt_mul hlogN_pos.le]
    have hne : Real.sqrt (Real.log (Real.log (N : ℝ))) ≠ 0 := (Real.sqrt_pos.mpr hllN_pos).ne'
    field_simp
    rw [Real.sq_sqrt hllN_pos.le]
  have h_eq4_eval : elemDivisorRunAux C₁ C₂ N x₀ =
      (C / C₂) * Real.sqrt (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) -
        Real.log 4 / (C₂ * Real.log (Real.log (N : ℝ))) -
        C₁ * Real.log (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) := by
    have hx₀_pos : 0 < x₀ := Real.exp_pos _
    have hx₀_log : Real.log x₀ = C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) :=
      Real.log_exp _
    rw [elemDivisorRunAux_eq, Real.log_div hx₀_pos.ne' (by norm_num), hx₀_log]
    have hC₂ne : C₂ ≠ 0 := hC₂.ne'
    have hllne : Real.log (Real.log (N : ℝ)) ≠ 0 := hllN_pos.ne'
    calc (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) - Real.log 4) /
          (C₂ * Real.log (Real.log (N : ℝ))) -
          C₁ * Real.log (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))))
        = (C / C₂) * (Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) /
            Real.log (Real.log (N : ℝ))) -
            Real.log 4 / (C₂ * Real.log (Real.log (N : ℝ))) -
            C₁ * Real.log (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) := by
          field_simp
      _ = _ := by rw [h_div_sqrt]
  have hlogk_gt : C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) <
      Real.log (k : ℝ) := hgt
  have hmul_bound : elemDivisorRunAux C₁ C₂ N x₀ *
      (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) < Real.log (N : ℝ) := by
    have hpos_x0 : 0 < elemDivisorRunAux C₁ C₂ N x₀ := (Real.exp_pos 1).trans hf_exp
    have hpos_rhs : 0 < C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := by
      have : 0 < Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) :=
        Real.sqrt_pos.mpr (mul_pos hlogN_pos hllN_pos)
      positivity
    have h1 : elemDivisorRunAux C₁ C₂ N x₀ *
        (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) <
        elemDivisorRunAux C₁ C₂ N k * Real.log (k : ℝ) := by
      nlinarith
    exact h1.trans_le hlogN_ge_flogk
  have hprod_sqrt : Real.sqrt (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) *
      Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) = Real.log (N : ℝ) := by
    rw [Real.sqrt_div hlogN_pos.le, Real.sqrt_mul hlogN_pos.le]
    have hne : Real.sqrt (Real.log (Real.log (N : ℝ))) ≠ 0 := (Real.sqrt_pos.mpr hllN_pos).ne'
    field_simp
    rw [Real.sq_sqrt hlogN_pos.le]
  have hexpanded : (C ^ 2 / C₂) * Real.log (N : ℝ) -
      (C * Real.log 4 / C₂) * Real.sqrt (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) -
      C₁ * C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) *
        Real.log (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) <
      Real.log (N : ℝ) := by
    rw [h_eq4_eval] at hmul_bound
    have hllne : Real.log (Real.log (N : ℝ)) ≠ 0 := hllN_pos.ne'
    have hC₂ne : C₂ ≠ 0 := hC₂.ne'
    have hterm_a : (C / C₂) * Real.sqrt (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) *
        (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) =
        (C ^ 2 / C₂) * Real.log (N : ℝ) := by
      calc (C / C₂) * Real.sqrt (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) *
            (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))))
          = (C ^ 2 / C₂) * (Real.sqrt (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) *
              Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) := by ring
        _ = (C ^ 2 / C₂) * Real.log (N : ℝ) := by rw [hprod_sqrt]
    have hterm_b : (Real.log 4 / (C₂ * Real.log (Real.log (N : ℝ)))) *
        (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) =
        (C * Real.log 4 / C₂) * Real.sqrt (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by
      rw [← h_div_sqrt]
      field_simp
    have hmul_eq :
        ((C / C₂) * Real.sqrt (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) -
          Real.log 4 / (C₂ * Real.log (Real.log (N : ℝ))) -
          C₁ * Real.log (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))))) *
        (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) =
        (C ^ 2 / C₂) * Real.log (N : ℝ) -
          (C * Real.log 4 / C₂) * Real.sqrt (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) -
          C₁ * C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) *
            Real.log (C * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) := by
      rw [sub_mul, sub_mul, hterm_a, hterm_b]
      ring
    linarith only [hmul_bound, hmul_eq]
  linarith only [hexpanded, hcontra]

/-- Elementary big-O upper bound:
`log (longestEqualDivisorsRun N) = O(sqrt (log N * log (log N)))`. -/
theorem log_longestEqualDivisorsRun_isBigO_sqrt_elementary :
    (fun N : ℕ ↦ Real.log (longestEqualDivisorsRun N : ℝ)) =O[Filter.atTop]
      (fun N : ℕ ↦ Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) := by
  obtain ⟨C, hC_pos, N₀, hN₀_ge4, hbound⟩ := log_longestEqualDivisorsRun_le_sqrt_elementary
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨max N₀ 4, fun N hN ↦ ?_⟩⟩
  have hN_ge : N₀ ≤ N := (le_max_left N₀ 4).trans hN
  have hN4 : 4 ≤ N := (le_max_right N₀ 4).trans hN
  have h2_le : 2 ≤ longestEqualDivisorsRun N := two_le_longestEqualDivisorsRun hN4
  have hlog_nonneg : 0 ≤ Real.log (longestEqualDivisorsRun N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ longestEqualDivisorsRun N))
  have h4N : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    have hexp1 : Real.exp 1 < (N : ℝ) := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp1
  have hllN_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN_gt1
  have hsqrt_nonneg : 0 ≤ Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) :=
    Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg hlog_nonneg, Real.norm_of_nonneg hsqrt_nonneg]
  exact hbound N hN_ge

end Papers.arxiv_2301_04464
