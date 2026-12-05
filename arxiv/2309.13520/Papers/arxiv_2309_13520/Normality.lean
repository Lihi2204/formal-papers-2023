module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "The prime-counting
   Copeland-Erd\H{o}s constant", arXiv:2309.13520v1, https://arxiv.org/abs/2309.13520v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.ChampernowneFunction
public import PaperLib.NumberTheory.Prime.PrimeGap.Cramer
public import Papers.arxiv_2309_13520.Basic
public import Papers.arxiv_2309_13520.Interpolation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normality of the Prime-Counting Copeland–Erdős Constant under Cramér's Conjecture

This module completes the formalization of John M. Campbell, *The prime-counting Copeland–Erdős
constant* (`arXiv:2309.13520v1`), establishing:

1. **Derivative sandwich under Cramér's conjecture (Section 2)**: choosing sufficiently small
   kernel step parameters `(cramerEps, cramerDelta)` so that
   `1 / (M * (log p_{π(⌊x⌋₊)})^2) ≤ deriv (primeCountingInterp cramerEps cramerDelta) x ≤ 51 / 100`
   for sufficiently large `x`, together with Campbell's nested logarithmic upper-envelope bound
   `x ≤ nestedLogBound x` yielding
   `1 / (M * (log (nestedLogBound x))^2) ≤ deriv (primeCountingInterp cramerEps cramerDelta) x`
   and `deriv (primeCountingInterp cramerEps cramerDelta) x ≤ 51 / 100`.
2. **Asymptotic logarithmic growth exponents (Section 2)**: `η(f') = 0` conditionally on Cramér's
   conjecture (`Nat.CramersConjecture`) and `η(f) = 1` unconditionally via Chebyshev's explicit
   prime-counting lower bound.
3. **Normality of the PCCE constant and classical examples (Section 2)**: `primeCountingInterp` is
   a Champernowne function under `Nat.CramersConjecture`, hence `pcceConstantBase g` is normal in
   every integer base `g ≥ 2` and `pcceConstant` is normal in base `10`; also `id` and `Real.sqrt`
   are Champernowne functions.
4. **Riemann-hypothesis prime-gap discussion limits (Section 3)**: under the conditional RH
   prime-gap bound `g_m = O(√p_m log p_m)`, the normalized logarithm of the lower derivative bound
   converges to `-1 / 2` while the upper bound converges to `0`, leaving `[-1 / 2, 0]`.

## Main declarations

- `Papers.arxiv_2309_13520.cramerEps`, `Papers.arxiv_2309_13520.cramerDelta`: admissible
  piecewise-linear kernel step sequences tailored to the uniform `51 / 100` derivative upper bound.
- `Papers.arxiv_2309_13520.eventually_deriv_primeCountingInterp_bounds_of_cramer`,
  `Papers.arxiv_2309_13520.nestedLogBound`,
  `Papers.arxiv_2309_13520.eventually_deriv_primeCountingInterp_nested_log_bounds`: Cramér and
  nested-logarithm two-sided derivative bounds for `primeCountingInterp cramerEps cramerDelta`.
- `Papers.arxiv_2309_13520.hasGrowthExponent_deriv_primeCountingInterp_zero`,
  `Papers.arxiv_2309_13520.hasGrowthExponent_primeCountingInterp_one`: logarithmic growth
  exponents `η(f') = 0` (under Cramér's conjecture) and `η(f) = 1` (unconditional).
- `Papers.arxiv_2309_13520.primeCountingInterp_isChampernowneFunction`,
  `Papers.arxiv_2309_13520.pcceConstantBase_isNormal_of_cramersConjecture`,
  `Papers.arxiv_2309_13520.pcceConstant_isNormal_of_cramersConjecture`: main normality theorems.
- `Papers.arxiv_2309_13520.identity_isChampernowneFunction`,
  `Papers.arxiv_2309_13520.sqrt_isChampernowneFunction`: Champernowne property for `id` and
  `Real.sqrt`.
- `Papers.arxiv_2309_13520.rhLowerLogRatio_tendsto_neg_half`,
  `Papers.arxiv_2309_13520.rhUpperLogRatio_tendsto_zero`,
  `Papers.arxiv_2309_13520.eventually_rh_log_deriv_sandwich`: Section 3 RH limit analysis.

## Source correspondence

- `main.tex` (Sections 2 and 3):
  - Section 2, `eq:underCramer`, `eq:againCramer`: `cramerEps`, `cramerDelta`,
    `eventually_deriv_primeCountingInterp_bounds_of_cramer`.
  - Section 2, `eq:2707273707972717870707P7M1A`: `nestedLogBound`, `le_nestedLogBound_of_ge`,
    `eventually_deriv_primeCountingInterp_nested_log_bounds`.
  - Section 2, `eq:209293909992919785777P7M1A`: `hasGrowthExponent_deriv_primeCountingInterp_zero`,
    `hasGrowthExponent_primeCountingInterp_one`.
  - Section 2, Main Normality Result & Examples 2–3:
    `primeCountingInterp_isChampernowneFunction`, `pcceConstantBase_isNormal_of_cramersConjecture`,
    `pcceConstant_isNormal_of_cramersConjecture`, `identity_isChampernowneFunction`,
    `sqrt_isChampernowneFunction`.
  - Section 3, `eq:attemptRH`, `eq:showRHnotenough`:
    `eventually_deriv_primeCountingInterp_bounds_of_rh`, `primeSeq_primeCounting_floor_mem_Icc`,
    `rhLowerLogRatio`, `rhUpperLogRatio`, `rhLowerLogRatio_tendsto_neg_half`,
    `rhUpperLogRatio_tendsto_zero`, `eventually_rh_log_deriv_sandwich`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology PaperLib

namespace Papers.arxiv_2309_13520

/-! ### 1. Admissible Kernel Parameters and Cramér Derivative Bounds -/

/-- Decreasing-gap knot step sequence `ε^{(m)}` chosen so that `q_2^{(m)} ≥ 1 / (2 g_m)`
whenever `1 / g_m < 1 / g_{m-1}`. -/
noncomputable def cramerEps (m : ℕ) : ℝ :=
  if 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) then
    (1 / 2) * min 1 (1 / (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ)))
  else
    1 / 2

/-- Definitional equality for `cramerEps`. -/
lemma cramerEps_def (m : ℕ) :
    cramerEps m =
      if 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) then
        (1 / 2) * min 1 (1 / (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ)))
      else
        1 / 2 :=
  rfl

/-- Positivity and strict step-size admissibility bounds for `cramerEps`. -/
theorem cramerEps_spec (m : ℕ) :
    0 < cramerEps m ∧
      (1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) →
        cramerEps m < min 1 (1 / (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ)))) := by
  rw [cramerEps_def]
  split_ifs with hgt
  · have hdiff : 0 < 1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ) := sub_pos.mpr hgt
    have hmin_pos : 0 < min 1 (1 / (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ))) :=
      lt_min zero_lt_one (one_div_pos.mpr hdiff)
    refine ⟨by linarith, fun _ ↦ by linarith⟩
  · exact ⟨by norm_num, fun h ↦ absurd h hgt⟩

/-- Increasing-gap knot step sequence `δ^{(m)} = 1 / 25` ensuring `r_2^{(m)} ≤ 51 / 100`
for all `m ≥ 3`. -/
noncomputable def cramerDelta (_m : ℕ) : ℝ :=
  1 / 25

/-- Definitional equality for `cramerDelta`. -/
lemma cramerDelta_def (m : ℕ) : cramerDelta m = 1 / 25 :=
  rfl

/-- `cramerDelta m` lies strictly in `(0, 1)` for every `m`. -/
theorem cramerDelta_spec (m : ℕ) : 0 < cramerDelta m ∧ cramerDelta m < 1 := by
  rw [cramerDelta_def]
  norm_num

private lemma one_div_two_gapSeq_le_gapKernel {m : ℕ} (hm : 3 ≤ m) {x : ℝ}
    (hx_lo : (primeSeq m : ℝ) ≤ x) (hx_hi : x ≤ (primeSeq (m + 1) : ℝ)) :
    min (1 / (2 * (gapSeq m : ℝ))) (1 / (gapSeq (m - 1) : ℝ)) ≤
      gapKernel cramerEps cramerDelta m x := by
  have hs := gapKernel_sandwich (by omega : 1 ≤ m) (cramerEps_spec m).1 (cramerEps_spec m).2
    (cramerDelta_spec m).1 (cramerDelta_spec m).2 hx_lo hx_hi
  refine le_trans (min_le_min_right _ ?_) hs.2.1
  have hg2_pos : (0 : ℝ) < (gapSeq m : ℝ) := gapSeq_pos_real m
  by_cases hgt : 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ)
  · have hdiff_pos : 0 < 1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ) := sub_pos.mpr hgt
    have heps_le :
        cramerEps m ≤ (1 / 2) * (1 / (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ))) := by
      rw [cramerEps_def, ite_eq_left hgt]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    have hprod : cramerEps m * (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ)) ≤ 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_right heps_le hdiff_pos.le
      have hne : 1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ) ≠ 0 := hdiff_pos.ne'
      calc
        cramerEps m * (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ))
            ≤ (1 / 2) * (1 / (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ))) *
                (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ)) := h1
        _ = (1 / 2) * ((1 / (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ))) *
              (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ))) := by ring
        _ = 1 / 2 := by rw [one_div_mul_cancel hne, mul_one]
    have hnum : 1 / 2 ≤ cramerEps m * (1 / (gapSeq m : ℝ) - 1 / (gapSeq (m - 1) : ℝ)) + 1 := by
      linarith
    calc
      1 / (2 * (gapSeq m : ℝ)) = (1 / 2) / (gapSeq m : ℝ) := by ring
      _ ≤ (cramerEps m * (1 / (gapSeq m : ℝ) - 1 / (gapSeq (m - 1) : ℝ)) + 1) / (gapSeq m : ℝ) :=
            div_le_div_of_nonneg_right hnum hg2_pos.le
      _ = cramerEps m * (1 / (gapSeq m : ℝ) - 1 / (gapSeq (m - 1) : ℝ)) / (gapSeq m : ℝ) +
            1 / (gapSeq m : ℝ) := by ring
  · push Not at hgt
    have hnonneg :
        0 ≤ cramerEps m * (1 / (gapSeq m : ℝ) - 1 / (gapSeq (m - 1) : ℝ)) / (gapSeq m : ℝ) :=
      div_nonneg (mul_nonneg (cramerEps_spec m).1.le (sub_nonneg.mpr hgt)) hg2_pos.le
    have hhalf : 1 / (2 * (gapSeq m : ℝ)) ≤ 1 / (gapSeq m : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hg2_pos]
      nlinarith
    linarith

private lemma gapKernel_le_fifty_one_hundredths {m : ℕ} (hm : 3 ≤ m) {x : ℝ}
    (hx_lo : (primeSeq m : ℝ) ≤ x) (hx_hi : x ≤ (primeSeq (m + 1) : ℝ)) :
    gapKernel cramerEps cramerDelta m x ≤ 51 / 100 := by
  have hs := gapKernel_sandwich (by omega : 1 ≤ m) (cramerEps_spec m).1 (cramerEps_spec m).2
    (cramerDelta_spec m).1 (cramerDelta_spec m).2 hx_lo hx_hi
  refine hs.2.2.trans (max_le ?_ ?_)
  · have hg1_pos : (0 : ℝ) < 1 / (gapSeq (m - 1) : ℝ) := one_div_pos.mpr (gapSeq_pos_real (m - 1))
    have hg2_ge : (2 : ℝ) ≤ (gapSeq m : ℝ) := by exact_mod_cast two_le_gapSeq (by omega)
    have hinv2_le : 1 / (gapSeq m : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hg2_ge
    have hdiff_le : 1 / (gapSeq m : ℝ) - 1 / (gapSeq (m - 1) : ℝ) ≤ 1 / 2 := by linarith
    have hdiv_le : (1 / (gapSeq m : ℝ) - 1 / (gapSeq (m - 1) : ℝ)) / (gapSeq m : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    rw [cramerDelta_def, mul_div_assoc]
    linarith
  · have hg1_ge : (2 : ℝ) ≤ (gapSeq (m - 1) : ℝ) := by exact_mod_cast two_le_gapSeq (by omega)
    have hinv1_le : 1 / (gapSeq (m - 1) : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hg1_ge
    linarith

private lemma three_le_primeCounting_floor_of_five_le {x : ℝ} (hx : 5 ≤ x) :
    3 ≤ (Nat.floor x).primeCounting := by
  have h5 : 5 ≤ Nat.floor x := Nat.le_floor (by exact_mod_cast hx)
  have hmono := Nat.monotone_primeCounting h5
  have h5pc : (5 : ℕ).primeCounting = 3 :=
    Nat.primeCounting_eq_of_mem_Ico (by omega) (by norm_num) (by norm_num)
  omega

private lemma one_lt_log_primeSeq {k : ℕ} (hk : 2 ≤ k) :
    1 < Real.log (primeSeq k : ℝ) := by
  have hp3 : (3 : ℝ) ≤ (primeSeq k : ℝ) := by
    have h2 : primeSeq 2 ≤ primeSeq k := by
      rw [primeSeq_def, primeSeq_def]
      exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
    exact_mod_cast (by simpa using h2 : 3 ≤ primeSeq k)
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith [Real.exp_one_lt_d9]

/-- Under Cramér's conjecture (`Nat.CramersConjecture`), there exists `M > 0` such that for all
sufficiently large `x`,
`1 / (M * (log p_{π(⌊x⌋₊)})^2) ≤ deriv (primeCountingInterp cramerEps cramerDelta) x ≤ 51 / 100`. -/
theorem eventually_deriv_primeCountingInterp_bounds_of_cramer (hcramer : Nat.CramersConjecture) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ x : ℝ in atTop,
      1 / (M * (Real.log (primeSeq (Nat.floor x).primeCounting : ℝ)) ^ 2) ≤
          deriv (primeCountingInterp cramerEps cramerDelta) x ∧
        deriv (primeCountingInterp cramerEps cramerDelta) x ≤ 51 / 100 := by
  obtain ⟨C, hC_pos, hC⟩ := cramersConjecture_iff_gapSeq.mp hcramer
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (5 : ℝ)] with x hx5
  have hx3 : 3 ≤ x := by linarith
  obtain ⟨_, hlo, hhi⟩ := mem_Ico_primeSeq_of_three_le hx3
  set m := (Nat.floor x).primeCounting
  have hm3 : 3 ≤ m := three_le_primeCounting_floor_of_five_le hx5
  rw [deriv_primeCountingInterp_of_three_le
    (fun k _ hgt ↦
      ⟨(cramerEps_spec k).1, lt_of_lt_of_le ((cramerEps_spec k).2 hgt) (min_le_left _ _)⟩)
    (fun k _ _ ↦ cramerDelta_spec k) hx3]
  refine ⟨?_, gapKernel_le_fifty_one_hundredths hm3 hlo hhi.le⟩
  refine le_trans ?_ (one_div_two_gapSeq_le_gapKernel hm3 hlo hhi.le)
  have hlog_m : 1 < Real.log (primeSeq m : ℝ) := one_lt_log_primeSeq (by omega)
  have hlog_m1 : 1 < Real.log (primeSeq (m - 1) : ℝ) := one_lt_log_primeSeq (by omega)
  have hpm_le : (primeSeq (m - 1) : ℝ) ≤ (primeSeq m : ℝ) := by
    have hlt := primeSeq_lt_primeSeq_succ (by omega : 1 ≤ m - 1)
    rw [Nat.sub_add_cancel (by omega)] at hlt
    exact_mod_cast hlt.le
  have hlog_le : Real.log (primeSeq (m - 1) : ℝ) ≤ Real.log (primeSeq m : ℝ) :=
    Real.log_le_log
      (Nat.cast_pos.mpr (Nat.Prime.pos (by rw [primeSeq_def]; exact Nat.prime_nth_prime _))) hpm_le
  refine le_min ?_ ?_
  · have hg_le := hC m (by omega)
    have hden_pos : 0 < 2 * (gapSeq m : ℝ) := mul_pos (by norm_num) (gapSeq_pos_real m)
    refine one_div_le_one_div_of_le hden_pos ?_
    nlinarith [sq_pos_of_pos (by linarith : 0 < Real.log (primeSeq m : ℝ))]
  · have hg1_le := hC (m - 1) (by omega)
    have hsq_le : (Real.log (primeSeq (m - 1) : ℝ)) ^ 2 ≤ (Real.log (primeSeq m : ℝ)) ^ 2 := by
      nlinarith
    have hden_pos : 0 < (gapSeq (m - 1) : ℝ) := gapSeq_pos_real (m - 1)
    refine one_div_le_one_div_of_le hden_pos ?_
    nlinarith [sq_pos_of_pos (by linarith : 0 < Real.log (primeSeq m : ℝ))]

/-- Campbell's nested logarithmic upper-envelope function
`x * log (x * log (x / (log x - 11 / 10)) / (log x - 11 / 10)) / (log x - 11 / 10)`. -/
noncomputable def nestedLogBound (x : ℝ) : ℝ :=
  x * Real.log (x * Real.log (x / (Real.log x - 11 / 10)) / (Real.log x - 11 / 10)) /
    (Real.log x - 11 / 10)

/-- Definitional equality for `nestedLogBound`. -/
lemma nestedLogBound_def (x : ℝ) :
    nestedLogBound x =
      x * Real.log (x * Real.log (x / (Real.log x - 11 / 10)) / (Real.log x - 11 / 10)) /
        (Real.log x - 11 / 10) :=
  rfl

private lemma two_mul_log_le_sqrt_of_ge {x : ℝ} (hx : 4096 ≤ x) :
    2 * Real.log x ≤ Real.sqrt x := by
  have hx_pos : 0 < x := by linarith
  have hquarter_pos : 0 < x ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hx_pos _
  have hlog_quarter : Real.log (x ^ ((1 : ℝ) / 4)) ≤ x ^ ((1 : ℝ) / 4) := by
    linarith [Real.log_le_sub_one_of_pos hquarter_pos]
  rw [Real.log_rpow hx_pos] at hlog_quarter
  have height_le : (8 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
    calc
      (8 : ℝ) = (4096 : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [show (4096 : ℝ) = (8 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      _ ≤ x ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) hx (by norm_num)
  calc
    2 * Real.log x = 8 * ((1 / 4 : ℝ) * Real.log x) := by ring
    _ ≤ 8 * x ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left hlog_quarter (by norm_num)
    _ ≤ x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right height_le hquarter_pos.le
    _ = x ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hx_pos]; norm_num
    _ = Real.sqrt x := (Real.sqrt_eq_rpow x).symm

/-- For all `x ≥ 4096`, `x ≤ nestedLogBound x`. -/
theorem le_nestedLogBound_of_ge {x : ℝ} (hx : 4096 ≤ x) :
    x ≤ nestedLogBound x := by
  have hx_pos : 0 < x := by linarith
  have hlog_gt_two : 2 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hx_pos]
    have hexp2 : Real.exp 2 ≤ (68 / 25 : ℝ) ^ 2 := by
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
    linarith [show (68 / 25 : ℝ) ^ 2 < 4096 by norm_num]
  have hden_pos : 0 < Real.log x - 11 / 10 := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hden_le_sqrt : Real.log x - 11 / 10 ≤ Real.sqrt x := by
    linarith [two_mul_log_le_sqrt_of_ge hx]
  have hsqrt_le_div : Real.sqrt x ≤ x / (Real.log x - 11 / 10) := by
    rw [le_div_iff₀ hden_pos]
    calc
      Real.sqrt x * (Real.log x - 11 / 10) ≤ Real.sqrt x * Real.sqrt x :=
        mul_le_mul_of_nonneg_left hden_le_sqrt hsqrt_pos.le
      _ = x := Real.mul_self_sqrt hx_pos.le
  have hlog1 : (1 / 2 : ℝ) * Real.log x ≤ Real.log (x / (Real.log x - 11 / 10)) := by
    calc
      (1 / 2 : ℝ) * Real.log x = Real.log (Real.sqrt x) := by
        rw [Real.log_sqrt hx_pos.le]
        ring
      _ ≤ Real.log (x / (Real.log x - 11 / 10)) := Real.log_le_log hsqrt_pos hsqrt_le_div
  have hu_ge_half :
      (1 / 2 : ℝ) ≤ Real.log (x / (Real.log x - 11 / 10)) / (Real.log x - 11 / 10) := by
    rw [le_div_iff₀ hden_pos]
    linarith
  have harg_ge : x / 2 ≤ x * Real.log (x / (Real.log x - 11 / 10)) / (Real.log x - 11 / 10) := by
    calc
      x / 2 = x * (1 / 2) := by ring
      _ ≤ x * (Real.log (x / (Real.log x - 11 / 10)) / (Real.log x - 11 / 10)) :=
            mul_le_mul_of_nonneg_left hu_ge_half hx_pos.le
      _ = x * Real.log (x / (Real.log x - 11 / 10)) / (Real.log x - 11 / 10) := by ring
  have hlog2 : Real.log x - 11 / 10 ≤
      Real.log (x * Real.log (x / (Real.log x - 11 / 10)) / (Real.log x - 11 / 10)) := by
    have hlog_half : Real.log (x / 2) = Real.log x - Real.log 2 :=
      Real.log_div hx_pos.ne' (by norm_num)
    have hle := Real.log_le_log (by positivity) harg_ge
    linarith [Real.log_two_lt_d9]
  have hratio_ge_one :
      1 ≤ Real.log (x * Real.log (x / (Real.log x - 11 / 10)) / (Real.log x - 11 / 10)) /
        (Real.log x - 11 / 10) :=
    (one_le_div hden_pos).mpr hlog2
  rw [nestedLogBound_def]
  calc
    x = x * 1 := (mul_one x).symm
    _ ≤ x * (Real.log (x * Real.log (x / (Real.log x - 11 / 10)) / (Real.log x - 11 / 10)) /
          (Real.log x - 11 / 10)) := mul_le_mul_of_nonneg_left hratio_ge_one hx_pos.le
    _ = x * Real.log (x * Real.log (x / (Real.log x - 11 / 10)) / (Real.log x - 11 / 10)) /
          (Real.log x - 11 / 10) := by ring

/-- Under Cramér's conjecture (`Nat.CramersConjecture`), there exists `M > 0` such that for all
sufficiently large `x`, `1 / (M * (log (nestedLogBound x))^2)` bounds
`deriv (primeCountingInterp cramerEps cramerDelta) x` from below and `51 / 100` from above. -/
theorem eventually_deriv_primeCountingInterp_nested_log_bounds (hcramer : Nat.CramersConjecture) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ x : ℝ in atTop,
      1 / (M * (Real.log (nestedLogBound x)) ^ 2) ≤
          deriv (primeCountingInterp cramerEps cramerDelta) x ∧
        deriv (primeCountingInterp cramerEps cramerDelta) x ≤ 51 / 100 := by
  obtain ⟨M, hM_pos, hbound⟩ := eventually_deriv_primeCountingInterp_bounds_of_cramer hcramer
  refine ⟨M, hM_pos, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (4096 : ℝ)] with x hx hx4096
  refine ⟨le_trans ?_ hx.1, hx.2⟩
  obtain ⟨hm2, hlo, _⟩ := mem_Ico_primeSeq_of_three_le (by linarith : 3 ≤ x)
  set m := (Nat.floor x).primeCounting
  have hlog_m : 1 < Real.log (primeSeq m : ℝ) := one_lt_log_primeSeq hm2
  have hpm_pos : 0 < (primeSeq m : ℝ) := by
    have : 0 < primeSeq m := Nat.Prime.pos (by rw [primeSeq_def]; exact Nat.prime_nth_prime _)
    exact_mod_cast this
  have hpm_le_nested : (primeSeq m : ℝ) ≤ nestedLogBound x :=
    hlo.trans (le_nestedLogBound_of_ge hx4096)
  have hlog_le : Real.log (primeSeq m : ℝ) ≤ Real.log (nestedLogBound x) :=
    Real.log_le_log hpm_pos hpm_le_nested
  have hsq_le : (Real.log (primeSeq m : ℝ)) ^ 2 ≤ (Real.log (nestedLogBound x)) ^ 2 := by
    nlinarith
  have hden_pos : 0 < M * (Real.log (primeSeq m : ℝ)) ^ 2 :=
    mul_pos hM_pos (sq_pos_of_pos (by linarith))
  exact one_div_le_one_div_of_le hden_pos (mul_le_mul_of_nonneg_left hsq_le hM_pos.le)

/-! ### 2. Asymptotic Logarithmic Growth Exponents -/

private lemma tendsto_log_div_self :
    Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
  have hupper : Tendsto (fun y : ℝ ↦ 2 / Real.sqrt y) atTop (𝓝 0) := by
    have hsqrt : Tendsto Real.sqrt atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.congr fun y ↦
        (Real.sqrt_eq_rpow y).symm
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp hsqrt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    exact div_nonneg (Real.log_nonneg hy) (by linarith)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    have hy_pos : 0 < y := by linarith
    have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
    have hlog_sqrt : Real.log (Real.sqrt y) ≤ Real.sqrt y := by
      linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    rw [Real.log_sqrt hy_pos.le] at hlog_sqrt
    rw [div_le_div_iff₀ hy_pos hsqrt_pos]
    calc
      Real.log y * Real.sqrt y = (2 * (Real.log y / 2)) * Real.sqrt y := by ring
      _ ≤ (2 * Real.sqrt y) * Real.sqrt y :=
            mul_le_mul_of_nonneg_right (by linarith) hsqrt_pos.le
      _ = 2 * (Real.sqrt y * Real.sqrt y) := by ring
      _ = 2 * y := by rw [Real.mul_self_sqrt hy_pos.le]

private lemma tendsto_log_log_div_log :
    Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) atTop (𝓝 0) :=
  tendsto_log_div_self.comp Real.tendsto_log_atTop

private lemma tendsto_const_div_log (c : ℝ) :
    Tendsto (fun x : ℝ ↦ c / Real.log x) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using
    (tendsto_const_nhds (x := c)).mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)

private lemma hasGrowthExponent_one_div_mul_log_sq {M : ℝ} (hM : 0 < M) :
    Real.HasGrowthExponent (fun x : ℝ ↦ 1 / (M * (Real.log x) ^ 2)) 0 := by
  rw [Real.hasGrowthExponent_iff]
  have hev : ∀ᶠ x : ℝ in atTop,
      Real.log (1 / (M * (Real.log x) ^ 2)) / Real.log x =
        -(Real.log M / Real.log x) - 2 * (Real.log (Real.log x) / Real.log x) := by
    filter_upwards [eventually_gt_atTop (3 : ℝ)] with x hx
    have hlog_gt1 : 1 < Real.log x := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hlog_pos : 0 < Real.log x := by linarith
    rw [one_div, Real.log_inv, Real.log_mul hM.ne' (sq_pos_of_pos hlog_pos).ne', Real.log_pow]
    push_cast
    ring
  refine (tendsto_congr' hev).mpr ?_
  have hlim : Tendsto (fun x : ℝ ↦
      -(Real.log M / Real.log x) - 2 * (Real.log (Real.log x) / Real.log x)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_log (Real.log M)).neg.sub
      (tendsto_log_log_div_log.const_mul 2)
  exact hlim

/-- Conditional on Cramér's conjecture (`Nat.CramersConjecture`), the derivative of the smooth
prime-counting interpolation function has logarithmic growth exponent `η(f') = 0`. -/
theorem hasGrowthExponent_deriv_primeCountingInterp_zero (hcramer : Nat.CramersConjecture) :
    Real.HasGrowthExponent (deriv (primeCountingInterp cramerEps cramerDelta)) 0 := by
  obtain ⟨M, hM_pos, hbound⟩ := eventually_deriv_primeCountingInterp_bounds_of_cramer hcramer
  have hg₁ : Real.HasGrowthExponent (fun x : ℝ ↦ 1 / (M * (Real.log x) ^ 2)) 0 :=
    hasGrowthExponent_one_div_mul_log_sq hM_pos
  have hg₂ : Real.HasGrowthExponent (fun _ : ℝ ↦ (51 / 100 : ℝ)) 0 := by
    rw [Real.hasGrowthExponent_iff]
    exact tendsto_const_div_log (Real.log (51 / 100))
  refine Real.HasGrowthExponent.of_sandwich hg₁ hg₂ ?_ ?_ (hbound.mono fun _ h ↦ h.2)
  · filter_upwards [eventually_gt_atTop (3 : ℝ)] with x hx
    have hlog_gt1 : 1 < Real.log x := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      linarith [Real.exp_one_lt_d9]
    positivity
  · filter_upwards [hbound, eventually_gt_atTop (3 : ℝ)] with x hx hx3
    refine le_trans ?_ hx.1
    obtain ⟨hm2, hlo, _⟩ := mem_Ico_primeSeq_of_three_le hx3.le
    set m := (Nat.floor x).primeCounting
    have hlog_m : 1 < Real.log (primeSeq m : ℝ) := one_lt_log_primeSeq hm2
    have hpm_pos : 0 < (primeSeq m : ℝ) := by
      have : 0 < primeSeq m := Nat.Prime.pos (by rw [primeSeq_def]; exact Nat.prime_nth_prime _)
      exact_mod_cast this
    have hlog_le : Real.log (primeSeq m : ℝ) ≤ Real.log x := Real.log_le_log hpm_pos hlo
    have hsq_le : (Real.log (primeSeq m : ℝ)) ^ 2 ≤ (Real.log x) ^ 2 := by nlinarith
    have hden_pos : 0 < M * (Real.log (primeSeq m : ℝ)) ^ 2 :=
      mul_pos hM_pos (sq_pos_of_pos (by linarith))
    exact one_div_le_one_div_of_le hden_pos (mul_le_mul_of_nonneg_left hsq_le hM_pos.le)

/-- Unconditionally, for any admissible kernel step sequences `(eps, delta)`, the smooth
prime-counting interpolation function `primeCountingInterp eps delta` has logarithmic growth
exponent `η(f) = 1`. -/
theorem hasGrowthExponent_primeCountingInterp_one {eps delta : ℕ → ℝ}
    (heps : ∀ m : ℕ, 2 ≤ m → 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) →
      0 < eps m ∧ eps m < min 1 (1 / (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ))))
    (hdelta : ∀ m : ℕ, 2 ≤ m → 1 / (gapSeq (m - 1) : ℝ) < 1 / (gapSeq m : ℝ) →
      0 < delta m ∧ delta m < 1) :
    Real.HasGrowthExponent (primeCountingInterp eps delta) 1 := by
  have hg₁ : Real.HasGrowthExponent (fun x : ℝ ↦ (Real.log 2 / 2) * (x / Real.log x)) 1 := by
    rw [Real.hasGrowthExponent_iff]
    have hc_pos : 0 < Real.log 2 / 2 := by positivity
    have hev : ∀ᶠ x : ℝ in atTop,
        Real.log ((Real.log 2 / 2) * (x / Real.log x)) / Real.log x =
          Real.log (Real.log 2 / 2) / Real.log x + (1 - Real.log (Real.log x) / Real.log x) := by
      filter_upwards [eventually_gt_atTop (3 : ℝ)] with x hx
      have hlog_gt1 : 1 < Real.log x := by
        rw [Real.lt_log_iff_exp_lt (by linarith)]
        linarith [Real.exp_one_lt_d9]
      have hlog_pos : 0 < Real.log x := by linarith
      rw [Real.log_mul hc_pos.ne' (div_pos (by linarith) hlog_pos).ne',
        Real.log_div (by linarith) hlog_pos.ne', add_div, sub_div, div_self hlog_pos.ne']
    refine (tendsto_congr' hev).mpr ?_
    simpa using (tendsto_const_div_log (Real.log (Real.log 2 / 2))).add
      (tendsto_const_nhds.sub tendsto_log_log_div_log)
  have hg₂ : Real.HasGrowthExponent (fun x : ℝ ↦ 2 * x) 1 := by
    rw [Real.hasGrowthExponent_iff]
    have hev : ∀ᶠ x : ℝ in atTop,
        Real.log (2 * x) / Real.log x = Real.log 2 / Real.log x + 1 := by
      filter_upwards [eventually_gt_atTop (3 : ℝ)] with x hx
      have hlog_gt1 : 1 < Real.log x := by
        rw [Real.lt_log_iff_exp_lt (by linarith)]
        linarith [Real.exp_one_lt_d9]
      have hlog_pos : 0 < Real.log x := by linarith
      rw [Real.log_mul (by norm_num) (by linarith), add_div, div_self hlog_pos.ne']
    refine (tendsto_congr' hev).mpr ?_
    simpa using (tendsto_const_div_log (Real.log 2)).add tendsto_const_nhds
  refine Real.HasGrowthExponent.of_sandwich hg₁ hg₂ ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop (3 : ℝ)] with x hx
    have hlog_gt1 : 1 < Real.log x := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      linarith [Real.exp_one_lt_d9]
    positivity
  · filter_upwards [eventually_ge_atTop (8 : ℝ)] with x hx8
    have hx_nonneg : 0 ≤ x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hfl4 : 4 ≤ Nat.floor x := Nat.le_floor (by norm_num; linarith)
    have hcheb := Chebyshev.pi_ge_of_four_le hfl4
    have hfl_ge : x / 2 ≤ (Nat.floor x : ℝ) := by
      have hlt : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
      linarith
    have hfl_pos : (0 : ℝ) < (Nat.floor x : ℝ) := by linarith
    have hlog_fl_pos : 0 < Real.log (Nat.floor x : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < Nat.floor x))
    have hlog_fl_le : Real.log (Nat.floor x : ℝ) ≤ Real.log x :=
      Real.log_le_log hfl_pos (Nat.floor_le hx_nonneg)
    have hlow : (Real.log 2 / 2) * (x / Real.log x) ≤
        (Nat.floor x : ℝ) * Real.log 2 / Real.log (Nat.floor x : ℝ) := by
      calc
        (Real.log 2 / 2) * (x / Real.log x) = (x / 2) * Real.log 2 / Real.log x := by ring
        _ ≤ (Nat.floor x : ℝ) * Real.log 2 / Real.log x := by
              gcongr
        _ ≤ (Nat.floor x : ℝ) * Real.log 2 / Real.log (Nat.floor x : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hlog_fl_pos hlog_fl_le
    have hfloor_eq := floor_primeCountingInterp_eq_primeCounting heps hdelta hx_nonneg
    have hf_pos := primeCountingInterp_pos_of_nonneg heps hdelta hx_nonneg
    have hpc_le : ((Nat.floor x).primeCounting : ℝ) ≤ primeCountingInterp eps delta x := by
      rw [← hfloor_eq]
      exact Nat.floor_le hf_pos.le
    linarith
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx2
    have hx_nonneg : 0 ≤ x := by linarith
    have hfloor_eq := floor_primeCountingInterp_eq_primeCounting heps hdelta hx_nonneg
    have hf_lt : primeCountingInterp eps delta x < ((Nat.floor x).primeCounting : ℝ) + 1 := by
      rw [← hfloor_eq]
      exact Nat.lt_floor_add_one _
    have hpc_le_floor : ((Nat.floor x).primeCounting : ℝ) ≤ (Nat.floor x : ℝ) + 1 := by
      have hnat : (Nat.floor x).primeCounting ≤ Nat.floor x + 1 := by
        rw [Nat.primeCounting_eq_primeCounting'_succ]
        exact Nat.count_le _
      exact_mod_cast hnat
    have hfloor_le : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx_nonneg
    linarith

/-! ### 3. Main Normality Theorems and Classical Examples -/

/-- Under Cramér's conjecture (`Nat.CramersConjecture`), `primeCountingInterp cramerEps cramerDelta`
is a Champernowne function. -/
theorem primeCountingInterp_isChampernowneFunction (hcramer : Nat.CramersConjecture) :
    Real.IsChampernowneFunction (primeCountingInterp cramerEps cramerDelta) := by
  have heps : ∀ m : ℕ, 2 ≤ m → 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) →
      0 < cramerEps m ∧ cramerEps m < min 1 (1 / (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ))) :=
    fun m _ hgt ↦ ⟨(cramerEps_spec m).1, (cramerEps_spec m).2 hgt⟩
  have hdelta : ∀ m : ℕ, 2 ≤ m → 1 / (gapSeq (m - 1) : ℝ) < 1 / (gapSeq m : ℝ) →
      0 < cramerDelta m ∧ cramerDelta m < 1 :=
    fun m _ _ ↦ cramerDelta_spec m
  have hd_pos : ∀ᶠ x : ℝ in atTop,
      0 < deriv (primeCountingInterp cramerEps cramerDelta) x := by
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx3
    obtain ⟨hm2, hlo, hhi⟩ := mem_Ico_primeSeq_of_three_le hx3
    rw [deriv_primeCountingInterp_of_three_le
      (fun k hk hgt ↦ ⟨(heps k hk hgt).1, lt_of_lt_of_le (heps k hk hgt).2 (min_le_left _ _)⟩)
      hdelta hx3]
    exact gapKernel_pos_on_Icc (by omega)
      (heps (Nat.floor x).primeCounting hm2) (hdelta (Nat.floor x).primeCounting hm2) hlo hhi.le
  exact Real.isChampernowneFunction_of_hasGrowthExponent
    (Eventually.of_forall (differentiable_primeCountingInterp heps hdelta))
    (Eventually.of_forall fun _ _ hxy ↦ (strictMono_primeCountingInterp heps hdelta).monotone hxy)
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hx ↦ primeCountingInterp_pos_of_nonneg heps hdelta hx)
    hd_pos zero_lt_one le_rfl
    (hasGrowthExponent_primeCountingInterp_one heps hdelta)
    ⟨0, hasGrowthExponent_deriv_primeCountingInterp_zero hcramer⟩

/-- **Main Theorem**: Conditional on Cramér's conjecture (`Nat.CramersConjecture`), the base-`g`
prime-counting Copeland–Erdős constant `pcceConstantBase g` is normal in base `g` for every
integer base `g ≥ 2`. -/
theorem pcceConstantBase_isNormal_of_cramersConjecture (hcramer : Nat.CramersConjecture)
    (g : ℕ) [NeZero g] (hg : 2 ≤ g) :
    Real.IsNormalBase g (pcceConstantBase g) := by
  have hchamp := (primeCountingInterp_isChampernowneFunction hcramer).2 g hg
  rw [Real.alphaBase_def, ← pcceConstantBase_eq_concatSeq_floor_interp g
    (fun m _ hgt ↦ ⟨(cramerEps_spec m).1, (cramerEps_spec m).2 hgt⟩)
    (fun m _ _ ↦ cramerDelta_spec m)] at hchamp
  exact hchamp

/-- Conditional on Cramér's conjecture (`Nat.CramersConjecture`), the decimal
prime-counting Copeland–Erdős constant `pcceConstant = 0.0122334444556666...` is normal in
base `10`. -/
theorem pcceConstant_isNormal_of_cramersConjecture (hcramer : Nat.CramersConjecture) :
    Real.IsNormalBase 10 pcceConstant :=
  pcceConstantBase_isNormal_of_cramersConjecture hcramer 10 (by norm_num)

/-- The identity function `x ↦ x` is a Champernowne function. -/
theorem identity_isChampernowneFunction : Real.IsChampernowneFunction id :=
  Real.isChampernowneFunction_id

/-- The square-root function `x ↦ √x` is a Champernowne function. -/
theorem sqrt_isChampernowneFunction : Real.IsChampernowneFunction Real.sqrt :=
  Real.isChampernowneFunction_sqrt

/-- The square-root function `x ↦ √x` has asymptotic logarithmic growth exponent `η(√·) = 1 / 2`. -/
theorem sqrt_hasGrowthExponent_half : Real.HasGrowthExponent Real.sqrt (1 / 2) :=
  Real.hasGrowthExponent_sqrt

/-! ### 4. Riemann-Hypothesis Prime-Gap Discussion Limits -/

/-- Under Cramér's conditional Riemann-hypothesis prime-gap bound (`Nat.CramerRHPrimeGapBound`),
there exists `M > 0` such that for all sufficiently large `x`,
`(M * √(p_{π(⌊x⌋₊)}) * log(p_{π(⌊x⌋₊)}))⁻¹ ≤ deriv (primeCountingInterp cramerEps cramerDelta) x`
and `deriv (primeCountingInterp cramerEps cramerDelta) x ≤ 51 / 100`. -/
theorem eventually_deriv_primeCountingInterp_bounds_of_rh (hrh : Nat.CramerRHPrimeGapBound) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ x : ℝ in atTop,
      (M * Real.sqrt (primeSeq (Nat.floor x).primeCounting : ℝ) *
          Real.log (primeSeq (Nat.floor x).primeCounting : ℝ))⁻¹ ≤
          deriv (primeCountingInterp cramerEps cramerDelta) x ∧
        deriv (primeCountingInterp cramerEps cramerDelta) x ≤ 51 / 100 := by
  obtain ⟨C, hC_pos, hC⟩ := cramerRHPrimeGapBound_iff_gapSeq.mp hrh
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (5 : ℝ)] with x hx5
  have hx3 : 3 ≤ x := by linarith
  obtain ⟨_, hlo, hhi⟩ := mem_Ico_primeSeq_of_three_le hx3
  set m := (Nat.floor x).primeCounting
  have hm3 : 3 ≤ m := three_le_primeCounting_floor_of_five_le hx5
  rw [deriv_primeCountingInterp_of_three_le
    (fun k _ hgt ↦
      ⟨(cramerEps_spec k).1, lt_of_lt_of_le ((cramerEps_spec k).2 hgt) (min_le_left _ _)⟩)
    (fun k _ _ ↦ cramerDelta_spec k) hx3]
  refine ⟨?_, gapKernel_le_fifty_one_hundredths hm3 hlo hhi.le⟩
  refine le_trans ?_ (one_div_two_gapSeq_le_gapKernel hm3 hlo hhi.le)
  have hlog_m : 1 < Real.log (primeSeq m : ℝ) := one_lt_log_primeSeq (by omega)
  have hlog_m1 : 1 < Real.log (primeSeq (m - 1) : ℝ) := one_lt_log_primeSeq (by omega)
  have hpm_le : (primeSeq (m - 1) : ℝ) ≤ (primeSeq m : ℝ) := by
    have hlt := primeSeq_lt_primeSeq_succ (by omega : 1 ≤ m - 1)
    rw [Nat.sub_add_cancel (by omega)] at hlt
    exact_mod_cast hlt.le
  have hsqrt_le : Real.sqrt (primeSeq (m - 1) : ℝ) ≤ Real.sqrt (primeSeq m : ℝ) :=
    Real.sqrt_le_sqrt hpm_le
  have hlog_le : Real.log (primeSeq (m - 1) : ℝ) ≤ Real.log (primeSeq m : ℝ) :=
    Real.log_le_log
      (Nat.cast_pos.mpr (Nat.Prime.pos (by rw [primeSeq_def]; exact Nat.prime_nth_prime _))) hpm_le
  rw [inv_eq_one_div]
  refine le_min ?_ ?_
  · have hg_le := hC m (by omega)
    have hden_pos : 0 < 2 * (gapSeq m : ℝ) := mul_pos (by norm_num) (gapSeq_pos_real m)
    refine one_div_le_one_div_of_le hden_pos ?_
    have hprod_nonneg :
        0 ≤ Real.sqrt (primeSeq m : ℝ) * Real.log (primeSeq m : ℝ) :=
      mul_nonneg (Real.sqrt_nonneg _) (by linarith)
    nlinarith
  · have hg1_le := hC (m - 1) (by omega)
    have hden_pos : 0 < (gapSeq (m - 1) : ℝ) := gapSeq_pos_real (m - 1)
    have hprod_le :
        Real.sqrt (primeSeq (m - 1) : ℝ) * Real.log (primeSeq (m - 1) : ℝ) ≤
          Real.sqrt (primeSeq m : ℝ) * Real.log (primeSeq m : ℝ) :=
      mul_le_mul hsqrt_le hlog_le (by linarith) (Real.sqrt_nonneg _)
    refine one_div_le_one_div_of_le hden_pos ?_
    nlinarith

/-- Explicit Bertrand prime sandwich `x / 2 ≤ p_{π(⌊x⌋₊)} ≤ x` for all `x ≥ 4096`. -/
theorem primeSeq_primeCounting_floor_mem_Icc {x : ℝ} (hx : 4096 ≤ x) :
    (primeSeq (Nat.floor x).primeCounting : ℝ) ∈ Set.Icc (x / 2) x := by
  obtain ⟨_, hlo, _⟩ := mem_Ico_primeSeq_of_three_le (by linarith : 3 ≤ x)
  refine ⟨?_, hlo⟩
  set n := Nat.floor (x / 2)
  have hn_pos : n ≠ 0 := by
    have : 1 ≤ n := Nat.le_floor (by norm_num; linarith)
    omega
  obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n hn_pos
  have hx2_le_p : x / 2 ≤ (p : ℝ) := by
    have hlt : x / 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one (x / 2)
    have hnp' : (n : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hnp
    linarith
  have hp_le_fl : p ≤ Nat.floor x := by
    have h2n_le : 2 * n ≤ Nat.floor x := by
      refine Nat.le_floor ?_
      have hn_le : (n : ℝ) ≤ x / 2 := Nat.floor_le (by linarith)
      push_cast
      linarith
    exact hp2n.trans h2n_le
  have hp_le_pseq : p ≤ primeSeq (Nat.floor x).primeCounting := by
    have hpc_p : p.primeCounting - 1 = Nat.count Nat.Prime p := by
      rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting', Nat.count_succ,
        ite_eq_left hp]
      omega
    have hpc_le : p.primeCounting ≤ (Nat.floor x).primeCounting :=
      Nat.monotone_primeCounting hp_le_fl
    rw [primeSeq_def]
    calc
      p = Nat.nth Nat.Prime (Nat.count Nat.Prime p) := (Nat.nth_count hp).symm
      _ = Nat.nth Nat.Prime (p.primeCounting - 1) := by rw [hpc_p]
      _ ≤ Nat.nth Nat.Prime ((Nat.floor x).primeCounting - 1) :=
            Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.sub_le_sub_right hpc_le 1)
  exact hx2_le_p.trans (by exact_mod_cast hp_le_pseq)

/-- Normalized logarithm of the RH prime-gap lower derivative bound:
`log ((M * √(p_{π(⌊x⌋₊)}) * log(p_{π(⌊x⌋₊)}))⁻¹) / log x`. -/
noncomputable def rhLowerLogRatio (M x : ℝ) : ℝ :=
  Real.log ((M * Real.sqrt (primeSeq (Nat.floor x).primeCounting : ℝ) *
    Real.log (primeSeq (Nat.floor x).primeCounting : ℝ))⁻¹) / Real.log x

/-- Definitional equality for `rhLowerLogRatio`. -/
lemma rhLowerLogRatio_def (M x : ℝ) :
    rhLowerLogRatio M x =
      Real.log ((M * Real.sqrt (primeSeq (Nat.floor x).primeCounting : ℝ) *
        Real.log (primeSeq (Nat.floor x).primeCounting : ℝ))⁻¹) / Real.log x :=
  rfl

/-- Normalized logarithm of the `51 / 100` upper derivative bound:
`log (51 / 100) / log x`. -/
noncomputable def rhUpperLogRatio (x : ℝ) : ℝ :=
  Real.log (51 / 100) / Real.log x

/-- Definitional equality for `rhUpperLogRatio`. -/
lemma rhUpperLogRatio_def (x : ℝ) :
    rhUpperLogRatio x = Real.log (51 / 100) / Real.log x :=
  rfl

private lemma rhLowerLogRatio_eq_of_ge {M x : ℝ} (hM : 0 < M) (hx : 4096 ≤ x) :
    0 < (primeSeq (Nat.floor x).primeCounting : ℝ) ∧
      3 < Real.log (primeSeq (Nat.floor x).primeCounting : ℝ) ∧
      0 < Real.log x ∧
      rhLowerLogRatio M x =
        -(Real.log M + (1 / 2) * Real.log (primeSeq (Nat.floor x).primeCounting : ℝ) +
          Real.log (Real.log (primeSeq (Nat.floor x).primeCounting : ℝ))) / Real.log x := by
  obtain ⟨hp_lo, hp_hi⟩ := primeSeq_primeCounting_floor_mem_Icc hx
  set p := (primeSeq (Nat.floor x).primeCounting : ℝ)
  have hx_pos : 0 < x := by linarith
  have hp_pos : 0 < p := by linarith
  have hlogp_gt : 3 < Real.log p := by
    rw [Real.lt_log_iff_exp_lt hp_pos]
    have hexp3 : Real.exp 3 ≤ (68 / 25 : ℝ) ^ 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 3
    linarith [show (68 / 25 : ℝ) ^ 3 < 2048 by norm_num]
  have hlogp_pos : 0 < Real.log p := by linarith
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlogp_pos (Real.log_le_log hp_pos hp_hi)
  refine ⟨hp_pos, hlogp_gt, hlogx_pos, ?_⟩
  rw [rhLowerLogRatio_def, Real.log_inv,
    Real.log_mul (mul_pos hM (Real.sqrt_pos.mpr hp_pos)).ne' hlogp_pos.ne',
    Real.log_mul hM.ne' (Real.sqrt_pos.mpr hp_pos).ne', Real.log_sqrt hp_pos.le]
  congr 1
  ring

/-- For every `M > 0`, the normalized logarithm of the RH lower derivative bound converges to
`-1 / 2` as `x → ∞`. -/
theorem rhLowerLogRatio_tendsto_neg_half {M : ℝ} (hM : 0 < M) :
    Tendsto (rhLowerLogRatio M) atTop (𝓝 (-(1 / 2))) := by
  have hlo_lim : Tendsto (fun x : ℝ ↦
      -(1 / 2 : ℝ) - Real.log M / Real.log x - Real.log (Real.log x) / Real.log x)
      atTop (𝓝 (-(1 / 2))) := by
    simpa using ((tendsto_const_nhds (x := -(1 / 2 : ℝ))).sub
      (tendsto_const_div_log (Real.log M))).sub tendsto_log_log_div_log
  have hhi_lim : Tendsto (fun x : ℝ ↦
      -(1 / 2 : ℝ) + ((1 / 2) * Real.log 2 - Real.log M) / Real.log x)
      atTop (𝓝 (-(1 / 2))) := by
    simpa using (tendsto_const_nhds (x := -(1 / 2 : ℝ))).add
      (tendsto_const_div_log ((1 / 2) * Real.log 2 - Real.log M))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (4096 : ℝ)] with x hx
    obtain ⟨hp_lo, hp_hi⟩ := primeSeq_primeCounting_floor_mem_Icc hx
    obtain ⟨hp_pos, hlogp_gt, hlogx_pos, hratio_eq⟩ := rhLowerLogRatio_eq_of_ge hM hx
    set p := (primeSeq (Nat.floor x).primeCounting : ℝ)
    have hlogp_pos : 0 < Real.log p := by linarith
    have hlog_le_x : Real.log p ≤ Real.log x := Real.log_le_log hp_pos hp_hi
    have hloglog_le : Real.log (Real.log p) ≤ Real.log (Real.log x) :=
      Real.log_le_log hlogp_pos hlog_le_x
    rw [hratio_eq]
    have hnum_ge :
        (-(1 / 2 : ℝ) - Real.log M / Real.log x - Real.log (Real.log x) / Real.log x) *
          Real.log x ≤ -(Real.log M + (1 / 2) * Real.log p + Real.log (Real.log p)) := by
      have hmul :
          (-(1 / 2 : ℝ) - Real.log M / Real.log x - Real.log (Real.log x) / Real.log x) *
            Real.log x =
          -(Real.log M + (1 / 2) * Real.log x + Real.log (Real.log x)) := by
        field_simp
        ring
      rw [hmul]
      linarith
    exact (le_div_iff₀ hlogx_pos).mpr hnum_ge
  · filter_upwards [eventually_ge_atTop (4096 : ℝ)] with x hx
    obtain ⟨hp_lo, _⟩ := primeSeq_primeCounting_floor_mem_Icc hx
    obtain ⟨_, hlogp_gt, hlogx_pos, hratio_eq⟩ := rhLowerLogRatio_eq_of_ge hM hx
    set p := (primeSeq (Nat.floor x).primeCounting : ℝ)
    have hx_pos : 0 < x := by linarith
    have hloglogp_nonneg : 0 ≤ Real.log (Real.log p) := Real.log_nonneg (by linarith)
    have hlog_ge_half : Real.log x - Real.log 2 ≤ Real.log p := by
      rw [← Real.log_div hx_pos.ne' (by norm_num)]
      exact Real.log_le_log (by positivity) hp_lo
    rw [hratio_eq]
    have hnum_le :
        -(Real.log M + (1 / 2) * Real.log p + Real.log (Real.log p)) ≤
          (-(1 / 2 : ℝ) + ((1 / 2) * Real.log 2 - Real.log M) / Real.log x) * Real.log x := by
      have hmul :
          (-(1 / 2 : ℝ) + ((1 / 2) * Real.log 2 - Real.log M) / Real.log x) * Real.log x =
            -(Real.log M + (1 / 2) * (Real.log x - Real.log 2)) := by
        field_simp
        ring
      rw [hmul]
      linarith
    exact (div_le_iff₀ hlogx_pos).mpr hnum_le

/-- The normalized logarithm of the `51 / 100` upper derivative bound converges to `0` as
`x → ∞`. -/
theorem rhUpperLogRatio_tendsto_zero :
    Tendsto rhUpperLogRatio atTop (𝓝 0) :=
  tendsto_const_div_log (Real.log (51 / 100))

/-- Under Cramér's conditional Riemann-hypothesis prime-gap bound (`Nat.CramerRHPrimeGapBound`),
there exists `M > 0` such that the normalized logarithm
`log (deriv (primeCountingInterp cramerEps cramerDelta) x) / log x` is trapped eventually between
`rhLowerLogRatio M x` (which converges to `-1 / 2`) and `rhUpperLogRatio x` (which converges to
`0`). -/
theorem eventually_rh_log_deriv_sandwich (hrh : Nat.CramerRHPrimeGapBound) :
    ∃ M : ℝ, 0 < M ∧
      Tendsto (rhLowerLogRatio M) atTop (𝓝 (-(1 / 2))) ∧
      Tendsto rhUpperLogRatio atTop (𝓝 0) ∧
      ∀ᶠ x : ℝ in atTop,
        rhLowerLogRatio M x ≤
            Real.log (deriv (primeCountingInterp cramerEps cramerDelta) x) / Real.log x ∧
          Real.log (deriv (primeCountingInterp cramerEps cramerDelta) x) / Real.log x ≤
            rhUpperLogRatio x := by
  obtain ⟨M, hM_pos, hbound⟩ := eventually_deriv_primeCountingInterp_bounds_of_rh hrh
  refine ⟨M, hM_pos, rhLowerLogRatio_tendsto_neg_half hM_pos, rhUpperLogRatio_tendsto_zero, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (4096 : ℝ)] with x hx hx4096
  obtain ⟨hp_lo, _⟩ := primeSeq_primeCounting_floor_mem_Icc hx4096
  set p := (primeSeq (Nat.floor x).primeCounting : ℝ)
  have hx_pos : 0 < x := by linarith
  have hp_pos : 0 < p := by linarith
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hinv_pos : 0 < (M * Real.sqrt p * Real.log p)⁻¹ := by
    have : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
    positivity
  have hd_pos : 0 < deriv (primeCountingInterp cramerEps cramerDelta) x :=
    lt_of_lt_of_le hinv_pos hx.1
  rw [rhLowerLogRatio_def, rhUpperLogRatio_def]
  exact ⟨div_le_div_of_nonneg_right (Real.log_le_log hinv_pos hx.1) hlogx_pos.le,
    div_le_div_of_nonneg_right (Real.log_le_log hd_pos hx.2) hlogx_pos.le⟩

end Papers.arxiv_2309_13520
