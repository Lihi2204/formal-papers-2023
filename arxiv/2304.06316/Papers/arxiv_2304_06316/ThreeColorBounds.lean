module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen W.J. Zhang, Ying Zhong, "Asymptotics
   for k-crank of k-colored partitions", arXiv:2304.06316, https://arxiv.org/abs/2304.06316,
   DOI: https://doi.org/10.1016/j.jmaa.2025.129447. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06316.ThreeColorCrankBounds
public import Papers.arxiv_2304_06316.CircleMethodExplicitBounds
public import Papers.arxiv_2304_06316.CircleMethodTailBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Total $k = 3$ Error Bound, Two-Sided Crank Bounds, and Large-Modulus Log-Subadditivity

This module formalizes the first part of Section 5 of `main.tex`
(`arXiv:2304.06316v1`) under standard Lean axioms:

1. **Total $k = 3$ circle-method error bound (Lemma `\ref{lem-bound-error}`, `L1288–1328`)**:
   - `Papers.«arxiv-2304.06316».crankThreeErrSum`,
     `Papers.«arxiv-2304.06316».crankThreeErrSum_eq`, and
     `Papers.«arxiv-2304.06316».abs_crankThreeErrSum_le`.
2. **Repaired two-sided $k = 3$ crank bounds (`\eqref{b-M-4}`, `\eqref{b-M-3}`, `L1423–1502`)**:
   - `Papers.«arxiv-2304.06316».crankThreeRatioErr`,
     `Papers.«arxiv-2304.06316».crankThreeRatioErr_le`,
     `Papers.«arxiv-2304.06316».prop_three_crank_bounds_large`, and
     `Papers.«arxiv-2304.06316».prop_three_crank_bounds_three`.
3. **Strict log-subadditivity for odd $c \ge 5$ (Theorem `\ref{ineq-sum}`, `L286–294, 1506–1547`)**:
   - `Papers.«arxiv-2304.06316».muThree_subadd_mono`,
     `Papers.«arxiv-2304.06316».eight_rpow_three_halves_lt`, and
     `Papers.«arxiv-2304.06316».kCrankModCount_three_log_subadd_large`.

## Main declarations

- `Papers.«arxiv-2304.06316».crankThreeErrSum`,
  `Papers.«arxiv-2304.06316».crankThreeErrSum_def`,
  `Papers.«arxiv-2304.06316».crankThreeErrSum_eq`,
  `Papers.«arxiv-2304.06316».abs_crankThreeErrSum_le`
- `Papers.«arxiv-2304.06316».crankThreeRatioErr`,
  `Papers.«arxiv-2304.06316».crankThreeRatioErr_def`,
  `Papers.«arxiv-2304.06316».crankThreeRatioErr_le`,
  `Papers.«arxiv-2304.06316».prop_three_crank_bounds_large`,
  `Papers.«arxiv-2304.06316».prop_three_crank_bounds_three`
- `Papers.«arxiv-2304.06316».eight_rpow_three_halves_lt`,
  `Papers.«arxiv-2304.06316».muThree_subadd_mono`,
  `Papers.«arxiv-2304.06316».kCrankModCount_three_log_subadd_large`

## Source correspondence

- `main.tex` (`arXiv:2304.06316v1`):
  - Lemma `\ref{lem-bound-error}` (`L1288–1328`):
    `Papers.«arxiv-2304.06316».crankThreeErrSum`,
    `Papers.«arxiv-2304.06316».abs_crankThreeErrSum_le`.
  - Proposition `\eqref{b-M-4}` and `\eqref{b-M-3}` (`L1423–1502`):
    `Papers.«arxiv-2304.06316».crankThreeRatioErr_le`,
    `Papers.«arxiv-2304.06316».prop_three_crank_bounds_large`,
    `Papers.«arxiv-2304.06316».prop_three_crank_bounds_three`.
  - Theorem `\ref{ineq-sum}` (`L286–294`, `L1506–1547`):
    `Papers.«arxiv-2304.06316».kCrankModCount_three_log_subadd_large`.

## Formalization notes

In `main.tex` (`L1439`, `\eqref{b-R-P}` at `L1446–1448`, and `L1509–1566`), the paper propagates
the erroneous `(8n - 1)^(-9/8)` exponent from Lemma `\ref{lem-bound-p3}` (true exponent is
`-(3/2)`). Consequently:
- Dividing `G_1`, `G_2`, and the `O(n^(1/8))` error by `p_3(n)` yields `n^1` (not `n^(5/8)`)
  and `n^(13/8)` (not `n^(5/4)`) in `crankThreeRatioErr_le`.
- At `L1474`, the paper chooses `y = 3` in `e^x > (1 + x/y)^y`, which yields `n^(3/2 - 5/4) =
  n^(1/4)` (too weak for `n^(13/8)`). Choosing `y = 4` (`e^x > x^4 / 24`) with the same
  `thresholdMc` easily dominates `n^(13/8)`, so `prop_three_crank_bounds_large` (`\eqref{b-M-4}`)
  and `prop_three_crank_bounds_three` (`\eqref{b-M-3}`) hold verbatim.
-/

public section

namespace Papers.arxiv_2304_06316

open Combinatorics Complex Filter Finset
open scoped BigOperators Nat Real Topology

/-! ### 1. Total $k = 3$ Error Decomposition and Lemma `\ref{lem-bound-error}` -/

/-- Total circle-method error remainder
$R_3(a, c, n) := M_3(a, c; n) - \bigl(\frac{p_3(n)}{c} +
\mathrm{Re}(G_1(a, c; n) + G_2(a, c; n))\bigr)$ (`L1434`). -/
noncomputable def crankThreeErrSum (a c n : ℕ) : ℝ :=
  (kCrankModCount 3 (a : ℤ) c n : ℝ) -
    ((coloredPartitionCount 3 n : ℝ) / (c : ℝ) + (crankThreeG1 a c n + crankThreeG2 a c n).re)

/-- Definitional unfolding of `crankThreeErrSum`. -/
theorem crankThreeErrSum_def (a c n : ℕ) :
    crankThreeErrSum a c n =
      (kCrankModCount 3 (a : ℤ) c n : ℝ) -
        ((coloredPartitionCount 3 n : ℝ) / (c : ℝ) +
          (crankThreeG1 a c n + crankThreeG2 a c n).re) := by rfl

private lemma gcd_reduced_odd_ge_three {β c : ℕ} (hc_odd : Odd c) (hβ1 : 1 ≤ β) (hβc : β < c) :
    let g := Nat.gcd β c
    let β₁ := β / g
    let c₁ := c / g
    0 < β₁ ∧ β₁ < c₁ ∧ Nat.Coprime β₁ c₁ ∧ Odd c₁ ∧ 3 ≤ c₁ ∧ c₁ ≤ c := by
  intro g β₁ c₁
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left c hβ1
  have hgb : g ≤ β := Nat.le_of_dvd hβ1 (Nat.gcd_dvd_left β c)
  have hβ1_eq : β₁ * g = β := Nat.div_mul_cancel (Nat.gcd_dvd_left β c)
  have hc1_eq : c₁ * g = c := Nat.div_mul_cancel (Nat.gcd_dvd_right β c)
  have hc1_odd : Odd c₁ := (Nat.odd_mul.mp (hc1_eq.symm ▸ hc_odd)).1
  have hβ1_pos : 0 < β₁ := Nat.div_pos hgb hg_pos
  have hβ1_lt : β₁ < c₁ := by nlinarith
  have hc1_ge3 : 3 ≤ c₁ := by obtain ⟨m, hm⟩ := hc1_odd; omega
  exact ⟨hβ1_pos, hβ1_lt, Nat.coprime_div_gcd_div_gcd hg_pos,
    hc1_odd, hc1_ge3, Nat.div_le_self c g⟩

/-- Exact root-of-unity error decomposition of `crankThreeErrSum a c n` for odd `c` and `n ≥ 1`. -/
theorem crankThreeErrSum_eq (a : ℕ) {c n : ℕ} (hc_odd : Odd c) (hn : 1 ≤ n) :
    crankThreeErrSum a c n =
      (1 / (c : ℝ)) * (∑ β ∈ Finset.Ico 1 c,
        let g := Nat.gcd β c
        let β₁ := β / g
        let c₁ := c / g
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
          (crankS2 3 β₁ c₁ n + crankTerr 3 β₁ c₁ n + crankS1Tail 3 β₁ c₁ n +
            crankS2Tail 3 β₁ c₁ n + crankHatS1Err 3 β₁ c₁ n +
            crankHatS2Err 3 β₁ c₁ n)).re := by
  have hc_pos : 0 < c := hc_odd.pos
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  have horth := kCrankModCount_eq_sum_kCrankRootCoeff 3 (a : ℤ) hc_pos n
  let errFn : ℕ → ℂ := fun β ↦
    let g := Nat.gcd β c; let β₁ := β / g; let c₁ := c / g
    Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
      (crankS2 3 β₁ c₁ n + crankTerr 3 β₁ c₁ n + crankS1Tail 3 β₁ c₁ n +
        crankS2Tail 3 β₁ c₁ n + crankHatS1Err 3 β₁ c₁ n + crankHatS2Err 3 β₁ c₁ n)
  have hsum_split :
      (∑ β ∈ Finset.Ico 1 c,
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
          kCrankRootCoeff 3 ((β : ℝ) / (c : ℝ)) n) =
      (∑ β ∈ Finset.Ico 1 c,
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
          rootSigmaOneMain 3 (β / Nat.gcd β c) (c / Nat.gcd β c) n) +
      (∑ β ∈ Finset.Ico 1 c,
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
          rootSigmaTwoMain 3 (β / Nat.gcd β c) (c / Nat.gcd β c) n) +
      (∑ β ∈ Finset.Ico 1 c, errFn β) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    rw [Finset.mem_Ico] at hβ
    have hred := gcd_reduced_odd_ge_three hc_odd hβ.1 hβ.2
    dsimp only at hred
    set g := Nat.gcd β c; set β₁ := β / g; set c₁ := c / g
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left c hβ.1
    have hratio : (β : ℝ) / (c : ℝ) = (β₁ : ℝ) / (c₁ : ℝ) := by
      have h1 : (β₁ : ℝ) * (g : ℝ) = (β : ℝ) :=
        by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left β c)
      have h2 : (c₁ : ℝ) * (g : ℝ) = (c : ℝ) :=
        by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right β c)
      rw [← h1, ← h2]; field_simp [(Nat.cast_ne_zero.mpr hg_pos.ne'),
        (Nat.cast_ne_zero.mpr (by omega : c₁ ≠ 0))]
    rw [hratio, kCrankRootCoeff_eq_decomp hred.2.2.2.1 hred.1 hred.2.1 hn]
    dsimp only [errFn]; ring
  have hC :
      (kCrankModCount 3 (a : ℤ) c n : ℂ) -
        (((coloredPartitionCount 3 n : ℂ) / (c : ℂ)) +
          (crankThreeG1 a c n + crankThreeG2 a c n)) =
      (1 / (c : ℂ)) * ∑ β ∈ Finset.Ico 1 c, errFn β := by
    push_cast at horth
    rw [horth, hsum_split, crankThreeG1_def, crankThreeG2_def]
    field_simp [hcC]; ring
  have hre := congrArg Complex.re hC
  have hnat : ((coloredPartitionCount 3 n : ℂ) / (c : ℂ)) =
      (((coloredPartitionCount 3 n : ℝ) / (c : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  have h1c : (1 / (c : ℂ)) = (((1 / (c : ℝ) : ℝ) : ℂ)) := by push_cast; rfl
  rw [Complex.sub_re, Complex.add_re, Complex.intCast_re, hnat, Complex.ofReal_re, h1c,
    Complex.re_ofReal_mul] at hre
  simpa [crankThreeErrSum_def, errFn] using hre

private lemma sqrt_pow_four {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ^ 4 = x ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hx]

private lemma two_rpow_one_quarter_lt : (2 : ℝ) ^ (1 / 4 : ℝ) < 1.1893 := by
  have hpow : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 2 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul zero_le_two]; norm_num
  exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by rw [hpow]; norm_num)

private lemma two_rpow_three_quarter_lt : (2 : ℝ) ^ (3 / 4 : ℝ) < 1.6818 := by
  have hpow : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = 8 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul zero_le_two]; norm_num
  exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by rw [hpow]; norm_num)

private lemma exp_two_pi_lt : Real.exp (2 * Real.pi) < 535.7 := by
  have hle : Real.exp (2 * Real.pi) ≤ Real.exp 6 * Real.exp 0.2832 := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [Real.pi_lt_d4])
  have he6 : Real.exp 6 < (2.7182818286 : ℝ) ^ 6 := by
    rw [show Real.exp 6 = Real.exp 1 ^ 6 by rw [← Real.exp_nat_mul]; norm_num]
    exact pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by decide)
  have hb := (abs_sub_le_iff.mp (Real.exp_bound (x := (0.2832 : ℝ)) (by norm_num) (n := 4)
    (by decide))).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hb
  norm_num at hb
  nlinarith [Real.exp_pos 6, Real.exp_pos 0.2832]

private lemma exp_nine_pi_div_four_lt : Real.exp (9 * Real.pi / 4) < 1175.0 := by
  have hle : Real.exp (9 * Real.pi / 4) ≤ Real.exp 7 * Real.exp 0.0686 := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [Real.pi_lt_d4])
  have he7 : Real.exp 7 < (2.7182818286 : ℝ) ^ 7 := by
    rw [show Real.exp 7 = Real.exp 1 ^ 7 by rw [← Real.exp_nat_mul]; norm_num]
    exact pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by decide)
  have hb := (abs_sub_le_iff.mp (Real.exp_bound (x := (0.0686 : ℝ)) (by norm_num) (n := 3)
    (by decide))).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hb
  norm_num at hb
  nlinarith [Real.exp_pos 7, Real.exp_pos 0.0686]

private lemma inv_one_sub_exp_neg_two_pi_div_le {c : ℕ} (hc : 3 ≤ c) :
    (1 - Real.exp (-2 * Real.pi / (c : ℝ)))⁻¹ ≤ (c : ℝ) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  set x : ℝ := 2 * Real.pi / (c : ℝ)
  have hx_pos : 0 < x := div_pos (by positivity) hc_pos
  have hex_pos : 0 < Real.exp x - 1 := by linarith [Real.one_lt_exp_iff.mpr hx_pos]
  have hinv : (1 - Real.exp (-x))⁻¹ = 1 + 1 / (Real.exp x - 1) := by
    rw [Real.exp_neg]; field_simp [(Real.exp_pos x).ne', hex_pos.ne']; ring
  have hdiv : 1 / (Real.exp x - 1) ≤ 1 / x :=
    one_div_le_one_div_of_le hx_pos (by linarith [Real.add_one_le_exp x])
  have h1x : 1 / x = (c : ℝ) / (2 * Real.pi) := by dsimp [x]; field_simp [hc_pos.ne']
  have hpi : (c : ℝ) / (2 * Real.pi) ≤ (c : ℝ) / 6 :=
    div_le_div_of_nonneg_left hc_pos.le (by norm_num) (by linarith [Real.pi_gt_d4])
  rw [show -2 * Real.pi / (c : ℝ) = -x by dsimp [x]; ring, hinv]
  linarith [show (3 : ℝ) ≤ (c : ℝ) from mod_cast hc]

private lemma explicitErrSum_three_le {c n : ℕ} (hc : 3 ≤ c) (hn : 1 ≤ n) :
    explicitErrT4 3 c n + explicitErrT5 3 c n + explicitErrT6 3 c n +
      explicitErrT7 3 c n + explicitErrT8 3 c n + explicitErrT9 3 c n ≤
      (392785.264 * (c : ℝ) + 178.307) * (n : ℝ) ^ (1 / 8 : ℝ) := by
  have hcR : (3 : ℝ) ≤ (c : ℝ) := mod_cast hc
  have hnR : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have hn_neg14 : (n : ℝ) ^ ((2 - ((3 : ℕ) : ℝ)) / 4) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    rw [show (2 - ((3 : ℕ) : ℝ)) / 4 = -(1 / 4 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have hn_pos18 : (n : ℝ) ^ ((4 - ((3 : ℕ) : ℝ)) / 8) = (n : ℝ) ^ (1 / 8 : ℝ) := by
    congr 1; norm_num
  have hn18_nn : 0 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by positivity
  have hn14_nn : 0 ≤ (n : ℝ) ^ ((2 - ((3 : ℕ) : ℝ)) / 4) := by positivity
  have hc_nn : (0 : ℝ) ≤ (c : ℝ) := by positivity
  have h294 : (2 : ℝ) ^ ((((3 : ℕ) : ℝ) + 6) / 4) < 4 * 1.1893 := by
    rw [show ((((3 : ℕ) : ℝ) + 6) / 4) = 2 + (1 / 4 : ℝ) by norm_num,
      Real.rpow_add two_pos, Real.rpow_two]; linarith [two_rpow_one_quarter_lt]
  have h214 : (2 : ℝ) ^ ((((3 : ℕ) : ℝ) - 2) / 4) < 1.1893 := by
    rw [show ((((3 : ℕ) : ℝ) - 2) / 4) = (1 / 4 : ℝ) by norm_num]; exact two_rpow_one_quarter_lt
  have h274 : (2 : ℝ) ^ ((((3 : ℕ) : ℝ) + 4) / 4) < 2 * 1.6818 := by
    rw [show ((((3 : ℕ) : ℝ) + 4) / 4) = 1 + (3 / 4 : ℝ) by norm_num,
      Real.rpow_add two_pos, Real.rpow_one]; linarith [two_rpow_three_quarter_lt]
  have hexp2 : Real.exp (2 * Real.pi + ((3 : ℕ) : ℝ) * Real.pi / 12) < 1175.0 := by
    rw [show 2 * Real.pi + ((3 : ℕ) : ℝ) * Real.pi / 12 = 9 * Real.pi / 4 by
      simp only [Nat.cast_ofNat]; ring]
    exact exp_nine_pi_div_four_lt
  set L : ℝ := (1 + Real.log (((c : ℝ) - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24))
  set I : ℝ := (1 - Real.exp (-2 * Real.pi / (c : ℝ)))⁻¹
  have hden_log : 0 < Real.pi * (1 - Real.pi ^ 2 / 24) := by
    have := Real.pi_gt_d4; have := Real.pi_lt_d4; nlinarith
  have hL_nn : 0 ≤ L := div_nonneg (add_nonneg zero_le_one (Real.log_nonneg (by linarith)))
    hden_log.le
  have hL_lt : L < 0.2704 * (c : ℝ) := one_add_log_div_pi_lt hcR
  have hI_le : I ≤ (c : ℝ) := inv_one_sub_exp_neg_two_pi_div_le hc
  have hI_nn : 0 ≤ I := inv_nonneg.mpr (by
    have : Real.exp (-2 * Real.pi / (c : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) (by linarith))
    linarith)
  have hexp_d : Real.exp (2 * Real.pi) * Real.exp (2 * Real.pi * deltaZero c 3) < 1175.0 := by
    have hdelta : Real.exp (2 * Real.pi * deltaZero c 3) ≤ Real.exp (Real.pi / 4) :=
      Real.exp_le_exp.mpr (by
        calc 2 * Real.pi * deltaZero c 3 ≤ 2 * Real.pi * (1 / 8) :=
              mul_le_mul_of_nonneg_left (deltaZero_three_le (by omega)) (by positivity)
          _ = Real.pi / 4 := by ring)
    calc Real.exp (2 * Real.pi) * Real.exp (2 * Real.pi * deltaZero c 3)
        ≤ Real.exp (2 * Real.pi) * Real.exp (Real.pi / 4) := by gcongr
      _ = Real.exp (9 * Real.pi / 4) := by rw [← Real.exp_add]; congr 1; ring
      _ < 1175.0 := exp_nine_pi_div_four_lt
  have herr_nn : 0 ≤ errFuncGen 3 c := errFuncGen_nonneg (by omega)
  have herr_lt : errFuncGen 3 c < 23.56 * (c : ℝ) + 0.035 := by
    rw [errFuncGen_three_eq]; exact errFunc3_lt hc
  have hc1_nn := constC1_nonneg 3
  have hc1_lt := constC1_three_lt
  have hc2_nn := constC2_nonneg
  have hc2_lt := constC2_lt
  have hcos : |Real.cos (Real.pi / (c : ℝ))| ≤ 1 := Real.abs_cos_le_one _
  have hT4 : explicitErrT4 3 c n ≤ 4350 * (c : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
    rw [explicitErrT4_def]
    have hc_fac : constC1 3 + 2 * (1 + |Real.cos (Real.pi / (c : ℝ))|) * (1 + constC1 3) *
        constC2 ≤ 0.44 := by
      have h1 : 1 + |Real.cos (Real.pi / (c : ℝ))| ≤ 2 := by linarith
      have h2 : 1 + constC1 3 ≤ 1.2 := by linarith
      calc constC1 3 + 2 * (1 + |Real.cos (Real.pi / (c : ℝ))|) * (1 + constC1 3) * constC2
          ≤ 0.2 + 2 * 2 * 1.2 * 0.05 := by gcongr
        _ = 0.44 := by norm_num
    have hrew : (2 : ℝ) ^ ((((3 : ℕ) : ℝ) + 6) / 4) *
        Real.exp (2 * Real.pi + ((3 : ℕ) : ℝ) * Real.pi / 12) *
        (n : ℝ) ^ ((2 - ((3 : ℕ) : ℝ)) / 4) *
        (constC1 3 + 2 * (1 + |Real.cos (Real.pi / (c : ℝ))|) * (1 + constC1 3) * constC2) *
        (1 + Real.log (((c : ℝ) - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24)) =
        ((2 : ℝ) ^ ((((3 : ℕ) : ℝ) + 6) / 4) *
          Real.exp (2 * Real.pi + ((3 : ℕ) : ℝ) * Real.pi / 12) *
          (constC1 3 + 2 * (1 + |Real.cos (Real.pi / (c : ℝ))|) * (1 + constC1 3) * constC2)) *
          L * (n : ℝ) ^ ((2 - ((3 : ℕ) : ℝ)) / 4) := by dsimp [L]; ring
    rw [hrew]
    have hpre : (2 : ℝ) ^ ((((3 : ℕ) : ℝ) + 6) / 4) *
        Real.exp (2 * Real.pi + ((3 : ℕ) : ℝ) * Real.pi / 12) *
        (constC1 3 + 2 * (1 + |Real.cos (Real.pi / (c : ℝ))|) * (1 + constC1 3) * constC2) ≤
        (4 * 1.1893) * 1175.0 * 0.44 := by gcongr
    have hbd : ((4 * 1.1893) * 1175.0 * 0.44) * (0.2704 * (c : ℝ)) ≤ 4350 * (c : ℝ) := by linarith
    calc _ ≤ ((4 * 1.1893) * 1175.0 * 0.44) * (0.2704 * (c : ℝ)) * (n : ℝ) ^ (1 / 8 : ℝ) := by
          gcongr
      _ ≤ 4350 * (c : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_right hbd hn18_nn
  have hT5 : explicitErrT5 3 c n ≤ (120083 * (c : ℝ) + 178.4) * (n : ℝ) ^ (1 / 8 : ℝ) := by
    rw [explicitErrT5_def]
    have hexp1 := exp_two_pi_lt
    have hpre : 8 * (2 : ℝ) ^ ((((3 : ℕ) : ℝ) - 2) / 4) * Real.exp (2 * Real.pi) *
        errFuncGen 3 c ≤ (8 * 1.1893 * 535.7) * (23.56 * (c : ℝ) + 0.035) := by gcongr
    have hnum : (8 * 1.1893 * 535.7 : ℝ) * (23.56 * (c : ℝ) + 0.035) ≤
        120083 * (c : ℝ) + 178.4 := by linarith
    rw [show 8 * (2 : ℝ) ^ ((((3 : ℕ) : ℝ) - 2) / 4) * Real.exp (2 * Real.pi) *
        (n : ℝ) ^ ((2 - ((3 : ℕ) : ℝ)) / 4) * errFuncGen 3 c =
        (8 * (2 : ℝ) ^ ((((3 : ℕ) : ℝ) - 2) / 4) * Real.exp (2 * Real.pi) * errFuncGen 3 c) *
          (n : ℝ) ^ ((2 - ((3 : ℕ) : ℝ)) / 4) by ring]
    exact mul_le_mul (hpre.trans hnum) hn_neg14 hn14_nn (by linarith)
  have hT6 : explicitErrT6 3 c n ≤ 3025 * (c : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
    rw [explicitErrT6_def]
    rw [show 8 * (2 : ℝ) ^ ((((3 : ℕ) : ℝ) - 2) / 4) *
        Real.exp (2 * Real.pi + ((3 : ℕ) : ℝ) * Real.pi / 12) *
        (1 + Real.log (((c : ℝ) - 1) / 2)) * (n : ℝ) ^ ((2 - ((3 : ℕ) : ℝ)) / 4) /
        (Real.pi * (1 - Real.pi ^ 2 / 24)) =
        (8 * (2 : ℝ) ^ ((((3 : ℕ) : ℝ) - 2) / 4) *
          Real.exp (2 * Real.pi + ((3 : ℕ) : ℝ) * Real.pi / 12)) *
          L * (n : ℝ) ^ ((2 - ((3 : ℕ) : ℝ)) / 4) by dsimp [L]; ring]
    have hbd : (8 * 1.1893 * 1175.0) * (0.2704 * (c : ℝ)) ≤ 3025 * (c : ℝ) := by linarith
    calc _ ≤ (8 * 1.1893 * 1175.0) * (0.2704 * (c : ℝ)) * (n : ℝ) ^ (1 / 8 : ℝ) := by gcongr
      _ ≤ 3025 * (c : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_right hbd hn18_nn
  have hT7 : explicitErrT7 3 c n ≤ 22400 * (c : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
    rw [explicitErrT7_def]
    rw [show 16 * (2 : ℝ) ^ ((((3 : ℕ) : ℝ) - 2) / 4) * Real.exp (2 * Real.pi) *
        (n : ℝ) ^ ((2 - ((3 : ℕ) : ℝ)) / 4) *
        (Real.exp (2 * Real.pi * deltaZero c 3) / (1 - Real.exp (-2 * Real.pi / (c : ℝ)))) =
        (16 * (2 : ℝ) ^ ((((3 : ℕ) : ℝ) - 2) / 4) *
          (Real.exp (2 * Real.pi) * Real.exp (2 * Real.pi * deltaZero c 3))) *
          I * (n : ℝ) ^ ((2 - ((3 : ℕ) : ℝ)) / 4) by dsimp [I]; ring]
    have hbd : (16 * 1.1893 * 1175.0) * (c : ℝ) ≤ 22400 * (c : ℝ) := by linarith
    calc _ ≤ (16 * 1.1893 * 1175.0) * (c : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by gcongr
      _ ≤ 22400 * (c : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_right hbd hn18_nn
  have hC3 : (2 : ℝ) ^ ((((3 : ℕ) : ℝ) + 6) / 4) / (((3 : ℕ) : ℝ) + 2) +
      (2 : ℝ) ^ ((((3 : ℕ) : ℝ) + 4) / 4) / ((3 : ℕ) : ℝ) < 2.08 := by
    norm_num at h294 h274 ⊢; linarith
  have hT8 : explicitErrT8 3 c n ≤ 2650 * (c : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
    rw [explicitErrT8_def, hn_pos18]
    rw [show 4 * ((2 : ℝ) ^ ((((3 : ℕ) : ℝ) + 6) / 4) / (((3 : ℕ) : ℝ) + 2) +
        (2 : ℝ) ^ ((((3 : ℕ) : ℝ) + 4) / 4) / ((3 : ℕ) : ℝ)) *
        (1 + Real.log (((c : ℝ) - 1) / 2)) *
        Real.exp (2 * Real.pi + ((3 : ℕ) : ℝ) * Real.pi / 12) * (n : ℝ) ^ (1 / 8 : ℝ) /
        (Real.pi * (1 - Real.pi ^ 2 / 24)) =
        (4 * ((2 : ℝ) ^ ((((3 : ℕ) : ℝ) + 6) / 4) / (((3 : ℕ) : ℝ) + 2) +
          (2 : ℝ) ^ ((((3 : ℕ) : ℝ) + 4) / 4) / ((3 : ℕ) : ℝ)) *
          Real.exp (2 * Real.pi + ((3 : ℕ) : ℝ) * Real.pi / 12)) *
          L * (n : ℝ) ^ (1 / 8 : ℝ) by dsimp [L]; ring]
    have hbd : (4 * 2.08 * 1175.0) * (0.2704 * (c : ℝ)) ≤ 2650 * (c : ℝ) := by linarith
    calc _ ≤ (4 * 2.08 * 1175.0) * (0.2704 * (c : ℝ)) * (n : ℝ) ^ (1 / 8 : ℝ) := by gcongr
      _ ≤ 2650 * (c : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_right hbd hn18_nn
  have hT9 : explicitErrT9 3 c n ≤ 19600 * (c : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
    rw [explicitErrT9_def, hn_pos18]
    rw [show 8 * ((2 : ℝ) ^ ((((3 : ℕ) : ℝ) + 6) / 4) / (((3 : ℕ) : ℝ) + 2) +
        (2 : ℝ) ^ ((((3 : ℕ) : ℝ) + 4) / 4) / ((3 : ℕ) : ℝ)) *
        (Real.exp (2 * Real.pi + 2 * Real.pi * deltaZero c 3) * (n : ℝ) ^ (1 / 8 : ℝ) /
          (1 - Real.exp (-2 * Real.pi / (c : ℝ)))) =
        (8 * ((2 : ℝ) ^ ((((3 : ℕ) : ℝ) + 6) / 4) / (((3 : ℕ) : ℝ) + 2) +
          (2 : ℝ) ^ ((((3 : ℕ) : ℝ) + 4) / 4) / ((3 : ℕ) : ℝ)) *
          (Real.exp (2 * Real.pi) * Real.exp (2 * Real.pi * deltaZero c 3))) *
          I * (n : ℝ) ^ (1 / 8 : ℝ) by dsimp [I]; rw [Real.exp_add]; ring]
    have hbd : (8 * 2.08 * 1175.0) * (c : ℝ) ≤ 19600 * (c : ℝ) := by linarith
    calc _ ≤ (8 * 2.08 * 1175.0) * (c : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by gcongr
      _ ≤ 19600 * (c : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_right hbd hn18_nn
  have hcomb : 172108 * (c : ℝ) + 178.4 ≤ 392785.264 * (c : ℝ) + 178.307 := by linarith
  have hsum_lin : explicitErrT4 3 c n + explicitErrT5 3 c n + explicitErrT6 3 c n +
      explicitErrT7 3 c n + explicitErrT8 3 c n + explicitErrT9 3 c n ≤
      (172108 * (c : ℝ) + 178.4) * (n : ℝ) ^ (1 / 8 : ℝ) := by
    linarith [hT4, hT5, hT6, hT7, hT8, hT9]
  exact hsum_lin.trans (mul_le_mul_of_nonneg_right hcomb hn18_nn)

/-- Lemma `\ref{lem-bound-error}` (`main.tex:1288–1328`): for odd `c ≥ 3` and `n ≥ 1`,
$|R_3(a, c, n)| \le (392785.264 c + 178.307) n^{1/8}$. -/
theorem abs_crankThreeErrSum_le (a : ℕ) {c n : ℕ} (hc_odd : Odd c) (hc : 3 ≤ c) (hn : 1 ≤ n) :
    |crankThreeErrSum a c n| ≤ (392785.264 * (c : ℝ) + 178.307) * (n : ℝ) ^ (1 / 8 : ℝ) := by
  rw [crankThreeErrSum_eq a hc_odd hn, abs_mul]
  have hc_pos : 0 < c := by omega
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  rw [abs_of_pos (by positivity : 0 < 1 / (c : ℝ))]
  let errFn : ℕ → ℂ := fun β ↦
    let g := Nat.gcd β c; let β₁ := β / g; let c₁ := c / g
    Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
      (crankS2 3 β₁ c₁ n + crankTerr 3 β₁ c₁ n + crankS1Tail 3 β₁ c₁ n +
        crankS2Tail 3 β₁ c₁ n + crankHatS1Err 3 β₁ c₁ n + crankHatS2Err 3 β₁ c₁ n)
  have hterm : ∀ β ∈ Finset.Ico 1 c,
      ‖errFn β‖ ≤ (392785.264 * (c : ℝ) + 178.307) * (n : ℝ) ^ (1 / 8 : ℝ) := by
    intro β hβ
    rw [Finset.mem_Ico] at hβ
    have hred := gcd_reduced_odd_ge_three hc_odd hβ.1 hβ.2
    dsimp only at hred
    set g := Nat.gcd β c; set β₁ := β / g; set c₁ := c / g
    have hphase : ‖Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ))‖ = 1 := by
      rw [show -2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ) =
          ((-2 * Real.pi * (a : ℝ) * (β : ℝ) / (c : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    dsimp only [errFn]; rw [norm_mul, hphase, one_mul]
    have ht4 := norm_crankS2_le (k := 3) (by decide) (by decide) hred.2.2.2.1 hred.1 hred.2.1
      hred.2.2.1 hn
    have ht5 := norm_crankTerr_le (k := 3) (by decide) (by decide) hred.2.2.2.1 hred.1 hred.2.1
      hred.2.2.1 hn
    have ht6 := norm_crankS1Tail_le (k := 3) (by decide) (by decide) hred.2.2.2.1 hred.1 hred.2.1
      hred.2.2.1 hn
    have ht7 := norm_crankS2Tail_le (k := 3) (by decide) (by decide) hred.2.2.2.1 hred.1 hred.2.1
      hred.2.2.1 hn
    have ht8 := norm_crankHatS1Err_le (k := 3) (by decide) (by decide) hred.2.2.2.1 hred.1 hred.2.1
      hred.2.2.1 hn
    have ht9 := norm_crankHatS2Err_le (k := 3) (by decide) (by decide) hred.2.2.2.1 hred.1 hred.2.1
      hred.2.2.1 hn
    have hnorm := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ht4 ht5)) ht6)) ht7)) ht8)) ht9)
    have herr := explicitErrSum_three_le hred.2.2.2.2.1 hn
    have hc1c : (c₁ : ℝ) ≤ (c : ℝ) := mod_cast hred.2.2.2.2.2
    have hn18 : 0 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by positivity
    exact hnorm.trans (herr.trans (by gcongr))
  have hsum : |(∑ β ∈ Finset.Ico 1 c, errFn β).re| ≤
      (c : ℝ) * ((392785.264 * (c : ℝ) + 178.307) * (n : ℝ) ^ (1 / 8 : ℝ)) := by
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    have hcard : (((Finset.Ico 1 c).card : ℕ) : ℝ) ≤ (c : ℝ) := by
      exact_mod_cast (by simp : (Finset.Ico 1 c).card ≤ c)
    calc ∑ β ∈ Finset.Ico 1 c, ‖errFn β‖
        ≤ ∑ _β ∈ Finset.Ico 1 c, (392785.264 * (c : ℝ) + 178.307) * (n : ℝ) ^ (1 / 8 : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (((Finset.Ico 1 c).card : ℕ) : ℝ) *
            ((392785.264 * (c : ℝ) + 178.307) * (n : ℝ) ^ (1 / 8 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (c : ℝ) * ((392785.264 * (c : ℝ) + 178.307) * (n : ℝ) ^ (1 / 8 : ℝ)) := by gcongr
  calc (1 / (c : ℝ)) * |(∑ β ∈ Finset.Ico 1 c, errFn β).re|
      ≤ (1 / (c : ℝ)) * ((c : ℝ) * ((392785.264 * (c : ℝ) + 178.307) * (n : ℝ) ^ (1 / 8 : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (392785.264 * (c : ℝ) + 178.307) * (n : ℝ) ^ (1 / 8 : ℝ) := by field_simp [hcR]

/-! ### 2. Repaired Ratio Error and Proposition (`\eqref{b-M-4}`, `\eqref{b-M-3}`) -/

/-- Relative deviation $|M_3(a, c; n) - p_3(n)/c| / p_3(n)$ (`\eqref{R-p3-rat}`, `L1436`). -/
noncomputable def crankThreeRatioErr (a c n : ℕ) : ℝ :=
  |(kCrankModCount 3 (a : ℤ) c n : ℝ) - (coloredPartitionCount 3 n : ℝ) / (c : ℝ)| /
    (coloredPartitionCount 3 n : ℝ)

/-- Definitional unfolding of `crankThreeRatioErr`. -/
theorem crankThreeRatioErr_def (a c n : ℕ) :
    crankThreeRatioErr a c n =
      |(kCrankModCount 3 (a : ℤ) c n : ℝ) - (coloredPartitionCount 3 n : ℝ) / (c : ℝ)| /
        (coloredPartitionCount 3 n : ℝ) := by rfl

private lemma two_mul_deltaZero_three_eq {c : ℕ} (hc : 1 ≤ c) :
    2 * deltaZero c 3 = (1 / 2 - 1 / (c : ℝ)) ^ 2 := by
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [deltaZero_def]; field_simp [hcR]; ring

private lemma one_sub_two_sqrt_two_deltaZero_eq {c : ℕ} (hc : 2 ≤ c) :
    1 - 2 * Real.sqrt (2 * deltaZero c 3) = 2 / (c : ℝ) := by
  have hcR : (2 : ℝ) ≤ (c : ℝ) := mod_cast hc
  have hnn : 0 ≤ 1 / 2 - 1 / (c : ℝ) := by
    have : 1 / (c : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hcR
    linarith
  rw [two_mul_deltaZero_three_eq (by omega), Real.sqrt_sq hnn]; ring

private lemma muThree_mono {m n : ℕ} (hmn : m ≤ n) : muThree m ≤ muThree n := by
  rw [muThree_def, muThree_def]
  have hmnR : (m : ℝ) ≤ (n : ℝ) := mod_cast hmn
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) Real.pi_pos.le

private lemma muThree_two_gt : 6.0835 < muThree 2 := by
  rw [muThree_def]
  have hpi := Real.pi_gt_d6
  have hsq : 1.93649 < Real.sqrt (2 * ((2 : ℕ) : ℝ) - 1 / 4) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  nlinarith [Real.pi_pos]

private lemma inv_one_sub_three_div_muThree_le {n : ℕ} (hn : 2 ≤ n) :
    (1 - 3 / muThree n)⁻¹ < 1.973 := by
  have hmu : 6.0835 < muThree n := lt_of_lt_of_le muThree_two_gt (muThree_mono hn)
  have hdiv : 3 / muThree n < 3 / 6.0835 := div_lt_div_of_pos_left (by norm_num) (by linarith) hmu
  calc (1 - 3 / muThree n)⁻¹ < (1 - 3 / 6.0835)⁻¹ :=
        inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 - 3 / 6.0835) (by linarith)
    _ < 1.973 := by norm_num

private lemma sqrt_eight_lt : Real.sqrt 8 < 2.82843 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Numerical upper bound $8^{3/2} < 22.628$. -/
theorem eight_rpow_three_halves_lt : (8 : ℝ) ^ (3 / 2 : ℝ) < 22.628 := by
  have hpow : (8 : ℝ) ^ (3 / 2 : ℝ) = 8 * Real.sqrt 8 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hpow]; linarith [sqrt_eight_lt]

/-- Repaired relative error bound (`\eqref{b-R-P}`, `main.tex:1446–1448`) for odd `c ≥ 3` and
`n ≥ 2` using the true `(8n - 1)^(-3/2)` scaling of `p_3(n)`. -/
theorem crankThreeRatioErr_le (a : ℕ) {c n : ℕ} (hc_odd : Odd c) (hc : 3 ≤ c) (hn : 2 ≤ n) :
    crankThreeRatioErr a c n ≤
      3.018 * (c : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) * Real.exp ((1 / (c : ℝ) - 1) * muThree n) +
        1.396 * (c : ℝ) * (n : ℝ) *
          Real.exp ((2 * Real.sqrt (2 * deltaZero c 3) - 1) * muThree n) +
        (8.77e6 * (c : ℝ) + 4000) * (n : ℝ) ^ (13 / 8 : ℝ) * Real.exp (-muThree n) := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h8n1 : (0 : ℝ) < 8 * (n : ℝ) - 1 := by linarith
  have hμ_gt : 6.0835 < muThree n := lt_of_lt_of_le muThree_two_gt (muThree_mono hn)
  have hfac_pos : 0 < 1 - 3 / muThree n := by
    have : 3 / muThree n < 3 / 6.0835 := div_lt_div_of_pos_left (by norm_num) (by linarith) hμ_gt
    linarith
  have hp3 := (coloredPartitionCount_three_gt_and_lt hn1).1
  set D : ℝ := 2 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * (1 - 3 / muThree n) * Real.exp (muThree n)
  have hD_pos : 0 < D := by positivity
  have hnum_le :
      |(kCrankModCount 3 (a : ℤ) c n : ℝ) - (coloredPartitionCount 3 n : ℝ) / (c : ℝ)| ≤
        1.0816 * (c : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (n : ℝ) / (8 * (n : ℝ) - 1) *
            Real.exp (muThree n / (c : ℝ)) +
          (c : ℝ) / 2 * Real.sqrt (n : ℝ) / (8 * (n : ℝ) - 1) *
            Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n) +
          (392785.264 * (c : ℝ) + 178.307) * (n : ℝ) ^ (1 / 8 : ℝ) := by
    rw [show (kCrankModCount 3 (a : ℤ) c n : ℝ) - (coloredPartitionCount 3 n : ℝ) / (c : ℝ) =
        (crankThreeG1 a c n + crankThreeG2 a c n).re + crankThreeErrSum a c n by
      rw [crankThreeErrSum_def]; ring]
    have hG := (Complex.abs_re_le_norm _).trans
      (norm_crankThreeG1_add_crankThreeG2_le a hc_odd hc hn1)
    have hE := abs_crankThreeErrSum_le a hc_odd hc hn1
    exact (abs_add_le _ _).trans (by linarith)
  have hdiv_le : crankThreeRatioErr a c n ≤
      (1.0816 * (c : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (n : ℝ) / (8 * (n : ℝ) - 1) *
          Real.exp (muThree n / (c : ℝ)) +
        (c : ℝ) / 2 * Real.sqrt (n : ℝ) / (8 * (n : ℝ) - 1) *
          Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n) +
        (392785.264 * (c : ℝ) + 178.307) * (n : ℝ) ^ (1 / 8 : ℝ)) / D := by
    rw [crankThreeRatioErr_def]
    exact div_le_div₀ (by positivity) hnum_le hD_pos hp3.le
  have hinv_le := inv_one_sub_three_div_muThree_le hn
  have hinv_nn : 0 ≤ (1 - 3 / muThree n)⁻¹ := inv_nonneg.mpr hfac_pos.le
  have hrpow_div : (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) / (8 * (n : ℝ) - 1) =
      Real.sqrt (8 * (n : ℝ) - 1) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h8n1, Real.rpow_one,
      mul_div_cancel_left₀ _ h8n1.ne', Real.sqrt_eq_rpow]
  have hsq_le : Real.sqrt (n : ℝ) * Real.sqrt (8 * (n : ℝ) - 1) ≤ Real.sqrt 8 * (n : ℝ) := by
    calc Real.sqrt (n : ℝ) * Real.sqrt (8 * (n : ℝ) - 1)
        ≤ Real.sqrt (n : ℝ) * Real.sqrt (8 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
      _ = Real.sqrt 8 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num)]; ring
      _ = Real.sqrt 8 * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
  have h8n1_rpow : (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) ≤
      (8 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) :=
    (Real.rpow_le_rpow h8n1.le (by linarith) (by norm_num)).trans_eq
      (Real.mul_rpow (by norm_num) hn_pos.le)
  have hrpow13 : (n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) = (n : ℝ) ^ (13 / 8 : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hexp1 : Real.exp (muThree n / (c : ℝ)) / Real.exp (muThree n) =
      Real.exp ((1 / (c : ℝ) - 1) * muThree n) := by rw [← Real.exp_sub]; congr 1; ring
  have hexp2 : Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n) / Real.exp (muThree n) =
      Real.exp ((2 * Real.sqrt (2 * deltaZero c 3) - 1) * muThree n) := by
    rw [← Real.exp_sub]; congr 1; ring
  have hrpow_pos : 0 < (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos h8n1 _
  have hsq8 := sqrt_eight_lt
  have ht1 : (1.0816 * (c : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (n : ℝ) / (8 * (n : ℝ) - 1) *
        Real.exp (muThree n / (c : ℝ))) / D ≤
      3.018 * (c : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) * Real.exp ((1 / (c : ℝ) - 1) * muThree n) := by
    rw [show (1.0816 * (c : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (n : ℝ) / (8 * (n : ℝ) - 1) *
          Real.exp (muThree n / (c : ℝ))) / D =
        (1.0816 / 2 * (1 - 3 / muThree n)⁻¹) * (c : ℝ) ^ (3 / 2 : ℝ) *
          (Real.sqrt (n : ℝ) * ((8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) / (8 * (n : ℝ) - 1))) *
          (Real.exp (muThree n / (c : ℝ)) / Real.exp (muThree n)) by
      dsimp [D]; field_simp [h8n1.ne', hfac_pos.ne', (Real.exp_pos (muThree n)).ne', hrpow_pos.ne'],
      hrpow_div, hexp1]
    have hc_pow : 0 ≤ (c : ℝ) ^ (3 / 2 : ℝ) := by positivity
    have hexp_nn : 0 ≤ Real.exp ((1 / (c : ℝ) - 1) * muThree n) := (Real.exp_pos _).le
    have hnum : 1.0816 / 2 * 1.973 * Real.sqrt 8 ≤ 3.018 := by linarith
    calc _ ≤ (1.0816 / 2 * 1.973) * (c : ℝ) ^ (3 / 2 : ℝ) * (Real.sqrt 8 * (n : ℝ)) *
          Real.exp ((1 / (c : ℝ) - 1) * muThree n) := by gcongr
      _ = (1.0816 / 2 * 1.973 * Real.sqrt 8) *
            ((c : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) * Real.exp ((1 / (c : ℝ) - 1) * muThree n)) := by ring
      _ ≤ 3.018 * ((c : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) *
            Real.exp ((1 / (c : ℝ) - 1) * muThree n)) :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = _ := by ring
  have ht2 : ((c : ℝ) / 2 * Real.sqrt (n : ℝ) / (8 * (n : ℝ) - 1) *
        Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n)) / D ≤
      1.396 * (c : ℝ) * (n : ℝ) *
        Real.exp ((2 * Real.sqrt (2 * deltaZero c 3) - 1) * muThree n) := by
    rw [show ((c : ℝ) / 2 * Real.sqrt (n : ℝ) / (8 * (n : ℝ) - 1) *
          Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n)) / D =
        (1 / 4 * (1 - 3 / muThree n)⁻¹) * (c : ℝ) *
          (Real.sqrt (n : ℝ) * ((8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) / (8 * (n : ℝ) - 1))) *
          (Real.exp (2 * Real.sqrt (2 * deltaZero c 3) * muThree n) / Real.exp (muThree n)) by
      dsimp [D]; field_simp [h8n1.ne', hfac_pos.ne', (Real.exp_pos (muThree n)).ne', hrpow_pos.ne']
      ring, hrpow_div, hexp2]
    have hexp_nn : 0 ≤ Real.exp ((2 * Real.sqrt (2 * deltaZero c 3) - 1) * muThree n) :=
      (Real.exp_pos _).le
    have hnum : 1 / 4 * 1.973 * Real.sqrt 8 ≤ 1.396 := by linarith
    calc _ ≤ (1 / 4 * 1.973) * (c : ℝ) * (Real.sqrt 8 * (n : ℝ)) *
          Real.exp ((2 * Real.sqrt (2 * deltaZero c 3) - 1) * muThree n) := by gcongr
      _ = (1 / 4 * 1.973 * Real.sqrt 8) *
            ((c : ℝ) * (n : ℝ) *
              Real.exp ((2 * Real.sqrt (2 * deltaZero c 3) - 1) * muThree n)) := by ring
      _ ≤ 1.396 * ((c : ℝ) * (n : ℝ) *
            Real.exp ((2 * Real.sqrt (2 * deltaZero c 3) - 1) * muThree n)) :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = _ := by ring
  have ht3 : ((392785.264 * (c : ℝ) + 178.307) * (n : ℝ) ^ (1 / 8 : ℝ)) / D ≤
      (8.77e6 * (c : ℝ) + 4000) * (n : ℝ) ^ (13 / 8 : ℝ) * Real.exp (-muThree n) := by
    rw [show ((392785.264 * (c : ℝ) + 178.307) * (n : ℝ) ^ (1 / 8 : ℝ)) / D =
        ((392785.264 * (c : ℝ) + 178.307) / 2 * (1 - 3 / muThree n)⁻¹) *
          ((8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) *
          (Real.exp (muThree n))⁻¹ by
      dsimp [D]; field_simp [h8n1.ne', hfac_pos.ne', (Real.exp_pos (muThree n)).ne', hrpow_pos.ne'],
      ← Real.exp_neg]
    have hn_rpow_nn : 0 ≤ (n : ℝ) ^ (13 / 8 : ℝ) := by positivity
    have h1 : (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) ≤
        (8 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (13 / 8 : ℝ) := by
      calc (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)
          ≤ ((8 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) * (n : ℝ) ^ (1 / 8 : ℝ) := by gcongr
        _ = (8 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (13 / 8 : ℝ) := by rw [mul_assoc, hrpow13]
    have h8_32 := eight_rpow_three_halves_lt
    have hnum : (392785.264 * (c : ℝ) + 178.307) / 2 * 1.973 * (8 : ℝ) ^ (3 / 2 : ℝ) ≤
        8.77e6 * (c : ℝ) + 4000 := by
      have hconst : (392785.264 * (c : ℝ) + 178.307) / 2 * 1.973 * (8 : ℝ) ^ (3 / 2 : ℝ) ≤
          (392785.264 * (c : ℝ) + 178.307) / 2 * 1.973 * 22.628 := by gcongr
      linarith
    calc _ ≤ ((392785.264 * (c : ℝ) + 178.307) / 2 * 1.973) *
          ((8 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (13 / 8 : ℝ)) * Real.exp (-muThree n) := by gcongr
      _ = ((392785.264 * (c : ℝ) + 178.307) / 2 * 1.973 * (8 : ℝ) ^ (3 / 2 : ℝ)) *
            ((n : ℝ) ^ (13 / 8 : ℝ) * Real.exp (-muThree n)) := by ring
      _ ≤ (8.77e6 * (c : ℝ) + 4000) * ((n : ℝ) ^ (13 / 8 : ℝ) * Real.exp (-muThree n)) :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = _ := by ring
  rw [add_div, add_div] at hdiv_le
  exact hdiv_le.trans (add_le_add (add_le_add ht1 ht2) ht3)

private lemma thresholdMc_gt {c : ℕ} (hc : 5 ≤ c) :
    2.8e23 * (c : ℝ) ^ 22 < thresholdMc c := by
  have hcR : (5 : ℝ) ≤ (c : ℝ) := mod_cast hc
  have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith
  have hpi := Real.pi_lt_d4
  have hnn : 0 ≤ 1 / 2 - 1 / (c : ℝ) := by
    have : 1 / (c : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hden_eq : Real.pi - 2 * Real.pi * Real.sqrt (1 / (c : ℝ) ^ 2 - 1 / (c : ℝ) + 1 / 4) =
      2 * Real.pi / (c : ℝ) := by
    rw [show 1 / (c : ℝ) ^ 2 - 1 / (c : ℝ) + 1 / 4 = (1 / 2 - 1 / (c : ℝ)) ^ 2 by
      field_simp [hc_pos.ne']; ring, Real.sqrt_sq hnn]; ring
  rw [thresholdMc_def, hden_eq]
  have hnum_lb : (4.0102e6 : ℝ) ^ 4 * (c : ℝ) ^ 10 <
      (4.0102 * 10 ^ 6 * (c : ℝ) ^ ((5 : ℝ) / 2) + 1824.9112 * (c : ℝ)) ^ 4 := by
    have hpow := pow_lt_pow_left₀ (by linarith : 4.0102e6 * (c : ℝ) ^ ((5 : ℝ) / 2) <
      4.0102 * 10 ^ 6 * (c : ℝ) ^ ((5 : ℝ) / 2) + 1824.9112 * (c : ℝ)) (by positivity)
      (by decide : 4 ≠ 0)
    have hmul : (4.0102e6 * (c : ℝ) ^ ((5 : ℝ) / 2)) ^ 4 = (4.0102e6 : ℝ) ^ 4 * (c : ℝ) ^ 10 := by
      rw [mul_pow, ← Real.rpow_natCast ((c : ℝ) ^ ((5 : ℝ) / 2)) 4, ← Real.rpow_mul hc_pos.le]
      norm_num
    linarith
  have hden_ub : (2 * Real.pi / (c : ℝ)) ^ 12 < (6.2832 : ℝ) ^ 12 / (c : ℝ) ^ 12 := by
    rw [div_pow]
    exact div_lt_div_of_pos_right (pow_lt_pow_left₀ (by linarith) (by positivity) (by decide))
      (by positivity)
  have hnum_tot : 2 ^ 3 * 3 ^ 12 * ((4.0102e6 : ℝ) ^ 4 * (c : ℝ) ^ 10) /
      ((6.2832 : ℝ) ^ 12 / (c : ℝ) ^ 12) <
      (2 ^ 3 * 3 ^ 12 * (4.0102 * 10 ^ 6 * (c : ℝ) ^ ((5 : ℝ) / 2) + 1824.9112 * (c : ℝ)) ^ 4) /
        (2 * Real.pi / (c : ℝ)) ^ 12 := by
    calc 2 ^ 3 * 3 ^ 12 * ((4.0102e6 : ℝ) ^ 4 * (c : ℝ) ^ 10) /
          ((6.2832 : ℝ) ^ 12 / (c : ℝ) ^ 12)
        < (2 ^ 3 * 3 ^ 12 *
            (4.0102 * 10 ^ 6 * (c : ℝ) ^ ((5 : ℝ) / 2) + 1824.9112 * (c : ℝ)) ^ 4) /
          ((6.2832 : ℝ) ^ 12 / (c : ℝ) ^ 12) := by gcongr
      _ ≤ (2 ^ 3 * 3 ^ 12 *
            (4.0102 * 10 ^ 6 * (c : ℝ) ^ ((5 : ℝ) / 2) + 1824.9112 * (c : ℝ)) ^ 4) /
          (2 * Real.pi / (c : ℝ)) ^ 12 := by gcongr
  have hrew : (2 ^ 3 * 3 ^ 12 * ((4.0102e6 : ℝ) ^ 4 * (c : ℝ) ^ 10)) /
      ((6.2832 : ℝ) ^ 12 / (c : ℝ) ^ 12) =
      (2 ^ 3 * 3 ^ 12 * (4.0102e6 : ℝ) ^ 4 / (6.2832 : ℝ) ^ 12) * (c : ℝ) ^ 22 := by
    field_simp [hc_pos.ne']
  have hcoeff : (2.8e23 : ℝ) ≤ 2 ^ 3 * 3 ^ 12 * (4.0102e6 : ℝ) ^ 4 / (6.2832 : ℝ) ^ 12 := by
    norm_num
  have hmain : 2.8e23 * (c : ℝ) ^ 22 ≤
      (2 ^ 3 * 3 ^ 12 * ((4.0102e6 : ℝ) ^ 4 * (c : ℝ) ^ 10)) /
        ((6.2832 : ℝ) ^ 12 / (c : ℝ) ^ 12) := by
    rw [hrew]; gcongr
  linarith

private lemma two_sided_of_crankThreeRatioErr_lt {a c n : ℕ} {l u ε : ℝ}
    (hp3_pos : 0 < (coloredPartitionCount 3 n : ℝ))
    (hε : crankThreeRatioErr a c n < ε) (hl : l ≤ 1 / (c : ℝ) - ε) (hu : 1 / (c : ℝ) + ε ≤ u) :
    l * (coloredPartitionCount 3 n : ℝ) < (kCrankModCount 3 (a : ℤ) c n : ℝ) ∧
      (kCrankModCount 3 (a : ℤ) c n : ℝ) < u * (coloredPartitionCount 3 n : ℝ) := by
  rw [crankThreeRatioErr_def, div_lt_iff₀ hp3_pos, abs_sub_lt_iff] at hε
  constructor
  · have h1 : (1 / (c : ℝ) - ε) * (coloredPartitionCount 3 n : ℝ) <
        (kCrankModCount 3 (a : ℤ) c n : ℝ) := by
      rw [sub_mul, one_div, inv_mul_eq_div]; linarith [hε.2]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hl hp3_pos.le) h1
  · have h2 : (kCrankModCount 3 (a : ℤ) c n : ℝ) <
        (1 / (c : ℝ) + ε) * (coloredPartitionCount 3 n : ℝ) := by
      rw [add_mul, one_div, inv_mul_eq_div]; linarith [hε.1]
    exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_right hu hp3_pos.le)

private lemma coloredPartitionCount_three_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < (coloredPartitionCount 3 n : ℝ) := by
  have hlt := (coloredPartitionCount_three_gt_and_lt (by omega : 1 ≤ n)).1
  have hμ : 6.0835 < muThree n := lt_of_lt_of_le muThree_two_gt (muThree_mono hn)
  have h8n1 : 0 < 8 * (n : ℝ) - 1 := by have : (2 : ℝ) ≤ (n : ℝ) := mod_cast hn; linarith
  have hf : 0 < 1 - 3 / muThree n := by
    have : 3 / muThree n < 3 / 6.0835 := div_lt_div_of_pos_left (by norm_num) (by linarith) hμ
    linarith
  exact lt_trans (by positivity) hlt

/-- Repaired Proposition `\eqref{b-M-4}` (`main.tex:1425–1427`): for odd `c ≥ 5` and
`n ≥ thresholdMc c`, $\frac{1}{2c} p_3(n) < M_3(a, c; n) < \frac{3}{2c} p_3(n)$. -/
theorem prop_three_crank_bounds_large (a : ℕ) {c n : ℕ} (hc_odd : Odd c) (hc : 5 ≤ c)
    (hn : thresholdMc c ≤ (n : ℝ)) :
    (1 / (2 * (c : ℝ))) * (coloredPartitionCount 3 n : ℝ) <
        (kCrankModCount 3 (a : ℤ) c n : ℝ) ∧
      (kCrankModCount 3 (a : ℤ) c n : ℝ) <
        (3 / (2 * (c : ℝ))) * (coloredPartitionCount 3 n : ℝ) := by
  have hc3 : 3 ≤ c := by omega
  have hcR : (5 : ℝ) ≤ (c : ℝ) := mod_cast hc
  have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith
  have hn_big : 2.8e23 * (c : ℝ) ^ 22 < (n : ℝ) := lt_of_lt_of_le (thresholdMc_gt hc) hn
  have hn2 : 2 ≤ n := by
    have : (1 : ℝ) ≤ (c : ℝ) ^ 22 := one_le_pow₀ (by linarith)
    exact_mod_cast (by linarith : (2 : ℝ) < (n : ℝ)).le
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hp3_pos := coloredPartitionCount_three_pos hn2
  have hrat := crankThreeRatioErr_le a hc_odd hc3 hn2
  have hdel := one_sub_two_sqrt_two_deltaZero_eq (by omega : 2 ≤ c)
  have hexp_1 : 1 / (c : ℝ) - 1 ≤ -(2 / (c : ℝ)) := by
    have : 3 / (c : ℝ) ≤ 3 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hcR
    linarith [show (1 : ℝ) / (c : ℝ) - 1 + 2 / (c : ℝ) = 3 / (c : ℝ) - 1 by ring]
  have hexp_2 : 2 * Real.sqrt (2 * deltaZero c 3) - 1 = -(2 / (c : ℝ)) := by linarith
  have hμ_nn : 0 ≤ muThree n := by rw [muThree_def]; positivity
  have hle_exp1 : Real.exp ((1 / (c : ℝ) - 1) * muThree n) ≤
      Real.exp (-(2 / (c : ℝ)) * muThree n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hexp_1 hμ_nn)
  have hle_exp3 : Real.exp (-muThree n) ≤ Real.exp (-(2 / (c : ℝ)) * muThree n) := by
    have : 2 / (c : ℝ) ≤ 2 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hcR
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hn_1_le : (n : ℝ) ≤ (n : ℝ) ^ (13 / 8 : ℝ) :=
    (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
      (by norm_num))
  have hcombine : crankThreeRatioErr a c n ≤
      8.78e6 * (c : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (13 / 8 : ℝ) *
        Real.exp (-(2 / (c : ℝ)) * muThree n) := by
    have hc1 : (c : ℝ) ≤ (c : ℝ) ^ (3 / 2 : ℝ) :=
      (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    have hcoeff : 3.018 * (c : ℝ) ^ (3 / 2 : ℝ) + 1.396 * (c : ℝ) + (8.77e6 * (c : ℝ) + 4000) ≤
        8.78e6 * (c : ℝ) ^ (3 / 2 : ℝ) := by linarith
    have hexp_nn : 0 ≤ Real.exp (-(2 / (c : ℝ)) * muThree n) := (Real.exp_pos _).le
    have hc_pow_nn : 0 ≤ (c : ℝ) ^ (3 / 2 : ℝ) := by positivity
    have hn13_nn : 0 ≤ (n : ℝ) ^ (13 / 8 : ℝ) := by positivity
    have h1 : 3.018 * (c : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) *
          Real.exp ((1 / (c : ℝ) - 1) * muThree n) ≤
        3.018 * (c : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (13 / 8 : ℝ) *
          Real.exp (-(2 / (c : ℝ)) * muThree n) := by gcongr
    have h2 : 1.396 * (c : ℝ) * (n : ℝ) *
          Real.exp ((2 * Real.sqrt (2 * deltaZero c 3) - 1) * muThree n) ≤
        1.396 * (c : ℝ) * (n : ℝ) ^ (13 / 8 : ℝ) * Real.exp (-(2 / (c : ℝ)) * muThree n) := by
      rw [hexp_2]; gcongr
    have h3 : (8.77e6 * (c : ℝ) + 4000) * (n : ℝ) ^ (13 / 8 : ℝ) * Real.exp (-muThree n) ≤
        (8.77e6 * (c : ℝ) + 4000) * (n : ℝ) ^ (13 / 8 : ℝ) *
          Real.exp (-(2 / (c : ℝ)) * muThree n) := by gcongr
    calc crankThreeRatioErr a c n
        ≤ (3.018 * (c : ℝ) ^ (3 / 2 : ℝ) + 1.396 * (c : ℝ) + (8.77e6 * (c : ℝ) + 4000)) *
            ((n : ℝ) ^ (13 / 8 : ℝ) * Real.exp (-(2 / (c : ℝ)) * muThree n)) := by
          linarith [hrat, h1, h2, h3]
      _ ≤ (8.78e6 * (c : ℝ) ^ (3 / 2 : ℝ)) *
            ((n : ℝ) ^ (13 / 8 : ℝ) * Real.exp (-(2 / (c : ℝ)) * muThree n)) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = _ := by ring
  set x : ℝ := (2 / (c : ℝ)) * muThree n
  have hx_lb : 2 * Real.pi / (c : ℝ) * Real.sqrt (n : ℝ) ≤ x := by
    dsimp [x]; rw [muThree_def]
    have hsq := Real.sqrt_le_sqrt (by linarith [show (1 : ℝ) ≤ (n : ℝ) from mod_cast hn1] :
      (n : ℝ) ≤ 2 * (n : ℝ) - 1 / 4)
    calc 2 * Real.pi / (c : ℝ) * Real.sqrt (n : ℝ)
        ≤ 2 * Real.pi / (c : ℝ) * Real.sqrt (2 * (n : ℝ) - 1 / 4) := by gcongr
      _ = 2 / (c : ℝ) * (Real.pi * Real.sqrt (2 * (n : ℝ) - 1 / 4)) := by ring
  have hexp_lb : x ^ 4 / 24 ≤ Real.exp x := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (x := x) (by positivity) 4
  have hpi4 : (64 : ℝ) ≤ 16 * Real.pi ^ 4 / 24 := by
    have : (3.1415 : ℝ) ^ 4 ≤ Real.pi ^ 4 :=
      pow_le_pow_left₀ (by norm_num) Real.pi_gt_d4.le 4
    linarith
  have hx4_lb : 64 * (n : ℝ) ^ 2 / (c : ℝ) ^ 4 ≤ Real.exp x := by
    have hpow := pow_le_pow_left₀ (by positivity) hx_lb 4
    rw [mul_pow, div_pow, mul_pow, sqrt_pow_four hn_pos.le] at hpow
    have hpow' : 16 * Real.pi ^ 4 * (n : ℝ) ^ 2 / (c : ℝ) ^ 4 ≤ x ^ 4 := by
      have : (2 : ℝ) ^ 4 * Real.pi ^ 4 / (c : ℝ) ^ 4 * (n : ℝ) ^ 2 =
          16 * Real.pi ^ 4 * (n : ℝ) ^ 2 / (c : ℝ) ^ 4 := by ring
      linarith
    calc 64 * (n : ℝ) ^ 2 / (c : ℝ) ^ 4
        ≤ (16 * Real.pi ^ 4 / 24) * (n : ℝ) ^ 2 / (c : ℝ) ^ 4 := by gcongr
      _ = (16 * Real.pi ^ 4 * (n : ℝ) ^ 2 / (c : ℝ) ^ 4) / 24 := by ring
      _ ≤ x ^ 4 / 24 := div_le_div_of_nonneg_right hpow' (by norm_num)
      _ ≤ Real.exp x := hexp_lb
  have hmain_lt : 1.756e7 * (c : ℝ) ^ (5 / 2 : ℝ) * (n : ℝ) ^ (13 / 8 : ℝ) < Real.exp x := by
    have h2n : (n : ℝ) ^ (3 / 8 : ℝ) * (n : ℝ) ^ (13 / 8 : ℝ) = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_add hn_pos, show (3 / 8 : ℝ) + 13 / 8 = 2 by norm_num, Real.rpow_two]
    have hn38_lb : (2.8e23 : ℝ) ^ (3 / 8 : ℝ) * (c : ℝ) ^ (33 / 4 : ℝ) < (n : ℝ) ^ (3 / 8 : ℝ) := by
      have h1 := Real.rpow_lt_rpow (by positivity) hn_big (by norm_num : (0 : ℝ) < 3 / 8)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (c : ℝ) 22,
        ← Real.rpow_mul hc_pos.le] at h1
      norm_num at h1 ⊢; exact h1
    have hconst : (1.756e7 : ℝ) < 64 * (2.8e23 : ℝ) ^ (3 / 8 : ℝ) := by
      have hpow_lb : (1.0e8 : ℝ) ^ 8 < (2.8e23 : ℝ) ^ 3 := by norm_num
      rw [← Real.rpow_natCast (2.8e23 : ℝ) 3] at hpow_lb
      have hlt := Real.rpow_lt_rpow (by positivity) hpow_lb (by norm_num : (0 : ℝ) < 1 / 8)
      rw [← Real.rpow_natCast (1.0e8 : ℝ) 8, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num)] at hlt
      norm_num at hlt; linarith
    have hc_pow_le : (c : ℝ) ^ (5 / 2 : ℝ) ≤ (c : ℝ) ^ (17 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hsplit_c : (c : ℝ) ^ (33 / 4 : ℝ) / (c : ℝ) ^ 4 = (c : ℝ) ^ (17 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (c : ℝ) 4, ← Real.rpow_sub hc_pos]; norm_num
    calc 1.756e7 * (c : ℝ) ^ (5 / 2 : ℝ) * (n : ℝ) ^ (13 / 8 : ℝ)
        ≤ (64 * (2.8e23 : ℝ) ^ (3 / 8 : ℝ)) * (c : ℝ) ^ (17 / 4 : ℝ) * (n : ℝ) ^ (13 / 8 : ℝ) := by
          gcongr
      _ = 64 * ((2.8e23 : ℝ) ^ (3 / 8 : ℝ) * (c : ℝ) ^ (33 / 4 : ℝ)) * (n : ℝ) ^ (13 / 8 : ℝ) /
            (c : ℝ) ^ 4 := by rw [← hsplit_c]; ring
      _ < 64 * (n : ℝ) ^ (3 / 8 : ℝ) * (n : ℝ) ^ (13 / 8 : ℝ) / (c : ℝ) ^ 4 := by gcongr
      _ = 64 * (n : ℝ) ^ 2 / (c : ℝ) ^ 4 := by rw [mul_assoc 64, h2n]
      _ ≤ Real.exp x := hx4_lb
  have hlt_12c : crankThreeRatioErr a c n < 1 / (2 * (c : ℝ)) := by
    have heq : 8.78e6 * (c : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (13 / 8 : ℝ) *
        Real.exp (-(2 / (c : ℝ)) * muThree n) =
        (1.756e7 * (c : ℝ) ^ (5 / 2 : ℝ) * (n : ℝ) ^ (13 / 8 : ℝ)) /
          (2 * (c : ℝ) * Real.exp x) := by
      have hce : (c : ℝ) ^ (3 / 2 : ℝ) * (c : ℝ) = (c : ℝ) ^ (5 / 2 : ℝ) := by
        calc (c : ℝ) ^ (3 / 2 : ℝ) * (c : ℝ) = (c : ℝ) ^ (3 / 2 : ℝ) * (c : ℝ) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
          _ = (c : ℝ) ^ (5 / 2 : ℝ) := by rw [← Real.rpow_add hc_pos]; norm_num
      have hneg : Real.exp (-(2 / (c : ℝ)) * muThree n) = (Real.exp x)⁻¹ := by
        dsimp [x]; rw [← Real.exp_neg]; congr 1; ring
      rw [hneg]; field_simp [hc_pos.ne', (Real.exp_pos x).ne']; rw [← hce]; ring
    have hlt_frac : (1.756e7 * (c : ℝ) ^ (5 / 2 : ℝ) * (n : ℝ) ^ (13 / 8 : ℝ)) /
        (2 * (c : ℝ) * Real.exp x) < 1 / (2 * (c : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      calc 1.756e7 * (c : ℝ) ^ (5 / 2 : ℝ) * (n : ℝ) ^ (13 / 8 : ℝ) * (2 * (c : ℝ))
          < Real.exp x * (2 * (c : ℝ)) := mul_lt_mul_of_pos_right hmain_lt (by positivity)
        _ = 1 * (2 * (c : ℝ) * Real.exp x) := by ring
    exact lt_of_le_of_lt (hcombine.trans_eq heq) hlt_frac
  exact two_sided_of_crankThreeRatioErr_lt hp3_pos hlt_12c
    (by linarith [show 1 / (c : ℝ) - 1 / (2 * (c : ℝ)) = 1 / (2 * (c : ℝ)) by ring])
    (by linarith [show 1 / (c : ℝ) + 1 / (2 * (c : ℝ)) = 3 / (2 * (c : ℝ)) by ring])

/-- Proposition `\eqref{b-M-3}` (`main.tex:1429–1431`): for `c = 3` and `n ≥ 58`,
$0.0172 \, p_3(n) < M_3(a, 3; n) < 0.6495 \, p_3(n)$. -/
theorem prop_three_crank_bounds_three (a : ℕ) {n : ℕ} (hn : 58 ≤ n) :
    0.0172 * (coloredPartitionCount 3 n : ℝ) < (kCrankModCount 3 (a : ℤ) 3 n : ℝ) ∧
      (kCrankModCount 3 (a : ℤ) 3 n : ℝ) < 0.6495 * (coloredPartitionCount 3 n : ℝ) := by
  have hn2 : 2 ≤ n := by omega
  have hn58 : (58 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hp3_pos := coloredPartitionCount_three_pos hn2
  have hrat := crankThreeRatioErr_le a (by decide : Odd 3) (le_refl 3) hn2
  simp only [Nat.cast_ofNat] at hrat
  have hdel := one_sub_two_sqrt_two_deltaZero_eq (by decide : 2 ≤ 3)
  simp only [Nat.cast_ofNat] at hdel
  have h3 : (3 : ℝ) ^ (3 / 2 : ℝ) < 5.2 := by
    have hsq : ((3 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 27 := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hsq]; norm_num)
  have hsq_rad : 1.412 * Real.sqrt (n : ℝ) ≤ Real.sqrt (2 * (n : ℝ) - 1 / 4) := by
    have h1 : 1.412 ≤ Real.sqrt 1.995 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    calc 1.412 * Real.sqrt (n : ℝ)
        ≤ Real.sqrt 1.995 * Real.sqrt (n : ℝ) := by gcongr
      _ = Real.sqrt (1.995 * (n : ℝ)) := (Real.sqrt_mul (by norm_num) _).symm
      _ ≤ Real.sqrt (2 * (n : ℝ) - 1 / 4) := Real.sqrt_le_sqrt (by linarith)
  have hmu_lb : 4.43 * Real.sqrt (n : ℝ) ≤ muThree n := by
    rw [muThree_def]
    have hpi := Real.pi_gt_d4
    calc 4.43 * Real.sqrt (n : ℝ) ≤ (Real.pi * 1.412) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ = Real.pi * (1.412 * Real.sqrt (n : ℝ)) := by ring
      _ ≤ Real.pi * Real.sqrt (2 * (n : ℝ) - 1 / 4) := by gcongr
  have hsq58 : 7.615 < Real.sqrt (n : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have htermG : (3.018 * (3 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) *
        Real.exp ((1 / (3 : ℝ) - 1) * muThree n) +
      1.396 * (3 : ℝ) * (n : ℝ) *
        Real.exp ((2 * Real.sqrt (2 * deltaZero 3 3) - 1) * muThree n)) < 0.12 := by
    have hexp_eq1 : (1 / (3 : ℝ) - 1) * muThree n = -((2 / 3 : ℝ) * muThree n) := by ring
    have hexp_eq2 : (2 * Real.sqrt (2 * deltaZero 3 3) - 1) * muThree n =
        -((2 / 3 : ℝ) * muThree n) := by
      have : 2 * Real.sqrt (2 * deltaZero 3 3) - 1 = -(2 / 3 : ℝ) := by linarith
      rw [this]; ring
    set y : ℝ := (2 / 3 : ℝ) * muThree n
    have hy_lb : 2.95 * Real.sqrt (n : ℝ) ≤ y := by dsimp [y]; linarith
    have hy4 : 3.15 * (n : ℝ) ^ 2 ≤ Real.exp y := by
      have hexp := Real.pow_div_factorial_le_exp (x := y)
        (by linarith [Real.sqrt_nonneg (n : ℝ), hy_lb]) 4
      have hpow := pow_le_pow_left₀ (by positivity) hy_lb 4
      rw [mul_pow, sqrt_pow_four hn_pos.le] at hpow
      norm_num [Nat.factorial] at hexp hpow ⊢; nlinarith [sq_nonneg (n : ℝ)]
    have hy_pos : 0 < Real.exp y := Real.exp_pos y
    have hcoeff : 3.018 * (3 : ℝ) ^ (3 / 2 : ℝ) + 1.396 * (3 : ℝ) < 19.9 := by linarith
    rw [hexp_eq1, hexp_eq2, Real.exp_neg, show 3.018 * (3 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) *
        (Real.exp y)⁻¹ + 1.396 * (3 : ℝ) * (n : ℝ) * (Real.exp y)⁻¹ =
      (3.018 * (3 : ℝ) ^ (3 / 2 : ℝ) + 1.396 * (3 : ℝ)) * (n : ℝ) / Real.exp y by ring,
      div_lt_iff₀ hy_pos]
    have h19 : 19.9 * (n : ℝ) ≤ 0.12 * (3.15 * (n : ℝ) ^ 2) := by nlinarith
    have h2 : (3.018 * (3 : ℝ) ^ (3 / 2 : ℝ) + 1.396 * (3 : ℝ)) * (n : ℝ) < 19.9 * (n : ℝ) :=
      mul_lt_mul_of_pos_right hcoeff hn_pos
    linarith [mul_le_mul_of_nonneg_left hy4 (by norm_num : (0 : ℝ) ≤ 0.12)]
  have htermE : (8.77e6 * (3 : ℝ) + 4000) * (n : ℝ) ^ (13 / 8 : ℝ) *
      Real.exp (-muThree n) < 0.01 := by
    set z : ℝ := muThree n - 27
    have hz_lb : 0.88 * Real.sqrt (n : ℝ) ≤ z := by
      have : (27 : ℝ) ≤ 3.55 * Real.sqrt (n : ℝ) := by linarith
      dsimp [z]; linarith
    have hz4 : 0.024 * (n : ℝ) ^ 2 ≤ Real.exp z := by
      have hexp := Real.pow_div_factorial_le_exp (x := z)
        (by linarith [Real.sqrt_nonneg (n : ℝ), hz_lb]) 4
      have hpow := pow_le_pow_left₀ (by positivity) hz_lb 4
      rw [mul_pow, sqrt_pow_four hn_pos.le] at hpow
      norm_num [Nat.factorial] at hexp hpow ⊢; nlinarith [sq_nonneg (n : ℝ)]
    have he27 : 5.3e11 < Real.exp 27 := by
      have he1 : 2.71828 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hp : (2.71828 : ℝ) ^ 27 < Real.exp 1 ^ 27 :=
        pow_lt_pow_left₀ he1 (by norm_num) (by decide : 27 ≠ 0)
      rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
    have hn38 : 4.5 ≤ (n : ℝ) ^ (3 / 8 : ℝ) := by
      have hpow : (4.5 : ℝ) ^ 8 ≤ (n : ℝ) ^ 3 :=
        (show (4.5 : ℝ) ^ 8 ≤ 58 ^ 3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hn58 3)
      rw [← Real.rpow_natCast (n : ℝ) 3] at hpow
      have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← Real.rpow_natCast (4.5 : ℝ) 8, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul hn_pos.le] at hr
      norm_num at hr ⊢; exact hr
    have h2n : (n : ℝ) ^ (3 / 8 : ℝ) * (n : ℝ) ^ (13 / 8 : ℝ) = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_add hn_pos, show (3 / 8 : ℝ) + 13 / 8 = 2 by norm_num, Real.rpow_two]
    have hexp_mu : 5.3e11 * (0.024 * (n : ℝ) ^ 2) ≤ Real.exp (muThree n) := by
      rw [show muThree n = 27 + z by dsimp [z]; ring, Real.exp_add]
      nlinarith [Real.exp_pos 27, Real.exp_pos z]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    have hn13_pos : 0 < (n : ℝ) ^ (13 / 8 : ℝ) := by positivity
    have h45 : 4.5 * (n : ℝ) ^ (13 / 8 : ℝ) ≤ (n : ℝ) ^ 2 := by
      calc 4.5 * (n : ℝ) ^ (13 / 8 : ℝ) ≤ (n : ℝ) ^ (3 / 8 : ℝ) * (n : ℝ) ^ (13 / 8 : ℝ) := by
            gcongr
        _ = (n : ℝ) ^ 2 := h2n
    have hnum_lt := mul_lt_mul_of_pos_right
      (by norm_num : (8.77e6 * (3 : ℝ) + 4000) < 0.01 * (5.3e11 * (0.024 * 4.5))) hn13_pos
    have hbound : 0.01 * (5.3e11 * (0.024 * (4.5 * (n : ℝ) ^ (13 / 8 : ℝ)))) ≤
        0.01 * Real.exp (muThree n) := by linarith
    linarith
  exact two_sided_of_crankThreeRatioErr_lt hp3_pos (by linarith : crankThreeRatioErr a 3 n < 0.3161)
    (by norm_num) (by norm_num)

/-! ### 3. Strict Log-Subadditivity for Odd `c ≥ 5` (`n₁, n₂ ≥ M_c`) -/

/-- Concavity monotonicity of `muThree`: for `1 ≤ n₂ ≤ n₁`,
$2 \mu_3(n_2) - \mu_3(2 n_2) \le \mu_3(n_1) + \mu_3(n_2) - \mu_3(n_1 + n_2)$. -/
theorem muThree_subadd_mono {n₁ n₂ : ℕ} (h12 : n₂ ≤ n₁) (hn2 : 1 ≤ n₂) :
    2 * muThree n₂ - muThree (2 * n₂) ≤ muThree n₁ + muThree n₂ - muThree (n₁ + n₂) := by
  have hn2R : (1 : ℝ) ≤ (n₂ : ℝ) := mod_cast hn2
  have hn12R : (n₂ : ℝ) ≤ (n₁ : ℝ) := mod_cast h12
  set a₁ : ℝ := 2 * (n₁ : ℝ) - 1 / 4
  set b₁ : ℝ := 2 * ((n₁ + n₂ : ℕ) : ℝ) - 1 / 4
  set a₂ : ℝ := 2 * (n₂ : ℝ) - 1 / 4
  set b₂ : ℝ := 2 * ((2 * n₂ : ℕ) : ℝ) - 1 / 4
  have ha₂ : 0 < a₂ := by dsimp [a₂]; linarith
  have ha₁ : a₂ ≤ a₁ := by dsimp [a₂, a₁]; linarith
  have hb₁_eq : b₁ - a₁ = 2 * (n₂ : ℝ) := by dsimp [b₁, a₁]; push_cast; ring
  have hb₂_eq : b₂ - a₂ = 2 * (n₂ : ℝ) := by dsimp [b₂, a₂]; push_cast; ring
  have hb₂_le : b₂ ≤ b₁ := by dsimp [b₂, b₁]; push_cast; linarith
  have hsum_pos : 0 < Real.sqrt b₂ + Real.sqrt a₂ :=
    add_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr ha₂)
  have hsum_le : Real.sqrt b₂ + Real.sqrt a₂ ≤ Real.sqrt b₁ + Real.sqrt a₁ :=
    add_le_add (Real.sqrt_le_sqrt hb₂_le) (Real.sqrt_le_sqrt ha₁)
  have hrat1 : Real.sqrt b₁ - Real.sqrt a₁ = 2 * (n₂ : ℝ) / (Real.sqrt b₁ + Real.sqrt a₁) := by
    rw [eq_div_iff (by linarith), mul_comm (Real.sqrt b₁ - _), ← sq_sub_sq,
      Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), hb₁_eq]
  have hrat2 : Real.sqrt b₂ - Real.sqrt a₂ = 2 * (n₂ : ℝ) / (Real.sqrt b₂ + Real.sqrt a₂) := by
    rw [eq_div_iff hsum_pos.ne', mul_comm (Real.sqrt b₂ - _), ← sq_sub_sq,
      Real.sq_sqrt (by linarith), Real.sq_sqrt ha₂.le, hb₂_eq]
  have hdiff_le : Real.sqrt b₁ - Real.sqrt a₁ ≤ Real.sqrt b₂ - Real.sqrt a₂ := by
    rw [hrat1, hrat2]
    exact div_le_div_of_nonneg_left (by positivity) hsum_pos hsum_le
  have hpi := mul_le_mul_of_nonneg_left hdiff_le Real.pi_pos.le
  rw [mul_sub, mul_sub] at hpi
  dsimp only [a₁, b₁, a₂, b₂] at hpi
  rw [← muThree_def, ← muThree_def, ← muThree_def, ← muThree_def] at hpi
  linarith

/-- Theorem `\ref{ineq-sum}` (`main.tex:286–294, 1506–1547`), large-modulus case: for odd `c ≥ 5`,
any `a : ℤ`, and `n₁, n₂ ≥ thresholdMc c`,
$M_3(a, c; n_1) M_3(a, c; n_2) > M_3(a, c; n_1 + n_2)$. -/
theorem kCrankModCount_three_log_subadd_large {c n₁ n₂ : ℕ} (hc_odd : Odd c) (hc : 5 ≤ c) (a : ℤ)
    (hn1 : thresholdMc c ≤ (n₁ : ℝ)) (hn2 : thresholdMc c ≤ (n₂ : ℝ)) :
    kCrankModCount 3 a c n₁ * kCrankModCount 3 a c n₂ > kCrankModCount 3 a c (n₁ + n₂) := by
  have hc_pos : 0 < c := by omega
  let a₀ : ℕ := (a % (c : ℤ)).toNat
  have ha₀_mod : a ≡ (a₀ : ℤ) [ZMOD (c : ℤ)] := by
    have hnn : 0 ≤ a % (c : ℤ) := Int.emod_nonneg a (by omega)
    dsimp only [a₀]; rw [Int.toNat_of_nonneg hnn]
    exact (Int.mod_modEq a (c : ℤ)).symm
  rw [kCrankModCount_congr 3 ha₀_mod n₁, kCrankModCount_congr 3 ha₀_mod n₂,
    kCrankModCount_congr 3 ha₀_mod (n₁ + n₂)]
  suffices hmain : ∀ {m₁ m₂ : ℕ}, m₂ ≤ m₁ → thresholdMc c ≤ (m₁ : ℝ) →
      thresholdMc c ≤ (m₂ : ℝ) →
      kCrankModCount 3 (a₀ : ℤ) c m₁ * kCrankModCount 3 (a₀ : ℤ) c m₂ >
        kCrankModCount 3 (a₀ : ℤ) c (m₁ + m₂) by
    rcases le_total n₂ n₁ with hle | hle
    · exact hmain hle hn1 hn2
    · rw [mul_comm, add_comm]; exact hmain hle hn2 hn1
  intro m₁ m₂ hm12 hm1 hm2
  rw [gt_iff_lt, ← Int.cast_lt (R := ℝ), Int.cast_mul]
  have hcR : (5 : ℝ) ≤ (c : ℝ) := mod_cast hc
  have hc_posR : (0 : ℝ) < (c : ℝ) := by positivity
  have hm2_big : 2.8e23 * (c : ℝ) ^ 22 < (m₂ : ℝ) := lt_of_lt_of_le (thresholdMc_gt hc) hm2
  have hm2_1000 : 1000 ≤ m₂ := by
    have : (1 : ℝ) ≤ (c : ℝ) ^ 22 := one_le_pow₀ (by linarith)
    exact_mod_cast (by linarith : (1000 : ℝ) < (m₂ : ℝ)).le
  have hm1_1000 : 1000 ≤ m₁ := by omega
  have hm2_pos : (0 : ℝ) < (m₂ : ℝ) := by positivity
  have h1m : thresholdMc c ≤ ((m₁ + m₂ : ℕ) : ℝ) :=
    hm1.trans (mod_cast Nat.le_add_right m₁ m₂)
  have hμ1000 : ∀ m : ℕ, 1000 ≤ m → 100 < muThree m := fun m hm ↦ by
    have h1 : 1000 ≤ (m : ℝ) := mod_cast hm
    have hsq : 44 < Real.sqrt (2 * (m : ℝ) - 1 / 4) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    rw [muThree_def]; nlinarith [Real.pi_gt_d4]
  have hM_lb : ∀ {m : ℕ}, 1000 ≤ m → thresholdMc c ≤ (m : ℝ) →
      0.97 / ((c : ℝ) * (8 * (m : ℝ) - 1) ^ (3 / 2 : ℝ)) * Real.exp (muThree m) <
        (kCrankModCount 3 (a₀ : ℤ) c m : ℝ) := fun {m} hm1000 hm_thr ↦ by
    have hB := (prop_three_crank_bounds_large a₀ hc_odd hc hm_thr).1
    have hP := (coloredPartitionCount_three_gt_and_lt (by omega : 1 ≤ m)).1
    have h8m : (0 : ℝ) < 8 * (m : ℝ) - 1 := by
      have : (1000 : ℝ) ≤ (m : ℝ) := mod_cast hm1000; linarith
    have hf : 0.97 < 1 - 3 / muThree m := by
      have : 3 / muThree m < 3 / 100 := div_lt_div_of_pos_left (by norm_num) (by norm_num)
        (hμ1000 m hm1000)
      linarith
    have hrew : 1 / (2 * (c : ℝ)) *
        (2 / (8 * (m : ℝ) - 1) ^ (3 / 2 : ℝ) * (1 - 3 / muThree m) * Real.exp (muThree m)) =
        (1 - 3 / muThree m) / ((c : ℝ) * (8 * (m : ℝ) - 1) ^ (3 / 2 : ℝ)) *
          Real.exp (muThree m) := by ring
    calc 0.97 / ((c : ℝ) * (8 * (m : ℝ) - 1) ^ (3 / 2 : ℝ)) * Real.exp (muThree m)
        ≤ (1 - 3 / muThree m) / ((c : ℝ) * (8 * (m : ℝ) - 1) ^ (3 / 2 : ℝ)) *
            Real.exp (muThree m) := by gcongr
      _ = 1 / (2 * (c : ℝ)) * (2 / (8 * (m : ℝ) - 1) ^ (3 / 2 : ℝ) * (1 - 3 / muThree m) *
            Real.exp (muThree m)) := hrew.symm
      _ < 1 / (2 * (c : ℝ)) * (coloredPartitionCount 3 m : ℝ) := by gcongr
      _ < _ := hB
  have hM1_lb := hM_lb hm1_1000 hm1
  have hM2_lb := hM_lb hm2_1000 hm2
  have hB12 := (prop_three_crank_bounds_large a₀ hc_odd hc h1m).2
  have hP12 := (coloredPartitionCount_three_gt_and_lt (by omega : 1 ≤ m₁ + m₂)).2
  have h8m1 : (0 : ℝ) < 8 * (m₁ : ℝ) - 1 := by
    have : (1000 : ℝ) ≤ (m₁ : ℝ) := mod_cast hm1_1000; linarith
  have h8m2 : (0 : ℝ) < 8 * (m₂ : ℝ) - 1 := by
    have : (1000 : ℝ) ≤ (m₂ : ℝ) := mod_cast hm2_1000; linarith
  have h8m12 : (0 : ℝ) < 8 * ((m₁ + m₂ : ℕ) : ℝ) - 1 := by
    have : (1000 : ℝ) ≤ ((m₁ + m₂ : ℕ) : ℝ) := mod_cast (by omega : 1000 ≤ m₁ + m₂); linarith
  have hf12 : 9 / 7 + 3 / muThree (m₁ + m₂) < 1.32 := by
    have : 3 / muThree (m₁ + m₂) < 3 / 100 := div_lt_div_of_pos_left (by norm_num) (by norm_num)
      (hμ1000 (m₁ + m₂) (by omega))
    linarith
  have hM12_ub : (kCrankModCount 3 (a₀ : ℤ) c (m₁ + m₂) : ℝ) <
      3 * 1.32 / ((c : ℝ) * (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ)) *
        Real.exp (muThree (m₁ + m₂)) := by
    have hrew : 3 / (2 * (c : ℝ)) * (2 / (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ) *
        (9 / 7 + 3 / muThree (m₁ + m₂)) * Real.exp (muThree (m₁ + m₂))) =
        3 * (9 / 7 + 3 / muThree (m₁ + m₂)) /
          ((c : ℝ) * (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ)) *
          Real.exp (muThree (m₁ + m₂)) := by ring
    calc (kCrankModCount 3 (a₀ : ℤ) c (m₁ + m₂) : ℝ)
        < 3 / (2 * (c : ℝ)) * (coloredPartitionCount 3 (m₁ + m₂) : ℝ) := hB12
      _ < 3 / (2 * (c : ℝ)) * (2 / (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ) *
            (9 / 7 + 3 / muThree (m₁ + m₂)) * Real.exp (muThree (m₁ + m₂))) := by gcongr
      _ = 3 * (9 / 7 + 3 / muThree (m₁ + m₂)) /
            ((c : ℝ) * (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ)) *
            Real.exp (muThree (m₁ + m₂)) := hrew
      _ ≤ _ := by gcongr
  have hT_lb : 2.5 * Real.sqrt (m₂ : ℝ) ≤ muThree m₁ + muThree m₂ - muThree (m₁ + m₂) := by
    have hmono := muThree_subadd_mono hm12 (by omega : 1 ≤ m₂)
    have hm2R : (1000 : ℝ) ≤ (m₂ : ℝ) := mod_cast hm2_1000
    have hsq1 : 1.4138 * Real.sqrt (m₂ : ℝ) ≤ Real.sqrt (2 * (m₂ : ℝ) - 1 / 4) := by
      have : 1.4138 ≤ Real.sqrt 1.999 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      calc 1.4138 * Real.sqrt (m₂ : ℝ) ≤ Real.sqrt 1.999 * Real.sqrt (m₂ : ℝ) := by gcongr
        _ = Real.sqrt (1.999 * (m₂ : ℝ)) := (Real.sqrt_mul (by norm_num) _).symm
        _ ≤ Real.sqrt (2 * (m₂ : ℝ) - 1 / 4) := Real.sqrt_le_sqrt (by linarith)
    have hsq2 : Real.sqrt (2 * ((2 * m₂ : ℕ) : ℝ) - 1 / 4) ≤ 2 * Real.sqrt (m₂ : ℝ) := by
      calc Real.sqrt (2 * ((2 * m₂ : ℕ) : ℝ) - 1 / 4)
          ≤ Real.sqrt (4 * (m₂ : ℝ)) := Real.sqrt_le_sqrt (by push_cast; linarith)
        _ = Real.sqrt (2 ^ 2) * Real.sqrt (m₂ : ℝ) := by
            rw [Real.sqrt_mul (by norm_num)]; norm_num
        _ = 2 * Real.sqrt (m₂ : ℝ) := by rw [Real.sqrt_sq zero_le_two]
    have hdiff : 0.8276 * Real.sqrt (m₂ : ℝ) ≤
        2 * Real.sqrt (2 * (m₂ : ℝ) - 1 / 4) - Real.sqrt (2 * ((2 * m₂ : ℕ) : ℝ) - 1 / 4) := by
      linarith
    have hpi : 2.5 ≤ Real.pi * 0.8276 := by linarith [Real.pi_gt_d4]
    calc 2.5 * Real.sqrt (m₂ : ℝ)
        ≤ (Real.pi * 0.8276) * Real.sqrt (m₂ : ℝ) :=
          mul_le_mul_of_nonneg_right hpi (Real.sqrt_nonneg _)
      _ = Real.pi * (0.8276 * Real.sqrt (m₂ : ℝ)) := by ring
      _ ≤ Real.pi * (2 * Real.sqrt (2 * (m₂ : ℝ) - 1 / 4) -
            Real.sqrt (2 * ((2 * m₂ : ℕ) : ℝ) - 1 / 4)) := by gcongr
      _ = 2 * muThree m₂ - muThree (2 * m₂) := by rw [muThree_def, muThree_def]; ring
      _ ≤ muThree m₁ + muThree m₂ - muThree (m₁ + m₂) := hmono
  have hexp_gap : 1.6 * (m₂ : ℝ) ^ 2 * Real.exp (muThree (m₁ + m₂)) ≤
      Real.exp (muThree m₁) * Real.exp (muThree m₂) := by
    have hx : (2.5 : ℝ) ^ 4 * (m₂ : ℝ) ^ 2 / 24 ≤ Real.exp (2.5 * Real.sqrt (m₂ : ℝ)) := by
      have h := Real.pow_div_factorial_le_exp (x := 2.5 * Real.sqrt (m₂ : ℝ)) (by positivity) 4
      rw [mul_pow, sqrt_pow_four hm2_pos.le] at h
      simpa [Nat.factorial] using h
    have h16_le : 1.6 * (m₂ : ℝ) ^ 2 ≤ (2.5 : ℝ) ^ 4 * (m₂ : ℝ) ^ 2 / 24 := by
      have hconst : (1.6 : ℝ) ≤ (2.5 : ℝ) ^ 4 / 24 := by norm_num
      have hsq_nn : (0 : ℝ) ≤ (m₂ : ℝ) ^ 2 := by positivity
      nlinarith
    have h16 : 1.6 * (m₂ : ℝ) ^ 2 ≤ Real.exp (muThree m₁ + muThree m₂ - muThree (m₁ + m₂)) :=
      h16_le.trans (hx.trans (Real.exp_le_exp.mpr hT_lb))
    have hmul := mul_le_mul_of_nonneg_right h16 (Real.exp_pos (muThree (m₁ + m₂))).le
    rwa [← Real.exp_add, sub_add_cancel, Real.exp_add] at hmul
  have h8m1_le : (8 * (m₁ : ℝ) - 1) ^ (3 / 2 : ℝ) ≤ (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow h8m1.le (by push_cast; linarith) (by norm_num)
  have h8m2_le : (8 * (m₂ : ℝ) - 1) ^ (3 / 2 : ℝ) ≤ 22.628 * (m₂ : ℝ) ^ (3 / 2 : ℝ) :=
    (Real.rpow_le_rpow h8m2.le (by linarith) (by norm_num)).trans_eq
      (Real.mul_rpow (by norm_num) hm2_pos.le) |>.trans
      (mul_le_mul_of_nonneg_right eight_rpow_three_halves_lt.le (by positivity))
  have hm2_32 : 60 * (c : ℝ) * (m₂ : ℝ) ^ (3 / 2 : ℝ) < (m₂ : ℝ) ^ 2 := by
    have hm2_12 : (3600 : ℝ) * (c : ℝ) ^ 2 < (m₂ : ℝ) := by
      have hpow20 : (1 : ℝ) ≤ (c : ℝ) ^ 20 := one_le_pow₀ (by linarith)
      have : (c : ℝ) ^ 22 = (c : ℝ) ^ 2 * (c : ℝ) ^ 20 := by ring
      nlinarith [sq_pos_of_pos hc_posR]
    have hm2_sqrt : 60 * (c : ℝ) < Real.sqrt (m₂ : ℝ) := by
      rw [Real.lt_sqrt (by positivity)]; nlinarith
    have hrew : (m₂ : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (m₂ : ℝ) = (m₂ : ℝ) ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm2_pos, show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num,
        Real.rpow_two]
    calc 60 * (c : ℝ) * (m₂ : ℝ) ^ (3 / 2 : ℝ)
        < Real.sqrt (m₂ : ℝ) * (m₂ : ℝ) ^ (3 / 2 : ℝ) := by gcongr
      _ = (m₂ : ℝ) ^ 2 := by rw [mul_comm, hrew]
  have hprod_lb : (0.97 / ((c : ℝ) * (8 * (m₁ : ℝ) - 1) ^ (3 / 2 : ℝ)) * Real.exp (muThree m₁)) *
      (0.97 / ((c : ℝ) * (8 * (m₂ : ℝ) - 1) ^ (3 / 2 : ℝ)) * Real.exp (muThree m₂)) <
      (kCrankModCount 3 (a₀ : ℤ) c m₁ : ℝ) * (kCrankModCount 3 (a₀ : ℤ) c m₂ : ℝ) :=
    mul_lt_mul'' hM1_lb hM2_lb (by positivity) (by positivity)
  have hmid : 3 * 1.32 / ((c : ℝ) * (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ)) *
      Real.exp (muThree (m₁ + m₂)) ≤
      (0.97 / ((c : ℝ) * (8 * (m₁ : ℝ) - 1) ^ (3 / 2 : ℝ)) * Real.exp (muThree m₁)) *
        (0.97 / ((c : ℝ) * (8 * (m₂ : ℝ) - 1) ^ (3 / 2 : ℝ)) * Real.exp (muThree m₂)) := by
    rw [show 3 * 1.32 / ((c : ℝ) * (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ)) *
          Real.exp (muThree (m₁ + m₂)) =
        (3 * 1.32 * Real.exp (muThree (m₁ + m₂))) /
          ((c : ℝ) * (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ)) by ring,
      show (0.97 / ((c : ℝ) * (8 * (m₁ : ℝ) - 1) ^ (3 / 2 : ℝ)) * Real.exp (muThree m₁)) *
          (0.97 / ((c : ℝ) * (8 * (m₂ : ℝ) - 1) ^ (3 / 2 : ℝ)) * Real.exp (muThree m₂)) =
        (0.97 * 0.97 * (Real.exp (muThree m₁) * Real.exp (muThree m₂))) /
          ((c : ℝ) ^ 2 * (8 * (m₁ : ℝ) - 1) ^ (3 / 2 : ℝ) * (8 * (m₂ : ℝ) - 1) ^ (3 / 2 : ℝ)) by
        ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hcoef : 3 * 1.32 * (22.628 * (c : ℝ) * (m₂ : ℝ) ^ (3 / 2 : ℝ)) ≤
        0.97 * 0.97 * (1.6 * (m₂ : ℝ) ^ 2) := by
      have hm2_nn : 0 ≤ (m₂ : ℝ) ^ (3 / 2 : ℝ) := by positivity
      calc 3 * 1.32 * (22.628 * (c : ℝ) * (m₂ : ℝ) ^ (3 / 2 : ℝ))
          = (3 * 1.32 * 22.628) * ((c : ℝ) * (m₂ : ℝ) ^ (3 / 2 : ℝ)) := by ring
        _ ≤ (0.97 * 0.97 * 1.6 * 60) * ((c : ℝ) * (m₂ : ℝ) ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (0.97 * 0.97 * 1.6) * (60 * (c : ℝ) * (m₂ : ℝ) ^ (3 / 2 : ℝ)) := by ring
        _ ≤ (0.97 * 0.97 * 1.6) * (m₂ : ℝ) ^ 2 := by gcongr
        _ = 0.97 * 0.97 * (1.6 * (m₂ : ℝ) ^ 2) := by ring
    calc 3 * 1.32 * Real.exp (muThree (m₁ + m₂)) *
          ((c : ℝ) ^ 2 * (8 * (m₁ : ℝ) - 1) ^ (3 / 2 : ℝ) * (8 * (m₂ : ℝ) - 1) ^ (3 / 2 : ℝ))
        ≤ 3 * 1.32 * Real.exp (muThree (m₁ + m₂)) *
            ((c : ℝ) ^ 2 * (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ) *
              (22.628 * (m₂ : ℝ) ^ (3 / 2 : ℝ))) := by gcongr
      _ = (3 * 1.32 * (22.628 * (c : ℝ) * (m₂ : ℝ) ^ (3 / 2 : ℝ))) *
            (Real.exp (muThree (m₁ + m₂)) *
              ((c : ℝ) * (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ))) := by ring
      _ ≤ (0.97 * 0.97 * (1.6 * (m₂ : ℝ) ^ 2)) *
            (Real.exp (muThree (m₁ + m₂)) *
              ((c : ℝ) * (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ))) := by gcongr
      _ = 0.97 * 0.97 * (1.6 * (m₂ : ℝ) ^ 2 * Real.exp (muThree (m₁ + m₂))) *
            ((c : ℝ) * (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ)) := by ring
      _ ≤ 0.97 * 0.97 * (Real.exp (muThree m₁) * Real.exp (muThree m₂)) *
            ((c : ℝ) * (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ)) := by gcongr
  linarith

end Papers.arxiv_2304_06316
