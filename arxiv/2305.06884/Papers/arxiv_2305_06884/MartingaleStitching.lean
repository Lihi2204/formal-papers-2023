module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shubhanshu Shekhar, Ziyu Xu, Zachary C. Lipton, Pierre J. Liang, and Aaditya Ramdas,
"Risk-limiting Financial Audits via Weighted Sampling without Replacement", arXiv:2305.06884 (v1),
https://arxiv.org/abs/2305.06884. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Probability.Martingale.MaximalAzuma
public import PaperLib.Statistics.Sequential.ConfidenceSequence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Martingale Stitching and Howard et al. (2021) Eq. (11)

This module formalizes the geometric dyadic-epoch stitching proof of the time-uniform iterated
logarithm boundary crossing inequality of Howard, Ramdas, McAuliffe, and Sekhon (2021, Eq. (11)),
invoked in Appendix B.2 of `arXiv:2305.06884v1`, proved
unconditionally under standard Lean axioms:

- **Boundary (`howardBound`)**:
  `howardBound t δ = 1.7 * √(t * (log (log (2 * t)) + 0.72 * log (10.4 / δ)))`.
- **Zeta(7/5) partial-sum bound and `log 2` calibration**:
  calculus bound `n ^ (-7/5) ≤ (5/2) * ((n - 1/2) ^ (-2/5) - (n + 1/2) ^ (-2/5))` for `2 ≤ n`,
  telescoping over `n ≥ 6` plus 5th-power bounds at `n = 2, 3, 4, 5` giving
  `∑ n ∈ Finset.Icc 1 M, n ^ (-7/5) < 3109 / 1000`, and
  `2 * (3109 / 1000) / (log 2) ^ (7/5) < 10.4`.
- **Dyadic-epoch chord domination**:
  for `stitchingKappa = √((3 + 2 * √2) / (2 * √2))` and `2^k ≤ t ≤ 2^(k + 1)` with
  `epochLevel δ k = (7/5) * log (k + 1) + log (2 * (3109 / 1000) / δ)`, the secant chord
  `epochIntercept k L + epochSlope k L * t` satisfies `2 * a_k * b_k = L`, lies below
  `stitchingKappa * √(t * L)`, and is bounded above by `howardBound t δ`.
- **Conditional Hoeffding bound and Eq. (11) crossing inequalities**:
  conditional `1`-sub-Gaussian MGF bound `condExp_exp_mul_le_of_mem_Icc_width_le_two` for
  increments in predictable `[a_n, b_n]` of width `≤ 2`, one-sided (`< δ / 2`) and two-sided
  (`< δ`) inequalities (`martingale_howard_eq11_one_sided`, `martingale_howard_eq11_abs`),
  unit-bounded and `Martingale` specializations, and a fair-coin witness on `Bool`.

## Main declarations

- `Papers.arxiv_2305_06884.howardBound`, `Papers.arxiv_2305_06884.howardBound_def`,
  `Papers.arxiv_2305_06884.howardBound_zero`, `Papers.arxiv_2305_06884.howardBound_nonneg`.
- `Papers.arxiv_2305_06884.sum_Icc_one_rpow_neg_seven_fifths_lt`,
  `Papers.arxiv_2305_06884.stitchingKappa`, `Papers.arxiv_2305_06884.epochLevel`,
  `Papers.arxiv_2305_06884.epochIntercept`, `Papers.arxiv_2305_06884.epochSlope`.
- `Papers.arxiv_2305_06884.condExp_exp_mul_le_of_mem_Icc_width_le_two`,
  `Papers.arxiv_2305_06884.martingale_howard_eq11_one_sided`,
  `Papers.arxiv_2305_06884.martingale_howard_eq11_abs`,
  `Papers.arxiv_2305_06884.martingale_howard_eq11_abs_of_ae_abs_le_one`,
  `Papers.arxiv_2305_06884.martingale_howard_eq11_abs_of_martingale`,
  `Papers.arxiv_2305_06884.exists_nontrivial_martingale_howard_eq11_witness`.

## Source correspondence

From `tex/appendix.tex`, Section B.2
(`\label{proof:control-variates-1}`, lines 68–77), citing Howard et al. (2021), Eq. (11):

- Display Eq. (11) (lines 73–76): `howardBound`, `martingale_howard_eq11_one_sided`,
  `martingale_howard_eq11_abs`, `martingale_howard_eq11_abs_of_ae_abs_le_one`,
  `martingale_howard_eq11_abs_of_martingale`.

## Formalization Notes

None for Eq. (11) itself.
-/

@[expose] public section

namespace Papers.arxiv_2305_06884

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section

/-! ### 1. The Howard et al. (2021) Eq. (11) boundary -/

/-- The time-uniform iterated-logarithm boundary
`1.7 * √(t * (log (log (2 * t)) + 0.72 * log (10.4 / δ)))` from Howard et al. (2021),
Eq. (11). -/
def howardBound (t : ℕ) (δ : ℝ) : ℝ :=
  (17 / 10 : ℝ) * Real.sqrt ((t : ℝ) *
    (Real.log (Real.log (2 * (t : ℝ))) + (72 / 100 : ℝ) * Real.log ((104 / 10 : ℝ) / δ)))

/-- Definitional formula for `howardBound`. -/
@[grind =]
lemma howardBound_def (t : ℕ) (δ : ℝ) :
    howardBound t δ = (17 / 10 : ℝ) * Real.sqrt ((t : ℝ) *
      (Real.log (Real.log (2 * (t : ℝ))) + (72 / 100 : ℝ) * Real.log ((104 / 10 : ℝ) / δ))) :=
  rfl

/-- At `t = 0`, `howardBound 0 δ` equals `0`. -/
@[simp, grind =]
lemma howardBound_zero (δ : ℝ) : howardBound 0 δ = 0 := by
  simp [howardBound]

/-- `howardBound t δ` is always nonnegative. -/
lemma howardBound_nonneg (t : ℕ) (δ : ℝ) : 0 ≤ howardBound t δ := by
  dsimp only [howardBound]; positivity

/-! ### 2. Zeta(7/5) partial-sum bound and `log 2` calibration -/

private lemma rpow_neg_seven_fifths_le_diff {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (-(7 / 5 : ℝ)) ≤
      (5 / 2 : ℝ) * (((n : ℝ) - 1 / 2) ^ (-(2 / 5 : ℝ)) -
        ((n : ℝ) + 1 / 2) ^ (-(2 / 5 : ℝ))) := by
  let φ : ℝ → ℝ := fun u ↦ ((n : ℝ) - u) ^ (-(2 / 5 : ℝ)) -
    ((n : ℝ) + u) ^ (-(2 / 5 : ℝ)) - (4 / 5 : ℝ) * u * (n : ℝ) ^ (-(7 / 5 : ℝ))
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hsub_pos : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < (n : ℝ) - u := fun u hu ↦ by linarith [hu.2]
  have hadd_pos : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < (n : ℝ) + u := fun u hu ↦ by linarith [hu.1]
  have hcont : ContinuousOn φ (Set.Icc (0 : ℝ) (1 / 2)) := by
    refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_)
      ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)
    · exact (continuousOn_const.sub continuousOn_id).rpow_const fun u hu ↦
        Or.inl (hsub_pos u hu).ne'
    · exact (continuousOn_const.add continuousOn_id).rpow_const fun u hu ↦
        Or.inl (hadd_pos u hu).ne'
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt φ ((2 / 5 : ℝ) * (((n : ℝ) - u) ^ (-(7 / 5 : ℝ)) +
        ((n : ℝ) + u) ^ (-(7 / 5 : ℝ)) - 2 * (n : ℝ) ^ (-(7 / 5 : ℝ)))) u := by
    intro u hu
    have hu_icc : u ∈ Set.Icc (0 : ℝ) (1 / 2) := Set.Ioo_subset_Icc_self hu
    have hd_sub : HasDerivAt (fun x ↦ ((n : ℝ) - x) ^ (-(2 / 5 : ℝ)))
        ((-1) * -(2 / 5 : ℝ) * ((n : ℝ) - u) ^ (-(2 / 5 : ℝ) - 1)) u :=
      ((hasDerivAt_id u).const_sub (n : ℝ)).rpow_const (Or.inl (hsub_pos u hu_icc).ne')
    have hd_add : HasDerivAt (fun x ↦ ((n : ℝ) + x) ^ (-(2 / 5 : ℝ)))
        (1 * -(2 / 5 : ℝ) * ((n : ℝ) + u) ^ (-(2 / 5 : ℝ) - 1)) u :=
      ((hasDerivAt_id u).const_add (n : ℝ)).rpow_const (Or.inl (hadd_pos u hu_icc).ne')
    have hd_lin : HasDerivAt (fun x ↦ (4 / 5 : ℝ) * x * (n : ℝ) ^ (-(7 / 5 : ℝ)))
        ((4 / 5 : ℝ) * (n : ℝ) ^ (-(7 / 5 : ℝ))) u := by
      simpa using ((hasDerivAt_id u).const_mul (4 / 5 : ℝ)).mul_const ((n : ℝ) ^ (-(7 / 5 : ℝ)))
    have hexp : -(2 / 5 : ℝ) - 1 = -(7 / 5 : ℝ) := by norm_num
    convert (hd_sub.sub hd_add).sub hd_lin using 1
    rw [hexp]; ring
  have hdiff : DifferentiableOn ℝ φ (interior (Set.Icc (0 : ℝ) (1 / 2))) := fun u hu ↦ by
    rw [interior_Icc] at hu; exact (hderiv u hu).differentiableAt.differentiableWithinAt
  have hnn : ∀ u ∈ interior (Set.Icc (0 : ℝ) (1 / 2)), 0 ≤ deriv φ u := fun u hu ↦ by
    rw [interior_Icc] at hu; rw [(hderiv u hu).deriv]
    have hu_icc : u ∈ Set.Icc (0 : ℝ) (1 / 2) := Set.Ioo_subset_Icc_self hu
    have hs_pos : 0 < (n : ℝ) - u := hsub_pos u hu_icc
    have ha_pos : 0 < (n : ℝ) + u := hadd_pos u hu_icc
    let A : ℝ := ((n : ℝ) - u) ^ (-(7 / 5 : ℝ))
    let B : ℝ := ((n : ℝ) + u) ^ (-(7 / 5 : ℝ))
    have hA_pos : 0 < A := Real.rpow_pos_of_pos hs_pos _
    have hB_pos : 0 < B := Real.rpow_pos_of_pos ha_pos _
    have hAMGM : 2 * Real.sqrt (A * B) ≤ A + B := by
      have hsq : 0 ≤ (Real.sqrt A - Real.sqrt B) ^ 2 := sq_nonneg _
      rw [Real.sqrt_mul hA_pos.le]
      nlinarith [Real.sq_sqrt hA_pos.le, Real.sq_sqrt hB_pos.le]
    have hmul : A * B = ((n : ℝ) ^ 2 - u ^ 2) ^ (-(7 / 5 : ℝ)) := by
      dsimp only [A, B]; rw [← Real.mul_rpow hs_pos.le ha_pos.le]; congr 1; ring
    have hdiff_pos : 0 < (n : ℝ) ^ 2 - u ^ 2 := by
      rw [show (n : ℝ) ^ 2 - u ^ 2 = ((n : ℝ) - u) * ((n : ℝ) + u) by ring]
      exact mul_pos hs_pos ha_pos
    have hle_prod : ((n : ℝ) ^ 2) ^ (-(7 / 5 : ℝ)) ≤ A * B :=
      hmul ▸ Real.rpow_le_rpow_of_nonpos hdiff_pos (by nlinarith [sq_nonneg u]) (by norm_num)
    have hsq_rpow : ((n : ℝ) ^ 2) ^ (-(7 / 5 : ℝ)) = ((n : ℝ) ^ (-(7 / 5 : ℝ))) ^ 2 := by
      rw [sq, Real.mul_rpow hn_pos.le hn_pos.le, sq]
    have hn_le_sqrt : (n : ℝ) ^ (-(7 / 5 : ℝ)) ≤ Real.sqrt (A * B) := by
      rw [← Real.sqrt_sq (Real.rpow_nonneg hn_pos.le _), ← hsq_rpow]
      exact Real.sqrt_le_sqrt hle_prod
    linarith
  have h0_le : φ 0 ≤ φ (1 / 2) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hcont hdiff hnn
      ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0] at h0_le; dsimp only [φ] at h0_le; linarith

private lemma sum_Ico_sub_succ (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (f n - f (n + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring

private lemma sum_Icc_six_rpow_neg_seven_fifths_lt (M : ℕ) :
    ∑ n ∈ Finset.Icc 6 M, (n : ℝ) ^ (-(7 / 5 : ℝ)) <
      (5 / 2 : ℝ) * ((11 / 2 : ℝ) ^ (-(2 / 5 : ℝ))) := by
  let f : ℕ → ℝ := fun n ↦ ((n : ℝ) - 1 / 2) ^ (-(2 / 5 : ℝ))
  have hf6 : f 6 = (11 / 2 : ℝ) ^ (-(2 / 5 : ℝ)) := by dsimp only [f]; norm_num
  by_cases hM : M < 6
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · push Not at hM
    have hIcc : Finset.Icc 6 M = Finset.Ico 6 (M + 1) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc]
    have hsum_le : ∑ n ∈ Finset.Ico 6 (M + 1), (n : ℝ) ^ (-(7 / 5 : ℝ)) ≤
        (5 / 2 : ℝ) * ∑ n ∈ Finset.Ico 6 (M + 1), (f n - f (n + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn6 : 6 ≤ n := (Finset.mem_Ico.mp hn).1
      have hf_sub : f n - f (n + 1) =
          ((n : ℝ) - 1 / 2) ^ (-(2 / 5 : ℝ)) - ((n : ℝ) + 1 / 2) ^ (-(2 / 5 : ℝ)) := by
        dsimp only [f]; push_cast; ring_nf
      rw [hf_sub]
      exact rpow_neg_seven_fifths_le_diff (n := n) (by omega)
    rw [sum_Ico_sub_succ f 6 (M + 1) (by omega), hf6] at hsum_le
    have hf_pos : 0 < f (M + 1) := by
      refine Real.rpow_pos_of_pos ?_ _
      have : (6 : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast (by omega : 6 ≤ M + 1)
      push_cast; linarith
    linarith

private lemma rpow_neg_seven_fifths_lt_of_pow5 {x q : ℝ} (hx : 0 < x) (hq : 0 < q)
    (h : 1 < x ^ 7 * q ^ 5) : x ^ (-(7 / 5 : ℝ)) < q := by
  have hpow : (x ^ (-(7 / 5 : ℝ))) ^ (5 : ℕ) = (x ^ (7 : ℕ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num [Real.rpow_neg hx.le]
  have hinv_lt : (x ^ (7 : ℕ))⁻¹ < q ^ (5 : ℕ) :=
    (inv_lt_iff_one_lt_mul₀ (pow_pos hx 7)).mpr (by linarith)
  rw [← hpow] at hinv_lt
  exact (pow_lt_pow_iff_left₀ (Real.rpow_nonneg hx.le _) hq.le (by norm_num : 5 ≠ 0)).mp hinv_lt

private lemma eleven_halves_rpow_neg_two_fifths_lt :
    (11 / 2 : ℝ) ^ (-(2 / 5 : ℝ)) < 506 / 1000 := by
  have hpow : ((11 / 2 : ℝ) ^ (-(2 / 5 : ℝ))) ^ (5 : ℕ) = ((11 / 2 : ℝ) ^ (2 : ℕ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 11 / 2)]
  have hlt : ((11 / 2 : ℝ) ^ (2 : ℕ))⁻¹ < (506 / 1000 : ℝ) ^ (5 : ℕ) := by norm_num
  rw [← hpow] at hlt
  exact (pow_lt_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    (by norm_num : 5 ≠ 0)).mp hlt

/-- For every `M : ℕ`, the partial sum `∑ n ∈ Finset.Icc 1 M, n ^ (-(7 / 5))` is strictly less
than `3109 / 1000`. -/
theorem sum_Icc_one_rpow_neg_seven_fifths_lt (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-(7 / 5 : ℝ)) < 3109 / 1000 := by
  let M' : ℕ := max M 5
  have hmono : ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-(7 / 5 : ℝ)) ≤
      ∑ n ∈ Finset.Icc 1 M', (n : ℝ) ^ (-(7 / 5 : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (le_max_left M 5))
      fun n _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hM'5 : 5 ≤ M' := le_max_right M 5
  have hsplit : Finset.Icc 1 M' = Finset.Icc 1 5 ∪ Finset.Icc 6 M' := by
    ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 5) (Finset.Icc 6 M') := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have h15 : Finset.Icc (1 : ℕ) 5 = {1, 2, 3, 4, 5} := by decide
  have h2 : (2 : ℝ) ^ (-(7 / 5 : ℝ)) < 379 / 1000 :=
    rpow_neg_seven_fifths_lt_of_pow5 (by norm_num) (by norm_num) (by norm_num)
  have h3 : (3 : ℝ) ^ (-(7 / 5 : ℝ)) < 215 / 1000 :=
    rpow_neg_seven_fifths_lt_of_pow5 (by norm_num) (by norm_num) (by norm_num)
  have h4 : (4 : ℝ) ^ (-(7 / 5 : ℝ)) < 144 / 1000 :=
    rpow_neg_seven_fifths_lt_of_pow5 (by norm_num) (by norm_num) (by norm_num)
  have h5 : (5 : ℝ) ^ (-(7 / 5 : ℝ)) < 106 / 1000 :=
    rpow_neg_seven_fifths_lt_of_pow5 (by norm_num) (by norm_num) (by norm_num)
  have htail := sum_Icc_six_rpow_neg_seven_fifths_lt M'
  have htail2 : (5 / 2 : ℝ) * ((11 / 2 : ℝ) ^ (-(2 / 5 : ℝ))) < (5 / 2 : ℝ) * (506 / 1000) :=
    mul_lt_mul_of_pos_left eleven_halves_rpow_neg_two_fifths_lt (by norm_num)
  have h15_sum : ∑ n ∈ Finset.Icc (1 : ℕ) 5, (n : ℝ) ^ (-(7 / 5 : ℝ)) =
      1 + (2 : ℝ) ^ (-(7 / 5 : ℝ)) + (3 : ℝ) ^ (-(7 / 5 : ℝ)) +
        (4 : ℝ) ^ (-(7 / 5 : ℝ)) + (5 : ℝ) ^ (-(7 / 5 : ℝ)) := by
    rw [h15, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num; ring
  rw [hsplit, Finset.sum_union hdisj, h15_sum] at hmono
  linarith

private lemma sum_range_rpow_neg_seven_fifths_lt (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-(7 / 5 : ℝ)) < 3109 / 1000 := by
  have heq : ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-(7 / 5 : ℝ)) =
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(7 / 5 : ℝ)) := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
      simp [Nat.cast_add, Nat.cast_one]
  exact heq ▸ sum_Icc_one_rpow_neg_seven_fifths_lt N

private lemma zeta_seven_fifths_log_two_bound :
    2 * (3109 / 1000 : ℝ) / (Real.log 2) ^ (7 / 5 : ℝ) < 104 / 10 := by
  have hlog2 : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) hlog2
  have hpow7 : (693 / 1000 : ℝ) ^ (7 : ℕ) < (Real.log 2) ^ (7 : ℕ) :=
    pow_lt_pow_left₀ hlog2 (by norm_num) (by norm_num)
  have hnum : (2 * (3109 / 1000 : ℝ) / (104 / 10 : ℝ)) ^ (5 : ℕ) <
      (693 / 1000 : ℝ) ^ (7 : ℕ) := by norm_num
  have hpow5_eq : ((Real.log 2) ^ (7 / 5 : ℝ)) ^ (5 : ℕ) = (Real.log 2) ^ (7 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog2_pos.le]; norm_num [Real.rpow_natCast]
  have hrpow_pos : 0 < (Real.log 2) ^ (7 / 5 : ℝ) := Real.rpow_pos_of_pos hlog2_pos _
  have h5_lt : (2 * (3109 / 1000 : ℝ) / (104 / 10 : ℝ)) ^ (5 : ℕ) <
      ((Real.log 2) ^ (7 / 5 : ℝ)) ^ (5 : ℕ) := hpow5_eq ▸ hnum.trans hpow7
  have hroot : 2 * (3109 / 1000 : ℝ) / (104 / 10 : ℝ) < (Real.log 2) ^ (7 / 5 : ℝ) :=
    (pow_lt_pow_iff_left₀ (by norm_num) hrpow_pos.le (by norm_num : 5 ≠ 0)).mp h5_lt
  rw [div_lt_iff₀ hrpow_pos]; rw [div_lt_iff₀ (by norm_num)] at hroot; linarith

/-! ### 3. Dyadic-epoch stitching geometry -/

/-- The geometric stitching constant `κ = √((3 + 2 * √2) / (2 * √2))` arising from dyadic
epoch chords. -/
def stitchingKappa : ℝ :=
  Real.sqrt ((3 + 2 * Real.sqrt 2) / (2 * Real.sqrt 2))

/-- Definitional formula for `stitchingKappa`. -/
@[grind =]
lemma stitchingKappa_def :
    stitchingKappa = Real.sqrt ((3 + 2 * Real.sqrt 2) / (2 * Real.sqrt 2)) := rfl

/-- `stitchingKappa` is strictly positive. -/
lemma stitchingKappa_pos : 0 < stitchingKappa := by dsimp only [stitchingKappa]; positivity

/-- The square of `stitchingKappa` equals `(3 + 2 * √2) / (2 * √2)`. -/
lemma stitchingKappa_sq :
    stitchingKappa ^ 2 = (3 + 2 * Real.sqrt 2) / (2 * Real.sqrt 2) := by
  dsimp only [stitchingKappa]; exact Real.sq_sqrt (by positivity)

private lemma stitchingKappa_sq_mul_le :
    stitchingKappa ^ 2 * (7 / 5 : ℝ) ≤ (17 / 10 : ℝ) ^ 2 := by
  have h210 : (210 : ℝ) ≤ 149 * Real.sqrt 2 := by
    have hsq : (210 : ℝ) ^ 2 ≤ (149 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact le_of_sq_le_sq hsq (by positivity)
  rw [stitchingKappa_sq, div_mul_div_comm, div_le_iff₀ (by positivity)]
  linarith

/-- The epoch probability budget exponent
`L_k = (7 / 5) * log (k + 1) + log (2 * (3109 / 1000) / δ)`. -/
def epochLevel (δ : ℝ) (k : ℕ) : ℝ :=
  (7 / 5 : ℝ) * Real.log ((k : ℝ) + 1) + Real.log (2 * (3109 / 1000 : ℝ) / δ)

/-- Definitional formula for `epochLevel`. -/
@[grind =]
lemma epochLevel_def (δ : ℝ) (k : ℕ) :
    epochLevel δ k = (7 / 5 : ℝ) * Real.log ((k : ℝ) + 1) +
      Real.log (2 * (3109 / 1000 : ℝ) / δ) := rfl

/-- For `δ ∈ (0, 1]`, `epochLevel δ k` is strictly positive for all `k : ℕ`. -/
lemma epochLevel_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (k : ℕ) :
    0 < epochLevel δ k := by
  dsimp only [epochLevel]
  have hlog1 : 0 ≤ Real.log ((k : ℝ) + 1) :=
    Real.log_nonneg (by have : 0 ≤ (k : ℝ) := Nat.cast_nonneg k; linarith)
  have hlog2 : 0 < Real.log (2 * (3109 / 1000 : ℝ) / δ) :=
    Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  linarith

/-- Exact formula for `Real.exp (-epochLevel δ k)` for `0 < δ`. -/
lemma exp_neg_epochLevel {δ : ℝ} (hδ0 : 0 < δ) (k : ℕ) :
    Real.exp (-epochLevel δ k) =
      ((k : ℝ) + 1) ^ (-(7 / 5 : ℝ)) * (δ / (2 * (3109 / 1000 : ℝ))) := by
  dsimp only [epochLevel]
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hneg_log : -Real.log (2 * (3109 / 1000 : ℝ) / δ) =
      Real.log (δ / (2 * (3109 / 1000 : ℝ))) := by rw [← Real.log_inv, inv_div]
  rw [neg_add, Real.exp_add, ← neg_mul, hneg_log, Real.exp_log (by positivity)]
  congr 1; rw [Real.rpow_def_of_pos hk1_pos]; ring_nf

/-- Intercept `a_k = κ * √L * (√2 * √(2^k)) / (√2 + 1)` of the secant chord for epoch `k`. -/
def epochIntercept (k : ℕ) (L : ℝ) : ℝ :=
  stitchingKappa * Real.sqrt L * (Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ k)) / (Real.sqrt 2 + 1)

/-- Definitional formula for `epochIntercept`. -/
@[grind =]
lemma epochIntercept_def (k : ℕ) (L : ℝ) :
    epochIntercept k L =
      stitchingKappa * Real.sqrt L * (Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ k)) /
        (Real.sqrt 2 + 1) := rfl

/-- Slope `b_k = κ * √L / ((√2 + 1) * √(2^k))` of the secant chord for epoch `k`. -/
def epochSlope (k : ℕ) (L : ℝ) : ℝ :=
  stitchingKappa * Real.sqrt L / ((Real.sqrt 2 + 1) * Real.sqrt ((2 : ℝ) ^ k))

/-- Definitional formula for `epochSlope`. -/
@[grind =]
lemma epochSlope_def (k : ℕ) (L : ℝ) :
    epochSlope k L =
      stitchingKappa * Real.sqrt L / ((Real.sqrt 2 + 1) * Real.sqrt ((2 : ℝ) ^ k)) := rfl

/-- The epoch chord slope `epochSlope k L` is nonnegative. -/
lemma epochSlope_nonneg (k : ℕ) (L : ℝ) : 0 ≤ epochSlope k L :=
  div_nonneg (mul_nonneg stitchingKappa_pos.le (Real.sqrt_nonneg _)) (by positivity)

/-- The linear boundary crossing exponent `2 * epochIntercept k L * epochSlope k L` equals `L`
for every `0 ≤ L`. -/
lemma two_mul_epochIntercept_mul_epochSlope {k : ℕ} {L : ℝ} (hL : 0 ≤ L) :
    2 * epochIntercept k L * epochSlope k L = L := by
  dsimp only [epochIntercept, epochSlope]
  have hm_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hsqrtm_ne : Real.sqrt ((2 : ℝ) ^ k) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  have hsqrt2_p1_ne : Real.sqrt 2 + 1 ≠ 0 := by positivity
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hsqrtm_ne, hsqrt2_p1_ne]
  rw [Real.sq_sqrt hL, stitchingKappa_sq]
  field_simp [hsqrt2_ne]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf; rw [hsq2]; ring

/-- On the dyadic epoch `2^k ≤ t ≤ 2^(k + 1)`, the secant chord `a_k + b_k * t` is bounded
above by `κ * √(t * L)`. -/
lemma epochIntercept_add_epochSlope_mul_le {k t : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (ht_lo : 2 ^ k ≤ t) (ht_hi : t ≤ 2 ^ (k + 1)) :
    epochIntercept k L + epochSlope k L * (t : ℝ) ≤ stitchingKappa * Real.sqrt ((t : ℝ) * L) := by
  let m : ℝ := (2 : ℝ) ^ k
  have hm_pos : 0 < m := by dsimp only [m]; positivity
  have hm_le_t : m ≤ (t : ℝ) := by dsimp only [m]; exact_mod_cast ht_lo
  have ht_le_2m : (t : ℝ) ≤ 2 * m := by
    dsimp only [m]; exact_mod_cast (by simpa [pow_succ'] using ht_hi : t ≤ 2 * 2 ^ k)
  have h1 : 0 ≤ Real.sqrt (t : ℝ) - Real.sqrt m := sub_nonneg.mpr (Real.sqrt_le_sqrt hm_le_t)
  have h2 : 0 ≤ Real.sqrt 2 * Real.sqrt m - Real.sqrt (t : ℝ) := by
    rw [sub_nonneg, ← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt ht_le_2m
  have hprod : 0 ≤ (Real.sqrt (t : ℝ) - Real.sqrt m) *
      (Real.sqrt 2 * Real.sqrt m - Real.sqrt (t : ℝ)) := mul_nonneg h1 h2
  have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hquad : Real.sqrt 2 * m + (t : ℝ) ≤
      (Real.sqrt 2 + 1) * Real.sqrt m * Real.sqrt (t : ℝ) := by
    have hexp : (Real.sqrt (t : ℝ) - Real.sqrt m) *
        (Real.sqrt 2 * Real.sqrt m - Real.sqrt (t : ℝ)) =
        (Real.sqrt 2 + 1) * Real.sqrt m * Real.sqrt (t : ℝ) -
          (Real.sqrt 2 * Real.sqrt m ^ 2 + Real.sqrt (t : ℝ) ^ 2) := by ring
    rw [Real.sq_sqrt hm_pos.le, Real.sq_sqrt ht_nn] at hexp; linarith
  have hchord : Real.sqrt 2 * Real.sqrt m / (Real.sqrt 2 + 1) +
      (t : ℝ) / ((Real.sqrt 2 + 1) * Real.sqrt m) ≤ Real.sqrt (t : ℝ) := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)]
    have hsq_m : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm_pos.le
    calc Real.sqrt 2 * Real.sqrt m * ((Real.sqrt 2 + 1) * Real.sqrt m) +
          (Real.sqrt 2 + 1) * (t : ℝ)
        = (Real.sqrt 2 + 1) * (Real.sqrt 2 * (Real.sqrt m * Real.sqrt m) + (t : ℝ)) := by ring
      _ = (Real.sqrt 2 + 1) * (Real.sqrt 2 * m + (t : ℝ)) := by rw [hsq_m]
      _ ≤ (Real.sqrt 2 + 1) * ((Real.sqrt 2 + 1) * Real.sqrt m * Real.sqrt (t : ℝ)) :=
          mul_le_mul_of_nonneg_left hquad (by positivity)
      _ = Real.sqrt (t : ℝ) * ((Real.sqrt 2 + 1) * ((Real.sqrt 2 + 1) * Real.sqrt m)) := by ring
  have hscaled := mul_le_mul_of_nonneg_left hchord
    (mul_nonneg stitchingKappa_pos.le (Real.sqrt_nonneg L))
  have hsqrt_tL : stitchingKappa * Real.sqrt L * Real.sqrt (t : ℝ) =
      stitchingKappa * Real.sqrt ((t : ℝ) * L) := by
    rw [mul_assoc, ← Real.sqrt_mul hL, mul_comm L (t : ℝ)]
  refine le_trans ?_ (hscaled.trans_eq hsqrt_tL)
  dsimp only [epochIntercept, epochSlope, m]; ring_nf; exact le_rfl

/-- For `δ ∈ (0, 1]` and `2^k ≤ t`, `stitchingKappa * √(t * epochLevel δ k)` is bounded above by
`howardBound t δ`. -/
lemma stitchingKappa_mul_sqrt_epochLevel_le_howardBound {k t : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ht_lo : 2 ^ k ≤ t) :
    stitchingKappa * Real.sqrt ((t : ℝ) * epochLevel δ k) ≤ howardBound t δ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2t_ge : (2 : ℝ) ^ (k + 1) ≤ 2 * (t : ℝ) := by
    exact_mod_cast (by rw [pow_succ']; exact Nat.mul_le_mul_left 2 ht_lo : 2 ^ (k + 1) ≤ 2 * t)
  have hlog2t_ge : ((k : ℝ) + 1) * Real.log 2 ≤ Real.log (2 * (t : ℝ)) := by
    have hpow_log : Real.log ((2 : ℝ) ^ (k + 1)) = ((k : ℝ) + 1) * Real.log 2 := by
      rw [Real.log_pow]; simp [Nat.cast_add, Nat.cast_one]
    exact hpow_log ▸ Real.log_le_log (by positivity) h2t_ge
  have hloglog_ge : Real.log ((k : ℝ) + 1) + Real.log (Real.log 2) ≤
      Real.log (Real.log (2 * (t : ℝ))) := by
    rw [← Real.log_mul hk1_pos.ne' hlog2_pos.ne']
    exact Real.log_le_log (mul_pos hk1_pos hlog2_pos) hlog2t_ge
  have hrpow_pos : 0 < (Real.log 2) ^ (7 / 5 : ℝ) := Real.rpow_pos_of_pos hlog2_pos _
  have hratio_lt : 2 * (3109 / 1000 : ℝ) / δ <
      ((104 / 10 : ℝ) / δ) * (Real.log 2) ^ (7 / 5 : ℝ) := by
    have hzeta := (div_lt_iff₀ hrpow_pos).mp zeta_seven_fifths_log_two_bound
    calc 2 * (3109 / 1000 : ℝ) / δ
        < ((104 / 10 : ℝ) * (Real.log 2) ^ (7 / 5 : ℝ)) / δ := div_lt_div_of_pos_right hzeta hδ0
      _ = ((104 / 10 : ℝ) / δ) * (Real.log 2) ^ (7 / 5 : ℝ) := by ring
  have hlog_ratio : Real.log (2 * (3109 / 1000 : ℝ) / δ) ≤
      Real.log ((104 / 10 : ℝ) / δ) + (7 / 5 : ℝ) * Real.log (Real.log 2) := by
    have hle := Real.log_le_log (by positivity) hratio_lt.le
    rwa [Real.log_mul (by positivity) hrpow_pos.ne', Real.log_rpow hlog2_pos] at hle
  have hlog_delta_nn : 0 ≤ Real.log ((104 / 10 : ℝ) / δ) :=
    Real.log_nonneg ((le_div_iff₀ hδ0).mpr (by linarith))
  have hdelta_coeff : Real.log ((104 / 10 : ℝ) / δ) ≤
      (7 / 5 : ℝ) * ((72 / 100 : ℝ) * Real.log ((104 / 10 : ℝ) / δ)) := by
    have h1 : (1 : ℝ) ≤ (7 / 5 : ℝ) * (72 / 100 : ℝ) := by norm_num
    nlinarith
  have hL_le : epochLevel δ k ≤ (7 / 5 : ℝ) * (Real.log (Real.log (2 * (t : ℝ))) +
      (72 / 100 : ℝ) * Real.log ((104 / 10 : ℝ) / δ)) := by
    dsimp only [epochLevel]; linarith
  have hL_pos : 0 < epochLevel δ k := epochLevel_pos hδ0 hδ1 k
  have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hinside_nn : 0 ≤ (t : ℝ) * (Real.log (Real.log (2 * (t : ℝ))) +
      (72 / 100 : ℝ) * Real.log ((104 / 10 : ℝ) / δ)) := mul_nonneg ht_nn (by linarith)
  have hsq_le : stitchingKappa ^ 2 * ((t : ℝ) * epochLevel δ k) ≤
      (17 / 10 : ℝ) ^ 2 * ((t : ℝ) * (Real.log (Real.log (2 * (t : ℝ))) +
        (72 / 100 : ℝ) * Real.log ((104 / 10 : ℝ) / δ))) := by
    calc stitchingKappa ^ 2 * ((t : ℝ) * epochLevel δ k)
        ≤ stitchingKappa ^ 2 * ((t : ℝ) * ((7 / 5 : ℝ) *
            (Real.log (Real.log (2 * (t : ℝ))) +
              (72 / 100 : ℝ) * Real.log ((104 / 10 : ℝ) / δ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL_le ht_nn) (sq_nonneg _)
      _ = (stitchingKappa ^ 2 * (7 / 5 : ℝ)) * ((t : ℝ) *
            (Real.log (Real.log (2 * (t : ℝ))) +
              (72 / 100 : ℝ) * Real.log ((104 / 10 : ℝ) / δ))) := by ring
      _ ≤ (17 / 10 : ℝ) ^ 2 * ((t : ℝ) * (Real.log (Real.log (2 * (t : ℝ))) +
            (72 / 100 : ℝ) * Real.log ((104 / 10 : ℝ) / δ))) :=
          mul_le_mul_of_nonneg_right stitchingKappa_sq_mul_le hinside_nn
  have hsqrt_le := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_mul (sq_nonneg _) _, Real.sqrt_sq stitchingKappa_pos.le] at hsqrt_le
  rw [Real.sqrt_mul (sq_nonneg _) _, Real.sqrt_sq (by norm_num)] at hsqrt_le
  exact hsqrt_le

/-! ### 4. Conditional `1`-sub-Gaussian bound and Howard et al. (2021) Eq. (11) -/

section HowardEq11

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Conditional `1`-sub-Gaussian MGF bound for predictable `[a_n, b_n]` of width `≤ 2`**: if
`X n` is `ℱ (n + 1)`-strongly measurable and integrable with `P[X n | ℱ n] =ᵐ[P] 0` and
`X n ω ∈ [a n ω, b n ω]` a.s. where `a n, b n` are `ℱ n`-measurable and `b n ω - a n ω ≤ 2`
a.s., then `exp (lam * X n)` is integrable and `P[exp (lam * X n) | ℱ n] ≤ᵐ[P] exp (lam^2 / 2)`.
-/
theorem condExp_exp_mul_le_of_mem_Icc_width_le_two
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X a b : ℕ → Ω → ℝ}
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_int : ∀ n, Integrable (X n) P)
    (hX_mean : ∀ n, P[X n | ℱ n] =ᵐ[P] 0)
    (ha : ∀ n, StronglyMeasurable[ℱ n] (a n))
    (hb : ∀ n, StronglyMeasurable[ℱ n] (b n))
    (hbound : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (a n ω) (b n ω))
    (hwidth : ∀ n, ∀ᵐ ω ∂P, b n ω - a n ω ≤ 2)
    (lam : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ Real.exp (lam * X n ω)) P ∧
      P[fun ω ↦ Real.exp (lam * X n ω) | ℱ n] ≤ᵐ[P]
        fun _ ↦ Real.exp (1 * lam ^ 2 / 2) := by
  have habs : ∀ᵐ ω ∂P, |X n ω| ≤ 2 :=
    (ProbabilityTheory.ae_abs_le_of_mem_Icc_condExp_eq_zero (ℱ.le n) (ha n) (hb n)
      (hX_int n) (hbound n) (hwidth n) (hX_mean n)).2.2
  have hmeas_exp : StronglyMeasurable fun ω ↦ Real.exp (lam * X n ω) :=
    Real.continuous_exp.comp_stronglyMeasurable
      (((hX_meas n).mono (ℱ.le (n + 1))).const_mul lam)
  have hint_exp : Integrable (fun ω ↦ Real.exp (lam * X n ω)) P := by
    refine Integrable.of_bound hmeas_exp.aestronglyMeasurable (Real.exp (|lam| * 2)) ?_
    filter_upwards [habs] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    calc lam * X n ω ≤ |lam * X n ω| := le_abs_self _
      _ = |lam| * |X n ω| := abs_mul _ _
      _ ≤ |lam| * 2 := mul_le_mul_of_nonneg_left hω (abs_nonneg lam)
  have hce := ProbabilityTheory.condExp_exp_mul_le_of_mem_Icc_measurable
    (ℱ.le n) (ha n) (hb n) (hX_int n) (hbound n) (hwidth n) (hX_mean n) lam hint_exp
  exact ⟨hint_exp, hce.mono fun _ hω ↦ hω.trans_eq (congrArg Real.exp (by ring))⟩

/-- **Howard et al. (2021) Eq. (11) (one-sided)**: for any martingale difference sequence `X`
bounded a.s. inside predictable intervals `[a n, b n]` of width `≤ 2`, horizon `N : ℕ`, and
`δ ∈ (0, 1]`,
`P.real {ω | ∃ t ∈ Finset.Icc 1 N, howardBound t δ < ∑ j ∈ Finset.range t, X j ω} < δ / 2`. -/
theorem martingale_howard_eq11_one_sided
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X a b : ℕ → Ω → ℝ}
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_int : ∀ n, Integrable (X n) P)
    (hX_mean : ∀ n, P[X n | ℱ n] =ᵐ[P] 0)
    (ha : ∀ n, StronglyMeasurable[ℱ n] (a n))
    (hb : ∀ n, StronglyMeasurable[ℱ n] (b n))
    (hbound : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (a n ω) (b n ω))
    (hwidth : ∀ n, ∀ᵐ ω ∂P, b n ω - a n ω ≤ 2)
    (N : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    P.real {ω | ∃ t ∈ Finset.Icc 1 N,
        howardBound t δ < ∑ j ∈ Finset.range t, X j ω} < δ / 2 := by
  let E_k : ℕ → Set Ω := fun k ↦
    {ω | ∃ n : ℕ, epochIntercept k (epochLevel δ k) +
      epochSlope k (epochLevel δ k) * (n : ℝ) ≤ ∑ j ∈ Finset.range n, X j ω}
  have hsub : {ω | ∃ t ∈ Finset.Icc 1 N,
        howardBound t δ < ∑ j ∈ Finset.range t, X j ω} ⊆
      ⋃ k ∈ Finset.range (N + 1), E_k k := by
    rintro ω ⟨t, ht, hlt⟩
    rcases Finset.mem_Icc.mp ht with ⟨ht1, htN⟩
    let k : ℕ := Nat.log 2 t
    have hk_mem : k ∈ Finset.range (N + 1) :=
      Finset.mem_range.mpr ((Nat.log_le_self 2 t).trans_lt (Nat.lt_succ_of_le htN))
    have ht_lo : 2 ^ k ≤ t := Nat.pow_log_le_self 2 (by omega)
    have ht_hi : t ≤ 2 ^ (k + 1) := (Nat.lt_pow_succ_log_self (by norm_num) t).le
    have h1 := epochIntercept_add_epochSlope_mul_le (epochLevel_pos hδ0 hδ1 k).le ht_lo ht_hi
    have h2 := stitchingKappa_mul_sqrt_epochLevel_le_howardBound hδ0 hδ1 ht_lo
    exact Set.mem_iUnion₂.mpr ⟨k, hk_mem, t, (h1.trans h2).trans hlt.le⟩
  have hunion : P.real {ω | ∃ t ∈ Finset.Icc 1 N,
        howardBound t δ < ∑ j ∈ Finset.range t, X j ω} ≤
      ∑ k ∈ Finset.range (N + 1), P.real (E_k k) :=
    (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_biUnion_finset_le _ _)
  have hEk_le : ∀ k ∈ Finset.range (N + 1),
      P.real (E_k k) ≤ ((k : ℝ) + 1) ^ (-(7 / 5 : ℝ)) * (δ / (2 * (3109 / 1000 : ℝ))) := by
    intro k _
    let L : ℝ := epochLevel δ k
    let slope : ℝ := epochSlope k L
    have hmgf := fun n ↦ condExp_exp_mul_le_of_mem_Icc_width_le_two
      hX_meas hX_int hX_mean ha hb hbound hwidth (2 * slope / 1) n
    have hcross := ProbabilityTheory.measureReal_exists_sum_ge_le_of_condExp_exp_le_at
      zero_lt_one (epochSlope_nonneg k L) hX_meas (fun n ↦ (hmgf n).1) (fun n ↦ (hmgf n).2)
      (a := epochIntercept k L)
    refine hcross.trans_eq ?_
    rw [show -2 * epochIntercept k L * slope / 1 = -(2 * epochIntercept k L * slope) by ring,
      two_mul_epochIntercept_mul_epochSlope (epochLevel_pos hδ0 hδ1 k).le]
    exact exp_neg_epochLevel hδ0 k
  have hsum_le : ∑ k ∈ Finset.range (N + 1), P.real (E_k k) ≤
      (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) ^ (-(7 / 5 : ℝ))) *
        (δ / (2 * (3109 / 1000 : ℝ))) :=
    (Finset.sum_le_sum hEk_le).trans_eq (Finset.sum_mul _ _ _).symm
  have hstrict : (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) ^ (-(7 / 5 : ℝ))) *
        (δ / (2 * (3109 / 1000 : ℝ))) <
      (3109 / 1000 : ℝ) * (δ / (2 * (3109 / 1000 : ℝ))) :=
    mul_lt_mul_of_pos_right (sum_range_rpow_neg_seven_fifths_lt (N + 1)) (by positivity)
  have hfinal : (3109 / 1000 : ℝ) * (δ / (2 * (3109 / 1000 : ℝ))) = δ / 2 := by field_simp
  linarith

/-- **Howard et al. (2021) Eq. (11) (two-sided)**: for any martingale difference sequence `X`
bounded a.s. inside predictable intervals `[a n, b n]` of width `≤ 2`, horizon `N : ℕ`, and
`δ ∈ (0, 1]`,
`P.real {ω | ∃ t ∈ Finset.Icc 1 N, howardBound t δ < |∑ j ∈ Finset.range t, X j ω|} < δ`. -/
theorem martingale_howard_eq11_abs
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X a b : ℕ → Ω → ℝ}
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_int : ∀ n, Integrable (X n) P)
    (hX_mean : ∀ n, P[X n | ℱ n] =ᵐ[P] 0)
    (ha : ∀ n, StronglyMeasurable[ℱ n] (a n))
    (hb : ∀ n, StronglyMeasurable[ℱ n] (b n))
    (hbound : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (a n ω) (b n ω))
    (hwidth : ∀ n, ∀ᵐ ω ∂P, b n ω - a n ω ≤ 2)
    (N : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    P.real {ω | ∃ t ∈ Finset.Icc 1 N,
        howardBound t δ < |∑ j ∈ Finset.range t, X j ω|} < δ := by
  have hpos := martingale_howard_eq11_one_sided
    hX_meas hX_int hX_mean ha hb hbound hwidth N hδ0 hδ1
  have hneg_mean : ∀ n, P[(-X) n | ℱ n] =ᵐ[P] 0 := fun n ↦ by
    filter_upwards [condExp_neg (X n) (ℱ n), hX_mean n] with ω h1 h2
    simp only [Pi.neg_apply, Pi.zero_apply] at h1 h2 ⊢; linarith
  have hneg_bound : ∀ n, ∀ᵐ ω ∂P, (-X) n ω ∈ Set.Icc ((-b) n ω) ((-a) n ω) := fun n ↦
    (hbound n).mono fun ω hω ↦ ⟨neg_le_neg hω.2, neg_le_neg hω.1⟩
  have hneg_width : ∀ n, ∀ᵐ ω ∂P, (-a) n ω - (-b) n ω ≤ 2 := fun n ↦
    (hwidth n).mono fun ω hω ↦ by simp only [Pi.neg_apply]; linarith
  have hneg := martingale_howard_eq11_one_sided
    (fun n ↦ (hX_meas n).neg) (fun n ↦ (hX_int n).neg) hneg_mean
    (fun n ↦ (hb n).neg) (fun n ↦ (ha n).neg) hneg_bound hneg_width N hδ0 hδ1
  simp only [Pi.neg_apply] at hneg
  have hsub : {ω | ∃ t ∈ Finset.Icc 1 N,
        howardBound t δ < |∑ j ∈ Finset.range t, X j ω|} ⊆
      {ω | ∃ t ∈ Finset.Icc 1 N, howardBound t δ < ∑ j ∈ Finset.range t, X j ω} ∪
        {ω | ∃ t ∈ Finset.Icc 1 N, howardBound t δ < ∑ j ∈ Finset.range t, -X j ω} := by
    rintro ω ⟨t, ht, habs⟩
    rcases lt_abs.mp habs with h1 | h2
    · exact Or.inl ⟨t, ht, h1⟩
    · exact Or.inr ⟨t, ht, by simpa only [Finset.sum_neg_distrib] using h2⟩
  have hle : P.real {ω | ∃ t ∈ Finset.Icc 1 N,
        howardBound t δ < |∑ j ∈ Finset.range t, X j ω|} ≤
      P.real {ω | ∃ t ∈ Finset.Icc 1 N, howardBound t δ < ∑ j ∈ Finset.range t, X j ω} +
        P.real {ω | ∃ t ∈ Finset.Icc 1 N,
          howardBound t δ < ∑ j ∈ Finset.range t, -X j ω} :=
    (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  linarith

/-- **Howard et al. (2021) Eq. (11) for unit-bounded increments**: specialization of
`martingale_howard_eq11_abs` to martingale difference sequences satisfying `|X n ω| ≤ 1` a.s.
(taking `a = -1`, `b = 1`, where integrability follows automatically from boundedness). -/
theorem martingale_howard_eq11_abs_of_ae_abs_le_one
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_mean : ∀ n, P[X n | ℱ n] =ᵐ[P] 0)
    (hX_abs : ∀ n, ∀ᵐ ω ∂P, |X n ω| ≤ 1)
    (N : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    P.real {ω | ∃ t ∈ Finset.Icc 1 N,
        howardBound t δ < |∑ j ∈ Finset.range t, X j ω|} < δ :=
  martingale_howard_eq11_abs hX_meas
    (fun n ↦ Integrable.of_bound ((hX_meas n).mono (ℱ.le (n + 1))).aestronglyMeasurable
      1 (hX_abs n))
    hX_mean (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ stronglyMeasurable_const)
    (fun n ↦ (hX_abs n).mono fun _ hω ↦ abs_le.mp hω)
    (fun _ ↦ ae_of_all _ fun _ ↦ by norm_num) N hδ0 hδ1

/-- **Howard et al. (2021) Eq. (11) for a discrete-time `Martingale`**: if `Z` is an
`ℱ`-martingale with increments `Z (k + 1) - Z k` lying a.s. in predictable intervals
`[a k, b k]` of width `≤ 2` for `k < N`, then for `δ ∈ (0, 1]`,
`P.real {ω | ∃ t ∈ Finset.Icc 1 N, howardBound t δ < |Z t ω - Z 0 ω|} < δ`. -/
theorem martingale_howard_eq11_abs_of_martingale
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Z a b : ℕ → Ω → ℝ}
    (hZ : Martingale Z ℱ P) (N : ℕ)
    (ha : ∀ k < N, StronglyMeasurable[ℱ k] (a k))
    (hb : ∀ k < N, StronglyMeasurable[ℱ k] (b k))
    (hbound : ∀ k < N, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k < N, ∀ᵐ ω ∂P, b k ω - a k ω ≤ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    P.real {ω | ∃ t ∈ Finset.Icc 1 N, howardBound t δ < |Z t ω - Z 0 ω|} < δ := by
  let X' : ℕ → Ω → ℝ := fun k ω ↦ if k < N then Z (k + 1) ω - Z k ω else 0
  let a' : ℕ → Ω → ℝ := fun k ω ↦ if k < N then a k ω else 0
  let b' : ℕ → Ω → ℝ := fun k ω ↦ if k < N then b k ω else 0
  have hX'_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X' k) := fun k ↦ by
    by_cases hk : k < N
    · rw [show X' k = Z (k + 1) - Z k from funext fun _ ↦ by simp [X', hk]]
      exact (hZ.stronglyMeasurable (k + 1)).sub
        ((hZ.stronglyMeasurable k).mono (ℱ.mono k.le_succ))
    · simp [X', hk, stronglyMeasurable_const]
  have hX'_int : ∀ k, Integrable (X' k) P := fun k ↦ by
    by_cases hk : k < N
    · rw [show X' k = Z (k + 1) - Z k from funext fun _ ↦ by simp [X', hk]]
      exact (hZ.integrable (k + 1)).sub (hZ.integrable k)
    · simp [X', hk]
  have hX'_mean : ∀ k, P[X' k | ℱ k] =ᵐ[P] 0 := fun k ↦ by
    by_cases hk : k < N
    · rw [show X' k = fun ω ↦ Z (k + 1) ω - Z k ω from funext fun _ ↦ by simp [X', hk]]
      have hsub := condExp_sub (hZ.integrable (k + 1)) (hZ.integrable k) (ℱ k)
      have hZk : P[Z k | ℱ k] = Z k :=
        condExp_of_stronglyMeasurable (ℱ.le k) (hZ.stronglyMeasurable k) (hZ.integrable k)
      filter_upwards [hsub, hZ.condExp_ae_eq (Nat.le_succ k)] with ω hs hmg
      change P[Z (k + 1) - Z k | ℱ k] ω = 0; rw [hs, Pi.sub_apply, hmg, hZk, sub_self]
    · rw [show X' k = 0 from funext fun _ ↦ by simp [X', hk], condExp_zero]
  have ha' : ∀ k, StronglyMeasurable[ℱ k] (a' k) := fun k ↦ by
    by_cases hk : k < N
    · simpa [a', hk] using ha k hk
    · simp [a', hk, stronglyMeasurable_const]
  have hb' : ∀ k, StronglyMeasurable[ℱ k] (b' k) := fun k ↦ by
    by_cases hk : k < N
    · simpa [b', hk] using hb k hk
    · simp [b', hk, stronglyMeasurable_const]
  have hbound' : ∀ k, ∀ᵐ ω ∂P, X' k ω ∈ Set.Icc (a' k ω) (b' k ω) := fun k ↦ by
    by_cases hk : k < N
    · simpa [X', a', b', hk] using hbound k hk
    · exact ae_of_all _ fun _ ↦ by simp [X', a', b', hk]
  have hwidth' : ∀ k, ∀ᵐ ω ∂P, b' k ω - a' k ω ≤ 2 := fun k ↦ by
    by_cases hk : k < N
    · simpa [a', b', hk] using hwidth k hk
    · exact ae_of_all _ fun _ ↦ by simp [a', b', hk]
  have htele : ∀ (t : ℕ) (ω : Ω),
      ∑ j ∈ Finset.range t, (Z (j + 1) ω - Z j ω) = Z t ω - Z 0 ω := by
    intro t ω; induction t with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum : ∀ t ∈ Finset.Icc 1 N, ∀ ω, ∑ j ∈ Finset.range t, X' j ω = Z t ω - Z 0 ω := by
    intro t ht ω
    have hcongr : ∑ j ∈ Finset.range t, X' j ω =
        ∑ j ∈ Finset.range t, (Z (j + 1) ω - Z j ω) :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp [X', (Finset.mem_range.mp hj).trans_le (Finset.mem_Icc.mp ht).2]
    exact hcongr.trans (htele t ω)
  have hset : {ω | ∃ t ∈ Finset.Icc 1 N, howardBound t δ < |Z t ω - Z 0 ω|} =
      {ω | ∃ t ∈ Finset.Icc 1 N, howardBound t δ < |∑ j ∈ Finset.range t, X' j ω|} := by
    ext ω; exact ⟨fun ⟨t, ht, hlt⟩ ↦ ⟨t, ht, by rwa [hsum t ht ω]⟩,
      fun ⟨t, ht, hlt⟩ ↦ ⟨t, ht, by rwa [← hsum t ht ω]⟩⟩
  rw [hset]
  exact martingale_howard_eq11_abs hX'_meas hX'_int hX'_mean ha' hb' hbound' hwidth' N hδ0 hδ1

/-- **Nontrivial witness on `Bool` for `martingale_howard_eq11_abs_of_ae_abs_le_one`**:
a fair-coin Rademacher martingale difference sequence `X 0 b = ±1` on `Bool` satisfies all
hypotheses of Howard et al. (2021) Eq. (11) at horizon `N = 1` and `δ = 1 / 2`. -/
theorem exists_nontrivial_martingale_howard_eq11_witness :
    Nontrivial Bool ∧
      ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
        (X : ℕ → Bool → ℝ),
        IsProbabilityMeasure P ∧
        (∀ n, StronglyMeasurable[ℱ (n + 1)] (X n)) ∧
        (∀ n, P[X n | ℱ n] =ᵐ[P] 0) ∧
        (∀ n, ∀ᵐ ω ∂P, |X n ω| ≤ 1) ∧
        X 0 true ≠ X 0 false ∧
        P.real {ω | ∃ t ∈ Finset.Icc 1 1,
            howardBound t (1 / 2) < |∑ j ∈ Finset.range t, X j ω|} < 1 / 2 := by
  let P : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun n ↦ if n = 0 then ⊥ else ⊤
      mono' := fun i j hij ↦ by
        dsimp only; split_ifs with hi hj hj
        · exact le_rfl
        · exact bot_le
        · omega
        · exact le_rfl
      le' := fun n ↦ by split_ifs; exacts [bot_le, le_rfl] }
  let X : ℕ → Bool → ℝ := fun n b ↦ if n = 0 then (if b then 1 else -1) else 0
  have hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n) := fun n ↦ by
    have htop : ℱ (n + 1) = ⊤ := by simp [ℱ]
    rw [htop]
    let : MeasurableSpace Bool := ⊤
    exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
  have hX_mean : ∀ n, P[X n | ℱ n] =ᵐ[P] 0 := fun n ↦ by
    cases n with
    | zero =>
      rw [show ℱ 0 = ⊥ by simp [ℱ], condExp_bot]
      refine ae_of_all _ fun _ ↦ ?_
      dsimp only [P]
      rw [ProbabilityTheory.integral_bernoulliMeasure]
      simp [X]; norm_num
    | succ k => rw [show X (k + 1) = 0 from funext fun _ ↦ by simp [X], condExp_zero]
  have hX_abs : ∀ n, ∀ᵐ b ∂P, |X n b| ≤ 1 := fun n ↦
    ae_of_all _ fun b ↦ by cases n <;> cases b <;> norm_num [X]
  refine ⟨inferInstance, P, ℱ, X, inferInstance, hX_meas, hX_mean, hX_abs, by norm_num [X], ?_⟩
  exact martingale_howard_eq11_abs_of_ae_abs_le_one hX_meas hX_mean hX_abs 1
    (by norm_num) (by norm_num)

end HowardEq11

end

end Papers.arxiv_2305_06884
