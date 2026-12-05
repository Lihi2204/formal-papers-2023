module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng-Yan Guo, Ze-Yu Tao, Ze-Chun Hu, "A
   study on the negative binomial distribution motivated by Chv\'atal's theorem",
   arXiv:2311.06877, https://arxiv.org/abs/2311.06877. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zheng-Yan Guo, Ze-Yu Tao, and Ze-Chun Hu,
"A study on the negative binomial distribution motivated by Chvátal's theorem",
arXiv:2311.06877 (v1), https://arxiv.org/abs/2311.06877.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2311.06877/README.md.
-/

public import Papers.arxiv_2311_06877.Pascal
public import TauCeti.Probability.Distributions.NegativeBinomial.Cdf

import Papers.arxiv_2311_06877.BetaIntegrals
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Infimum of the Cumulative Probability at the Mean for Negative Binomial and Pascal Laws

This module proves the main theorem on the exact infimum `(r / (r + 1)) ^ r` of the probability
`P(NB(r, p) ≤ r(1 - p) / p)` over `p ∈ (0, 1]` for any positive real shape parameter `r > 0`, and
deduces the affirmative resolution of the corresponding conjecture `((r : ℝ) / (r + 1)) ^ r` for
the Pascal distribution `B^*(r, p)` over all positive integers `r`.

The proof partitions `(0, 1]` according to the floor `n = ⌊r(1 - p) / p⌋₊` into the half-open
sub-intervals `(r / (n + r + 1), r / (n + r)]`, shows strict monotonicity of each term
`p ^ r * (1 - p) ^ k` (`0 ≤ k ≤ n`) on each sub-interval to identify the sub-interval infimum with
the boundary sequence `negBinomBoundarySeq r n`, and establishes that `negBinomBoundarySeq r` is
strictly increasing in `n` via its incomplete-Beta and improper-integral representations.

## Main declarations

* `Papers.arxiv_2311_06877.negBinomBoundarySeq`: boundary partial negative-binomial mass sequence
  `a_r(n)` at `r / (n + r + 1)`, with `Papers.arxiv_2311_06877.negBinomBoundarySeq_def` and
  `Papers.arxiv_2311_06877.negBinomBoundarySeq_zero`.
* `Papers.arxiv_2311_06877.negBinomBoundarySeq_eq_one_div_beta_mul_integral`: normalized
  incomplete-Beta integral representation of `negBinomBoundarySeq r n` for `0 < r`.
* `Papers.arxiv_2311_06877.negBinomBoundarySeq_lt_succ_iff_mul_integral_lt` and
  `Papers.arxiv_2311_06877.negBinomBoundarySeq_lt_succ_iff_integral_lt_integral_Ioi`:
  incomplete-Beta and improper-integral characterizations of
  `negBinomBoundarySeq r n < negBinomBoundarySeq r (n + 1)`.
* `Papers.arxiv_2311_06877.negBinomBoundarySeq_lt_succ` and
  `Papers.arxiv_2311_06877.strictMono_negBinomBoundarySeq`: strict monotonicity of
  `negBinomBoundarySeq r` for `0 < r`.
* `Papers.arxiv_2311_06877.floor_mean_eq_iff_mem_Ioc`: characterization of `⌊r(1 - p) / p⌋₊ = n`
  by membership `p ∈ Ioc (r / (n + r + 1)) (r / (n + r))` for `0 < r` and `p ∈ (0, 1]`.
* `Papers.arxiv_2311_06877.negativeBinomialMeasure_real_le_mean_eq_sum_of_mem_Ioc`: polynomial sum
  form of `P(NB(r, p) ≤ r(1 - p) / p)` on `Ioc (r / (n + r + 1)) (r / (n + r))`.
* `Papers.arxiv_2311_06877.strictMonoOn_rpow_mul_one_sub_pow`: strict increase of
  `p ↦ p ^ r * (1 - p) ^ k` on `Icc (r / (n + r + 1)) (r / (n + r))` for `0 < r` and `k ≤ n`.
* `Papers.arxiv_2311_06877.negBinomBoundarySeq_lt_of_mem_Ioc`,
  `Papers.arxiv_2311_06877.isGLB_negativeBinomialMeasure_real_le_mean_Ioc`, and
  `Papers.arxiv_2311_06877.sInf_negativeBinomialMeasure_real_le_mean_Ioc`: strict lower bound and
  exact infimum `negBinomBoundarySeq r n` on `Ioc (r / (n + r + 1)) (r / (n + r))`.
* `Papers.arxiv_2311_06877.lt_negativeBinomialMeasure_real_le_mean` and
  `Papers.arxiv_2311_06877.tendsto_negativeBinomialMeasure_real_le_mean_nhdsGT`: strict lower bound
  `(r / (r + 1)) ^ r` at every `p ∈ (0, 1]` and right-hand limit attainment as
  `p → (r / (r + 1))⁺`.
* `Papers.arxiv_2311_06877.isGLB_negativeBinomialMeasure_real_le_mean`,
  `Papers.arxiv_2311_06877.sInf_negativeBinomialMeasure_real_le_mean`,
  `Papers.arxiv_2311_06877.iInf_negativeBinomialMeasure_real_le_mean`,
  `Papers.arxiv_2311_06877.sInf_cdf_map_cast_negativeBinomialMeasure_at_mean`,
  `Papers.arxiv_2311_06877.lt_measureReal_le_expectation_of_hasLaw_negativeBinomialMeasure`, and
  `Papers.arxiv_2311_06877.sInf_measureReal_le_expectation_of_hasLaw_negativeBinomialMeasure`: main
  infimum theorem `(r / (r + 1)) ^ r` for `NB(r, p)` (`0 < r`) in measure, subtype-`iInf`, CDF,
  and random-variable `HasLaw` forms.
* `Papers.arxiv_2311_06877.lt_pascalMeasure_real_le_mean`,
  `Papers.arxiv_2311_06877.isGLB_pascalMeasure_real_le_mean`,
  `Papers.arxiv_2311_06877.sInf_pascalMeasure_real_le_mean`,
  `Papers.arxiv_2311_06877.iInf_pascalMeasure_real_le_mean`,
  `Papers.arxiv_2311_06877.lt_measureReal_le_expectation_of_hasLaw_pascalMeasure`, and
  `Papers.arxiv_2311_06877.sInf_measureReal_le_expectation_of_hasLaw_pascalMeasure`: affirmative
  resolution of the Pascal conjecture `((r : ℝ) / (r + 1)) ^ r` for positive integer `r`.
* `Papers.arxiv_2311_06877.sInf_pascalMeasure_one_real_le_mean`,
  `Papers.arxiv_2311_06877.sInf_pascalMeasure_two_real_le_mean`,
  `Papers.arxiv_2311_06877.sInf_pascalMeasure_three_real_le_mean`, and
  `Papers.arxiv_2311_06877.sInf_negativeBinomialMeasure_one_half_real_le_mean`: explicit
  specializations at `r = 1, 2, 3` (`1 / 2`, `4 / 9`, `27 / 64`) and fractional shape `r = 1 / 2`
  (`(1 / 3 : ℝ) ^ (1 / 2 : ℝ)`).

## Source correspondence

* `arXiv:2311.06877v1`, Section 1, Conjecture `\label{1.1}` (lines 95–98) and Remark 1.2
  (lines 118–124): `lt_pascalMeasure_real_le_mean`, `isGLB_pascalMeasure_real_le_mean`,
  `sInf_pascalMeasure_real_le_mean`, `iInf_pascalMeasure_real_le_mean`,
  `lt_measureReal_le_expectation_of_hasLaw_pascalMeasure`,
  `sInf_measureReal_le_expectation_of_hasLaw_pascalMeasure`,
  `sInf_pascalMeasure_one_real_le_mean`, `sInf_pascalMeasure_two_real_le_mean`, and
  `sInf_pascalMeasure_three_real_le_mean`.
* `arXiv:2311.06877v1`, Section 1, Theorem 1.1 (`\label{thm}`, equation `\label{1.2}`,
  lines 110–115): `lt_negativeBinomialMeasure_real_le_mean`,
  `tendsto_negativeBinomialMeasure_real_le_mean_nhdsGT`,
  `isGLB_negativeBinomialMeasure_real_le_mean`, `sInf_negativeBinomialMeasure_real_le_mean`,
  `iInf_negativeBinomialMeasure_real_le_mean`,
  `sInf_cdf_map_cast_negativeBinomialMeasure_at_mean`,
  `lt_measureReal_le_expectation_of_hasLaw_negativeBinomialMeasure`,
  `sInf_measureReal_le_expectation_of_hasLaw_negativeBinomialMeasure`, and
  `sInf_negativeBinomialMeasure_one_half_real_le_mean`.
* `arXiv:2311.06877v1`, Section 2, sub-interval reduction and monotonicity, equations
  `\label{2.16}` and `\label{2.17}` (lines 339–356): `floor_mean_eq_iff_mem_Ioc`,
  `negativeBinomialMeasure_real_le_mean_eq_sum_of_mem_Ioc`, `strictMonoOn_rpow_mul_one_sub_pow`,
  `negBinomBoundarySeq_lt_of_mem_Ioc`, `isGLB_negativeBinomialMeasure_real_le_mean_Ioc`, and
  `sInf_negativeBinomialMeasure_real_le_mean_Ioc`.
* `arXiv:2311.06877v1`, Section 2, boundary sequence `a_r(n)` and strict monotonicity, equations
  `\label{2.18}`, `\label{2.19}`, `\label{2.20}`, and `\label{2.21}` (lines 358–423):
  `negBinomBoundarySeq`, `negBinomBoundarySeq_def`, `negBinomBoundarySeq_zero`,
  `negBinomBoundarySeq_eq_one_div_beta_mul_integral`,
  `negBinomBoundarySeq_lt_succ_iff_mul_integral_lt`,
  `negBinomBoundarySeq_lt_succ_iff_integral_lt_integral_Ioi`, `negBinomBoundarySeq_lt_succ`, and
  `strictMono_negBinomBoundarySeq`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2311_06877

/-! ### Boundary sequence `a_r(n)` and strict monotonicity -/

/-- For real shape parameter `r` and natural index `n`, the boundary partial negative-binomial
mass `(r / (n + r + 1)) ^ r` multiplied by the finite generalized binomial sum up to `n` at
`1 - r / (n + r + 1)`. -/
noncomputable def negBinomBoundarySeq (r : ℝ) (n : ℕ) : ℝ :=
  (r / ((n : ℝ) + r + 1)) ^ r *
    ∑ k ∈ Finset.range (n + 1),
      Ring.choose ((k : ℝ) + r - 1) k * (1 - r / ((n : ℝ) + r + 1)) ^ k

/-- Defining equation for `negBinomBoundarySeq`. -/
theorem negBinomBoundarySeq_def (r : ℝ) (n : ℕ) :
    negBinomBoundarySeq r n =
      (r / ((n : ℝ) + r + 1)) ^ r *
        ∑ k ∈ Finset.range (n + 1),
          Ring.choose ((k : ℝ) + r - 1) k * (1 - r / ((n : ℝ) + r + 1)) ^ k :=
  (rfl)

/-- At index zero, `negBinomBoundarySeq r 0` equals `(r / (r + 1)) ^ r`. -/
@[simp, grind =]
theorem negBinomBoundarySeq_zero (r : ℝ) :
    negBinomBoundarySeq r 0 = (r / (r + 1)) ^ r := by
  rw [negBinomBoundarySeq_def]
  simp

/-- For positive real shape `r` and any `n : ℕ`, `negBinomBoundarySeq r n` equals
`(1 / beta (n + 1) r)` times the incomplete Beta integral
`∫ x in 0..(r / (n + 1 + r)), x ^ (r - 1) * (1 - x) ^ n`. -/
theorem negBinomBoundarySeq_eq_one_div_beta_mul_integral {r : ℝ} (hr : 0 < r) (n : ℕ) :
    negBinomBoundarySeq r n =
      1 / beta ((n : ℝ) + 1) r *
        ∫ x in (0 : ℝ)..(r / ((n : ℝ) + 1 + r)), x ^ (r - 1) * (1 - x) ^ n := by
  rw [negBinomBoundarySeq_def]
  exact negBinomBoundary_sum_eq_one_div_beta_mul_integral n hr

/-- For positive real shape `r` and any `n : ℕ`, strict increase `negBinomBoundarySeq r n <
negBinomBoundarySeq r (n + 1)` is equivalent to the incomplete-Beta integral inequality scaling the
`n`-th integral by `(n + 1) / (n + 1 + r)`. -/
theorem negBinomBoundarySeq_lt_succ_iff_mul_integral_lt {r : ℝ} (hr : 0 < r) (n : ℕ) :
    negBinomBoundarySeq r n < negBinomBoundarySeq r (n + 1) ↔
      ((n : ℝ) + 1) / ((n : ℝ) + 1 + r) *
          (∫ x in (0 : ℝ)..(r / ((n : ℝ) + 1 + r)), x ^ (r - 1) * (1 - x) ^ n) <
        ∫ x in (0 : ℝ)..(r / ((n : ℝ) + 2 + r)), x ^ (r - 1) * (1 - x) ^ (n + 1) := by
  rw [negBinomBoundarySeq_eq_one_div_beta_mul_integral hr n,
    negBinomBoundarySeq_eq_one_div_beta_mul_integral hr (n + 1)]
  have hshift_int : (((n + 1 : ℕ) : ℝ) + 1 + r) = (n : ℝ) + 2 + r := by
    push_cast
    ring
  have hshift_beta : (((n + 1 : ℕ) : ℝ) + 1) = ((n : ℝ) + 1) + 1 := by
    push_cast
    ring
  rw [hshift_int, hshift_beta]
  have hb1 : 0 < beta ((n : ℝ) + 1) r := beta_pos (by positivity) hr
  have hb2 : 0 < beta (((n : ℝ) + 1) + 1) r := beta_pos (by positivity) hr
  have hrec : beta (((n : ℝ) + 1) + 1) r =
      ((n : ℝ) + 1) / ((n : ℝ) + 1 + r) * beta ((n : ℝ) + 1) r :=
    beta_add_one_left (by positivity) (by positivity)
  rw [← mul_lt_mul_iff_right₀ hb2]
  have hlhs :
      beta (((n : ℝ) + 1) + 1) r *
          (1 / beta ((n : ℝ) + 1) r *
            ∫ x in (0 : ℝ)..(r / ((n : ℝ) + 1 + r)), x ^ (r - 1) * (1 - x) ^ n) =
        ((n : ℝ) + 1) / ((n : ℝ) + 1 + r) *
          ∫ x in (0 : ℝ)..(r / ((n : ℝ) + 1 + r)), x ^ (r - 1) * (1 - x) ^ n := by
    rw [hrec]
    field_simp [hb1.ne']
  have hrhs :
      beta (((n : ℝ) + 1) + 1) r *
          (1 / beta (((n : ℝ) + 1) + 1) r *
            ∫ x in (0 : ℝ)..(r / ((n : ℝ) + 2 + r)), x ^ (r - 1) * (1 - x) ^ (n + 1)) =
        ∫ x in (0 : ℝ)..(r / ((n : ℝ) + 2 + r)), x ^ (r - 1) * (1 - x) ^ (n + 1) := by
    field_simp [hb2.ne']
  rw [hlhs, hrhs]

/-- For positive real shape `r` and any `n : ℕ`, strict increase `negBinomBoundarySeq r n <
negBinomBoundarySeq r (n + 1)` is equivalent to comparing the finite-interval integral of
`(u - 1) ^ (n + 1) * u ^ (-n - r - 2)` on `[(n + 1 + r) / r, (n + 2 + r) / r]` against the improper
integral of `(u - 1) ^ n * u ^ (-n - r - 2) * (r * u / (n + 1 + r) - 1)` on
`((n + 1 + r) / r, ∞)`. -/
theorem negBinomBoundarySeq_lt_succ_iff_integral_lt_integral_Ioi {r : ℝ} (hr : 0 < r) (n : ℕ) :
    negBinomBoundarySeq r n < negBinomBoundarySeq r (n + 1) ↔
      (∫ u in (((n : ℝ) + 1 + r) / r)..(((n : ℝ) + 2 + r) / r),
          (u - 1) ^ (n + 1) * u ^ (-(n : ℝ) - r - 2)) <
        ∫ u in Ioi (((n : ℝ) + 1 + r) / r),
          (u - 1) ^ n * u ^ (-(n : ℝ) - r - 2) * (r * u / ((n : ℝ) + 1 + r) - 1) := by
  rw [negBinomBoundarySeq_lt_succ_iff_mul_integral_lt hr n]
  let c1 : ℝ := r / ((n : ℝ) + 1 + r)
  let c2 : ℝ := r / ((n : ℝ) + 2 + r)
  let A : ℝ := ((n : ℝ) + 1 + r) / r
  let B : ℝ := ((n : ℝ) + 2 + r) / r
  let g1 : ℝ → ℝ := fun u ↦ (u - 1) ^ n * u ^ (-(n : ℝ) - r - 1)
  let g2 : ℝ → ℝ := fun u ↦ (u - 1) ^ (n + 1) * u ^ (-(n : ℝ) - r - 2)
  have hc1_pos : 0 < c1 := by dsimp [c1]; positivity
  have hc1_le : c1 ≤ 1 := by
    dsimp [c1]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc2_pos : 0 < c2 := by dsimp [c2]; positivity
  have hc2_le : c2 ≤ 1 := by
    dsimp [c2]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1c1 : 1 / c1 = A := by
    dsimp [c1, A]
    field_simp [hr.ne']
  have h1c2 : 1 / c2 = B := by
    dsimp [c2, B]
    field_simp [hr.ne']
  have hab : A < B := by
    dsimp [A, B]
    exact div_lt_div_of_pos_right (by linarith) hr
  have hexp_succ : -(((n + 1 : ℕ) : ℝ)) - r - 1 = -(n : ℝ) - r - 2 := by
    push_cast
    ring
  have hIn : ∫ x in (0 : ℝ)..c1, x ^ (r - 1) * (1 - x) ^ n = ∫ u in Ioi A, g1 u := by
    rw [integral_rpow_sub_one_mul_one_sub_pow_eq_integral_Ioi n hr hc1_pos hc1_le, h1c1]
  have hIn1 : ∫ x in (0 : ℝ)..c2, x ^ (r - 1) * (1 - x) ^ (n + 1) = ∫ u in Ioi B, g2 u := by
    rw [integral_rpow_sub_one_mul_one_sub_pow_eq_integral_Ioi (n + 1) hr hc2_pos hc2_le, h1c2]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp [g2]
    rw [hexp_succ]
  have hg1_int : IntegrableOn g1 (Ioi A) := by
    simpa only [h1c1] using integrableOn_Ioi_sub_one_pow_mul_rpow_neg n hr hc1_pos hc1_le
  have hg2_int : IntegrableOn g2 (Ioi A) := by
    have hraw := integrableOn_Ioi_sub_one_pow_mul_rpow_neg (n + 1) hr hc1_pos hc1_le
    rw [h1c1] at hraw
    refine hraw.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp [g2]
    rw [hexp_succ]
  have hsplit : ∫ u in Ioi A, g2 u = (∫ u in A..B, g2 u) + ∫ u in Ioi B, g2 u := by
    rw [← Ioc_union_Ioi_eq_Ioi hab.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hg2_int.mono_set Ioc_subset_Ioi_self) (hg2_int.mono_set (Ioi_subset_Ioi hab.le)),
      intervalIntegral.integral_of_le hab.le]
  have hcomb :
      (∫ u in Ioi A, g2 u) - ((n : ℝ) + 1) / ((n : ℝ) + 1 + r) * (∫ u in Ioi A, g1 u) =
        ∫ u in Ioi A,
          (u - 1) ^ n * u ^ (-(n : ℝ) - r - 2) * (r * u / ((n : ℝ) + 1 + r) - 1) := by
    rw [← integral_const_mul, ← integral_sub hg2_int (hg1_int.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have ha_pos : 0 < A := by dsimp [A]; positivity
    have hu0 : 0 < u := lt_trans ha_pos hu
    have hexp1 : -(n : ℝ) - r - 1 = (-(n : ℝ) - r - 2) + 1 := by ring
    dsimp [g1, g2]
    rw [hexp1, Real.rpow_add_one hu0.ne', pow_succ]
    have hden : (n : ℝ) + 1 + r ≠ 0 := by positivity
    field_simp [hden]
    ring
  change ((n : ℝ) + 1) / ((n : ℝ) + 1 + r) * (∫ x in (0 : ℝ)..c1, x ^ (r - 1) * (1 - x) ^ n) <
      (∫ x in (0 : ℝ)..c2, x ^ (r - 1) * (1 - x) ^ (n + 1)) ↔
    (∫ u in A..B, g2 u) <
      ∫ u in Ioi A, (u - 1) ^ n * u ^ (-(n : ℝ) - r - 2) * (r * u / ((n : ℝ) + 1 + r) - 1)
  rw [hIn, hIn1, ← hcomb]
  constructor <;> intro h <;> linarith [hsplit]

/-- For positive real shape `r`, each term of `negBinomBoundarySeq r` is strictly less than the
next term. -/
theorem negBinomBoundarySeq_lt_succ {r : ℝ} (hr : 0 < r) (n : ℕ) :
    negBinomBoundarySeq r n < negBinomBoundarySeq r (n + 1) := by
  rw [negBinomBoundarySeq_lt_succ_iff_integral_lt_integral_Ioi hr n,
    integral_Ioi_sub_one_pow_mul_rpow_mul_div_sub_one n hr]
  exact integral_sub_one_pow_succ_mul_rpow_lt n hr

/-- For positive real shape `r`, the boundary sequence `negBinomBoundarySeq r` is strictly
increasing on `ℕ`. -/
theorem strictMono_negBinomBoundarySeq {r : ℝ} (hr : 0 < r) :
    StrictMono (negBinomBoundarySeq r) :=
  strictMono_nat_of_lt_succ (negBinomBoundarySeq_lt_succ hr)

/-! ### Sub-interval partition and sub-interval infimum -/

private lemma pos_and_le_one_of_mem_Ioc {r p : ℝ} {n : ℕ} (hr : 0 < r)
    (hp : p ∈ Ioc (r / ((n : ℝ) + r + 1)) (r / ((n : ℝ) + r))) : 0 < p ∧ p ≤ 1 := by
  refine ⟨lt_trans (by positivity) hp.1, hp.2.trans ?_⟩
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- For `0 < r`, `0 < p ≤ 1`, and `n : ℕ`, the natural floor of the negative-binomial mean
`r * (1 - p) / p` equals `n` if and only if `p ∈ Ioc (r / (n + r + 1)) (r / (n + r))`. -/
theorem floor_mean_eq_iff_mem_Ioc {r p : ℝ} (hr : 0 < r) (hp : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    ⌊r * (1 - p) / p⌋₊ = n ↔ p ∈ Ioc (r / ((n : ℝ) + r + 1)) (r / ((n : ℝ) + r)) := by
  have hmean0 : 0 ≤ r * (1 - p) / p :=
    div_nonneg (mul_nonneg hr.le (sub_nonneg.mpr hp1)) hp.le
  rw [Nat.floor_eq_iff hmean0, mem_Ioc]
  have hden0 : 0 < (n : ℝ) + r := by positivity
  have hden1 : 0 < (n : ℝ) + r + 1 := by positivity
  have hle : (n : ℝ) ≤ r * (1 - p) / p ↔ p ≤ r / ((n : ℝ) + r) := by
    rw [le_div_iff₀ hp, le_div_iff₀' hden0]
    constructor <;> intro h <;> linarith
  have hlt : r * (1 - p) / p < (n : ℝ) + 1 ↔ r / ((n : ℝ) + r + 1) < p := by
    rw [div_lt_iff₀ hp, div_lt_iff₀' hden1]
    constructor <;> intro h <;> linarith
  rw [hle, hlt, and_comm]

/-- On `p ∈ Ioc (r / (n + r + 1)) (r / (n + r))` for `0 < r`, the cumulative negative-binomial
probability at the mean `r * (1 - p) / p` equals the finite polynomial sum up to `n`. -/
theorem negativeBinomialMeasure_real_le_mean_eq_sum_of_mem_Ioc {r p : ℝ} {n : ℕ} (hr : 0 < r)
    (hp : p ∈ Ioc (r / ((n : ℝ) + r + 1)) (r / ((n : ℝ) + r))) :
    (negativeBinomialMeasure r p).real {k : ℕ | (k : ℝ) ≤ r * (1 - p) / p} =
      ∑ k ∈ Finset.range (n + 1), Ring.choose ((k : ℝ) + r - 1) k * p ^ r * (1 - p) ^ k := by
  obtain ⟨hp0, hp1⟩ := pos_and_le_one_of_mem_Ioc hr hp
  rw [negativeBinomialMeasure_real_le_eq_sum_choose hr hp0 hp1,
    (floor_mean_eq_iff_mem_Ioc hr hp0 hp1 n).mpr hp]

/-- For `0 < r` and natural numbers `k ≤ n`, the function `p ↦ p ^ r * (1 - p) ^ k` is strictly
increasing on `[r / (n + r + 1), r / (n + r)]`. -/
theorem strictMonoOn_rpow_mul_one_sub_pow {r : ℝ} {n k : ℕ} (hr : 0 < r) (hkn : k ≤ n) :
    StrictMonoOn (fun p : ℝ ↦ p ^ r * (1 - p) ^ k)
      (Icc (r / ((n : ℝ) + r + 1)) (r / ((n : ℝ) + r))) := by
  let a : ℝ := r / ((n : ℝ) + r + 1)
  let b : ℝ := r / ((n : ℝ) + r)
  have ha0 : 0 < a := by dsimp [a]; positivity
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro p hp q hq hpq
    simp only [pow_zero, mul_one]
    exact Real.rpow_lt_rpow (ha0.le.trans hp.1) hpq hr
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hk hkn)
    have hb_lt_one : b < 1 := by
      dsimp [b]
      rw [div_lt_one (by positivity)]
      linarith
    have hcont : ContinuousOn (fun p : ℝ ↦ p ^ r * (1 - p) ^ k) (Icc a b) :=
      ((Real.continuous_rpow_const hr.le).mul (by fun_prop)).continuousOn
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hcont fun p hp ↦ ?_
    rw [interior_Icc] at hp
    have hp0 : 0 < p := lt_trans ha0 hp.1
    have hp1 : 0 < 1 - p := by linarith [hp.2, hb_lt_one]
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ r) (r * p ^ (r - 1)) p :=
      Real.hasDerivAt_rpow_const (Or.inl hp0.ne')
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ k) ((k : ℝ) * (1 - p) ^ (k - 1) * (-1)) p := by
      simpa only [zero_sub] using (((hasDerivAt_id' p).const_sub 1).fun_pow k)
    have hderiv : HasDerivAt (fun t : ℝ ↦ t ^ r * (1 - t) ^ k)
        (p ^ (r - 1) * (1 - p) ^ (k - 1) * (r - (r + (k : ℝ)) * p)) p := by
      refine (h1.mul h2).congr_deriv ?_
      have hpr : p ^ r = p ^ (r - 1) * p := by
        rw [← Real.rpow_add_one hp0.ne', sub_add_cancel]
      have h1pk : (1 - p) ^ k = (1 - p) ^ (k - 1) * (1 - p) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
      rw [hpr, h1pk]
      ring
    rw [hderiv.deriv]
    have hfac_pos : 0 < p ^ (r - 1) * (1 - p) ^ (k - 1) := by positivity
    have hlin_pos : 0 < r - (r + (k : ℝ)) * p := by
      have hk_le_n : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
      have hpb : p < r / ((n : ℝ) + r) := hp.2
      have hmul1 : (r + (k : ℝ)) * p < (r + (k : ℝ)) * (r / ((n : ℝ) + r)) :=
        mul_lt_mul_of_pos_left hpb (by positivity)
      have hmul2 : (r + (k : ℝ)) * (r / ((n : ℝ) + r)) ≤ (r + (n : ℝ)) * (r / ((n : ℝ) + r)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hmul3 : (r + (n : ℝ)) * (r / ((n : ℝ) + r)) = r := by
        have hden : (n : ℝ) + r ≠ 0 := by positivity
        field_simp [hden]
        ring
      linarith
    exact mul_pos hfac_pos hlin_pos

/-- For `0 < r` and `p ∈ Ioc (r / (n + r + 1)) (r / (n + r))`, the boundary value
`negBinomBoundarySeq r n` is strictly below `P(NB(r, p) ≤ r * (1 - p) / p)`. -/
theorem negBinomBoundarySeq_lt_of_mem_Ioc {r p : ℝ} {n : ℕ} (hr : 0 < r)
    (hp : p ∈ Ioc (r / ((n : ℝ) + r + 1)) (r / ((n : ℝ) + r))) :
    negBinomBoundarySeq r n <
      (negativeBinomialMeasure r p).real {k : ℕ | (k : ℝ) ≤ r * (1 - p) / p} := by
  rw [negativeBinomialMeasure_real_le_mean_eq_sum_of_mem_Ioc hr hp, negBinomBoundarySeq_def,
    Finset.mul_sum]
  let a : ℝ := r / ((n : ℝ) + r + 1)
  let b : ℝ := r / ((n : ℝ) + r)
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr (hp.1.le.trans hp.2)
  have hp_mem : p ∈ Icc a b := ⟨hp.1.le, hp.2⟩
  refine Finset.sum_lt_sum_of_nonempty Finset.nonempty_range_add_one fun k hk ↦ ?_
  have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have hmono := strictMonoOn_rpow_mul_one_sub_pow hr hkn ha_mem hp_mem hp.1
  have hchoose_pos : 0 < Ring.choose ((k : ℝ) + r - 1) k := by
    rw [choose_add_sub_one_eq_gamma_div k hr]
    exact div_pos (Real.Gamma_pos_of_pos (by positivity))
      (mul_pos (by positivity) (Real.Gamma_pos_of_pos hr))
  calc
    (r / ((n : ℝ) + r + 1)) ^ r *
        (Ring.choose ((k : ℝ) + r - 1) k * (1 - r / ((n : ℝ) + r + 1)) ^ k) =
      Ring.choose ((k : ℝ) + r - 1) k * (a ^ r * (1 - a) ^ k) := by
        dsimp [a]
        ring
    _ < Ring.choose ((k : ℝ) + r - 1) k * (p ^ r * (1 - p) ^ k) :=
      mul_lt_mul_of_pos_left hmono hchoose_pos
    _ = Ring.choose ((k : ℝ) + r - 1) k * p ^ r * (1 - p) ^ k := by ring

private lemma tendsto_negativeBinomialMeasure_real_le_mean_nhdsGT_subinterval {r : ℝ} (hr : 0 < r)
    (n : ℕ) :
    Tendsto
      (fun p : ℝ ↦ (negativeBinomialMeasure r p).real {k : ℕ | (k : ℝ) ≤ r * (1 - p) / p})
      (𝓝[>] (r / ((n : ℝ) + r + 1)))
      (𝓝 (negBinomBoundarySeq r n)) := by
  let a : ℝ := r / ((n : ℝ) + r + 1)
  let b : ℝ := r / ((n : ℝ) + r)
  let G : ℝ → ℝ := fun p ↦
    ∑ k ∈ Finset.range (n + 1), Ring.choose ((k : ℝ) + r - 1) k * p ^ r * (1 - p) ^ k
  have hab : a < b := by
    dsimp [a, b]
    exact div_lt_div_of_pos_left hr (by positivity) (by linarith)
  have hcontG : Continuous G := by
    have hrpow : Continuous fun p : ℝ ↦ p ^ r := Real.continuous_rpow_const hr.le
    dsimp [G]
    fun_prop
  have hGa : G a = negBinomBoundarySeq r n := by
    dsimp [G, a]
    rw [negBinomBoundarySeq_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have htendG : Tendsto G (𝓝[>] a) (𝓝 (negBinomBoundarySeq r n)) := by
    rw [← hGa]
    exact hcontG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine htendG.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hab] with p hp
  exact (negativeBinomialMeasure_real_le_mean_eq_sum_of_mem_Ioc hr hp).symm

/-- For `0 < r` and `n : ℕ`, `negBinomBoundarySeq r n` is the greatest lower bound of
`P(NB(r, p) ≤ r * (1 - p) / p)` as `p` ranges over `Ioc (r / (n + r + 1)) (r / (n + r))`. -/
theorem isGLB_negativeBinomialMeasure_real_le_mean_Ioc {r : ℝ} (hr : 0 < r) (n : ℕ) :
    IsGLB
      ((fun p : ℝ ↦ (negativeBinomialMeasure r p).real {k : ℕ | (k : ℝ) ≤ r * (1 - p) / p}) ''
        Ioc (r / ((n : ℝ) + r + 1)) (r / ((n : ℝ) + r)))
      (negBinomBoundarySeq r n) := by
  let a : ℝ := r / ((n : ℝ) + r + 1)
  let b : ℝ := r / ((n : ℝ) + r)
  let F : ℝ → ℝ :=
    fun p ↦ (negativeBinomialMeasure r p).real {k : ℕ | (k : ℝ) ≤ r * (1 - p) / p}
  have hab : a < b := by
    dsimp [a, b]
    exact div_lt_div_of_pos_left hr (by positivity) (by linarith)
  refine ⟨?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (negBinomBoundarySeq_lt_of_mem_Ioc hr hp).le
  · intro c hc
    have hevt : ∀ᶠ p in 𝓝[>] a, c ≤ F p := by
      filter_upwards [Ioc_mem_nhdsGT hab] with p hp
      exact hc ⟨p, hp, rfl⟩
    exact ge_of_tendsto (tendsto_negativeBinomialMeasure_real_le_mean_nhdsGT_subinterval hr n) hevt

/-- For `0 < r` and `n : ℕ`, the infimum of `P(NB(r, p) ≤ r * (1 - p) / p)` over
`p ∈ Ioc (r / (n + r + 1)) (r / (n + r))` equals `negBinomBoundarySeq r n`. -/
theorem sInf_negativeBinomialMeasure_real_le_mean_Ioc {r : ℝ} (hr : 0 < r) (n : ℕ) :
    sInf
      ((fun p : ℝ ↦ (negativeBinomialMeasure r p).real {k : ℕ | (k : ℝ) ≤ r * (1 - p) / p}) ''
        Ioc (r / ((n : ℝ) + r + 1)) (r / ((n : ℝ) + r))) =
      negBinomBoundarySeq r n := by
  have hab : r / ((n : ℝ) + r + 1) < r / ((n : ℝ) + r) :=
    div_lt_div_of_pos_left hr (by positivity) (by linarith)
  exact (isGLB_negativeBinomialMeasure_real_le_mean_Ioc hr n).csInf_eq
    ((nonempty_Ioc.mpr hab).image _)

/-! ### Main theorem for the negative binomial distribution -/

/-- For any positive real shape `r` and success probability `p ∈ (0, 1]`, the probability that a
negative binomial law `NB(r, p)` is at most its mean `r * (1 - p) / p` is strictly greater than
`(r / (r + 1)) ^ r`. -/
theorem lt_negativeBinomialMeasure_real_le_mean {r p : ℝ} (hr : 0 < r) (hp : 0 < p)
    (hp1 : p ≤ 1) :
    (r / (r + 1)) ^ r <
      (negativeBinomialMeasure r p).real {k : ℕ | (k : ℝ) ≤ r * (1 - p) / p} := by
  let n : ℕ := ⌊r * (1 - p) / p⌋₊
  have hp_mem : p ∈ Ioc (r / ((n : ℝ) + r + 1)) (r / ((n : ℝ) + r)) :=
    (floor_mean_eq_iff_mem_Ioc hr hp hp1 n).mp rfl
  have hmono : negBinomBoundarySeq r 0 ≤ negBinomBoundarySeq r n :=
    (strictMono_negBinomBoundarySeq hr).monotone (Nat.zero_le n)
  rw [← negBinomBoundarySeq_zero r]
  exact lt_of_le_of_lt hmono (negBinomBoundarySeq_lt_of_mem_Ioc hr hp_mem)

/-- As `p` approaches `r / (r + 1)` from the right, `P(NB(r, p) ≤ r * (1 - p) / p)` converges to
`(r / (r + 1)) ^ r`. -/
theorem tendsto_negativeBinomialMeasure_real_le_mean_nhdsGT {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto
      (fun p : ℝ ↦ (negativeBinomialMeasure r p).real {k : ℕ | (k : ℝ) ≤ r * (1 - p) / p})
      (𝓝[>] (r / (r + 1)))
      (𝓝 ((r / (r + 1)) ^ r)) := by
  simpa using tendsto_negativeBinomialMeasure_real_le_mean_nhdsGT_subinterval hr 0

/-- For any positive real shape `r`, `(r / (r + 1)) ^ r` is the greatest lower bound of
`P(NB(r, p) ≤ r * (1 - p) / p)` over `p ∈ (0, 1]`. -/
theorem isGLB_negativeBinomialMeasure_real_le_mean {r : ℝ} (hr : 0 < r) :
    IsGLB
      ((fun p : ℝ ↦ (negativeBinomialMeasure r p).real {k : ℕ | (k : ℝ) ≤ r * (1 - p) / p}) ''
        Ioc 0 1)
      ((r / (r + 1)) ^ r) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (lt_negativeBinomialMeasure_real_le_mean hr hp.1 hp.2).le
  · intro c hc
    have hlt1 : r / (r + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hpos : 0 < r / (r + 1) := by positivity
    have hevt : ∀ᶠ p in 𝓝[>] (r / (r + 1)),
        c ≤ (negativeBinomialMeasure r p).real {k : ℕ | (k : ℝ) ≤ r * (1 - p) / p} := by
      filter_upwards [Ioc_mem_nhdsGT hlt1] with p hp
      exact hc ⟨p, ⟨lt_trans hpos hp.1, hp.2⟩, rfl⟩
    exact ge_of_tendsto (tendsto_negativeBinomialMeasure_real_le_mean_nhdsGT hr) hevt

/-- For any positive real shape `r`, the infimum over `p ∈ (0, 1]` of the probability that a
negative binomial law `NB(r, p)` does not exceed its mean `r * (1 - p) / p` equals
`(r / (r + 1)) ^ r`. -/
theorem sInf_negativeBinomialMeasure_real_le_mean {r : ℝ} (hr : 0 < r) :
    sInf
      ((fun p : ℝ ↦ (negativeBinomialMeasure r p).real {k : ℕ | (k : ℝ) ≤ r * (1 - p) / p}) ''
        Ioc 0 1) =
      (r / (r + 1)) ^ r :=
  (isGLB_negativeBinomialMeasure_real_le_mean hr).csInf_eq ((nonempty_Ioc.mpr zero_lt_one).image _)

/-- Subtype-indexed infimum form of `(r / (r + 1)) ^ r` for the negative binomial cumulative
probability at the mean over `p : Ioc (0 : ℝ) 1`. -/
theorem iInf_negativeBinomialMeasure_real_le_mean {r : ℝ} (hr : 0 < r) :
    (⨅ p : Ioc (0 : ℝ) 1,
      (negativeBinomialMeasure r (p : ℝ)).real
        {k : ℕ | (k : ℝ) ≤ r * (1 - (p : ℝ)) / (p : ℝ)}) =
      (r / (r + 1)) ^ r := by
  rw [← sInf_negativeBinomialMeasure_real_le_mean hr, Set.image_eq_range, sInf_range]

/-- Cumulative-distribution-function form of the infimum `(r / (r + 1)) ^ r` for the real-cast
negative binomial law evaluated at its mean `r * (1 - p) / p` over `p ∈ (0, 1]`. -/
theorem sInf_cdf_map_cast_negativeBinomialMeasure_at_mean {r : ℝ} (hr : 0 < r) :
    sInf
      ((fun p : ℝ ↦
        cdf ((negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) (r * (1 - p) / p)) ''
        Ioc 0 1) =
      (r / (r + 1)) ^ r := by
  have himg :
      ((fun p : ℝ ↦
          cdf ((negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) (r * (1 - p) / p)) ''
        Ioc 0 1) =
      ((fun p : ℝ ↦ (negativeBinomialMeasure r p).real {k : ℕ | (k : ℝ) ≤ r * (1 - p) / p}) ''
        Ioc 0 1) := by
    refine Set.image_congr fun p hp ↦ ?_
    let _ := isProbabilityMeasure_negativeBinomialMeasure hr.le hp.1 hp.2
    rw [Measure.cdf_map _ _ (by fun_prop)]
    rfl
  rw [himg, sInf_negativeBinomialMeasure_real_le_mean hr]

private lemma measureReal_le_expectation_eq_of_hasLaw_negativeBinomialMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ} {r p : ℝ}
    (hX : HasLaw X (negativeBinomialMeasure r p) P) (hr : 0 < r) (hp : 0 < p) (hp1 : p ≤ 1) :
    P.real {ω | (X ω : ℝ) ≤ ∫ ω', (X ω' : ℝ) ∂P} =
      (negativeBinomialMeasure r p).real {k : ℕ | (k : ℝ) ≤ r * (1 - p) / p} := by
  have hXcast :
      HasLaw (fun ω ↦ (X ω : ℝ)) ((negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map
      (by fun_prop : AEMeasurable (Nat.cast : ℕ → ℝ) (negativeBinomialMeasure r p))).fun_comp hX
  have hexp : ∫ ω', (X ω' : ℝ) ∂P = r * (1 - p) / p := by
    rw [hXcast.integral_eq, integral_id_map_cast_negativeBinomialMeasure hr.le hp hp1]
  rw [hexp]
  exact hX.measureReal_eq (p := fun k : ℕ ↦ (k : ℝ) ≤ r * (1 - p) / p) .of_discrete

/-- Random-variable form of the strict lower bound: if `X` has law `negativeBinomialMeasure r p`
with `0 < r` and `0 < p ≤ 1`, then `(r / (r + 1)) ^ r < P(X ≤ E[X])`. -/
theorem lt_measureReal_le_expectation_of_hasLaw_negativeBinomialMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ} {r p : ℝ}
    (hX : HasLaw X (negativeBinomialMeasure r p) P) (hr : 0 < r) (hp : 0 < p) (hp1 : p ≤ 1) :
    (r / (r + 1)) ^ r < P.real {ω | (X ω : ℝ) ≤ ∫ ω', (X ω' : ℝ) ∂P} := by
  rw [measureReal_le_expectation_eq_of_hasLaw_negativeBinomialMeasure hX hr hp hp1]
  exact lt_negativeBinomialMeasure_real_le_mean hr hp hp1

/-- Random-variable family form of the infimum: for any family of random variables `X p` indexed by
`p : Ioc (0 : ℝ) 1` having law `negativeBinomialMeasure r p` (`0 < r`), the infimum of
`P(X p ≤ E[X p])` equals `(r / (r + 1)) ^ r`. -/
theorem sInf_measureReal_le_expectation_of_hasLaw_negativeBinomialMeasure
    {Ω : Ioc (0 : ℝ) 1 → Type*} [∀ p, MeasurableSpace (Ω p)] {P : ∀ p, Measure (Ω p)}
    {X : ∀ p, Ω p → ℕ} {r : ℝ} (hr : 0 < r)
    (hX : ∀ p : Ioc (0 : ℝ) 1, HasLaw (X p) (negativeBinomialMeasure r (p : ℝ)) (P p)) :
    sInf
      (Set.range fun p : Ioc (0 : ℝ) 1 ↦
        (P p).real {ω | (X p ω : ℝ) ≤ ∫ ω', (X p ω' : ℝ) ∂(P p)}) =
      (r / (r + 1)) ^ r := by
  have hrange :
      (Set.range fun p : Ioc (0 : ℝ) 1 ↦
          (P p).real {ω | (X p ω : ℝ) ≤ ∫ ω', (X p ω' : ℝ) ∂(P p)}) =
        ((fun p : ℝ ↦ (negativeBinomialMeasure r p).real {k : ℕ | (k : ℝ) ≤ r * (1 - p) / p}) ''
          Ioc 0 1) := by
    rw [Set.image_eq_range]
    refine congrArg Set.range (funext fun p ↦ ?_)
    exact measureReal_le_expectation_eq_of_hasLaw_negativeBinomialMeasure (hX p) hr p.2.1 p.2.2
  rw [hrange, sInf_negativeBinomialMeasure_real_le_mean hr]

/-! ### Affirmative resolution of the Pascal distribution conjecture -/

/-- For any positive integer `r` and success probability `p ∈ (0, 1]`, the probability that a
Pascal law `B^*(r, p)` is at most its mean `r / p` is strictly greater than
`((r : ℝ) / (r + 1)) ^ r`. -/
theorem lt_pascalMeasure_real_le_mean {r : ℕ} {p : ℝ} (hr : 0 < r) (hp : 0 < p) (hp1 : p ≤ 1) :
    ((r : ℝ) / ((r : ℝ) + 1)) ^ r < (pascalMeasure r p).real {j : ℕ | (j : ℝ) ≤ (r : ℝ) / p} := by
  rw [← negativeBinomialMeasure_real_le_mean_eq_pascalMeasure_real_le_mean hr hp hp1,
    ← Real.rpow_natCast]
  exact lt_negativeBinomialMeasure_real_le_mean (Nat.cast_pos.mpr hr) hp hp1

/-- For any positive integer `r`, `((r : ℝ) / (r + 1)) ^ r` is the greatest lower bound of
`P(B^*(r, p) ≤ r / p)` over `p ∈ (0, 1]`. -/
theorem isGLB_pascalMeasure_real_le_mean {r : ℕ} (hr : 0 < r) :
    IsGLB
      ((fun p : ℝ ↦ (pascalMeasure r p).real {j : ℕ | (j : ℝ) ≤ (r : ℝ) / p}) '' Ioc 0 1)
      (((r : ℝ) / ((r : ℝ) + 1)) ^ r) := by
  have himg :
      ((fun p : ℝ ↦ (pascalMeasure r p).real {j : ℕ | (j : ℝ) ≤ (r : ℝ) / p}) '' Ioc 0 1) =
        ((fun p : ℝ ↦
          (negativeBinomialMeasure (r : ℝ) p).real {k : ℕ | (k : ℝ) ≤ (r : ℝ) * (1 - p) / p}) ''
          Ioc 0 1) := by
    refine Set.image_congr fun p hp ↦ ?_
    exact (negativeBinomialMeasure_real_le_mean_eq_pascalMeasure_real_le_mean hr hp.1 hp.2).symm
  rw [himg, ← Real.rpow_natCast]
  exact isGLB_negativeBinomialMeasure_real_le_mean (Nat.cast_pos.mpr hr)

/-- For any positive integer `r`, the infimum over `p ∈ (0, 1]` of the probability that a Pascal
law `B^*(r, p)` does not exceed its mean `r / p` equals `((r : ℝ) / (r + 1)) ^ r`. -/
theorem sInf_pascalMeasure_real_le_mean {r : ℕ} (hr : 0 < r) :
    sInf ((fun p : ℝ ↦ (pascalMeasure r p).real {j : ℕ | (j : ℝ) ≤ (r : ℝ) / p}) '' Ioc 0 1) =
      ((r : ℝ) / ((r : ℝ) + 1)) ^ r :=
  (isGLB_pascalMeasure_real_le_mean hr).csInf_eq ((nonempty_Ioc.mpr zero_lt_one).image _)

/-- Subtype-indexed infimum form of `((r : ℝ) / (r + 1)) ^ r` for the Pascal cumulative probability
at the mean over `p : Ioc (0 : ℝ) 1`. -/
theorem iInf_pascalMeasure_real_le_mean {r : ℕ} (hr : 0 < r) :
    (⨅ p : Ioc (0 : ℝ) 1,
      (pascalMeasure r (p : ℝ)).real {j : ℕ | (j : ℝ) ≤ (r : ℝ) / (p : ℝ)}) =
      ((r : ℝ) / ((r : ℝ) + 1)) ^ r := by
  rw [← sInf_pascalMeasure_real_le_mean hr, Set.image_eq_range, sInf_range]

private lemma measureReal_le_expectation_eq_of_hasLaw_pascalMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℕ} {r : ℕ} {p : ℝ}
    (hY : HasLaw Y (pascalMeasure r p) P) (hr : 0 < r) (hp : 0 < p) (hp1 : p ≤ 1) :
    P.real {ω | (Y ω : ℝ) ≤ ∫ ω', (Y ω' : ℝ) ∂P} =
      (pascalMeasure r p).real {j : ℕ | (j : ℝ) ≤ (r : ℝ) / p} := by
  rw [integral_of_hasLaw_pascalMeasure hY hr hp hp1]
  exact hY.measureReal_eq (p := fun j : ℕ ↦ (j : ℝ) ≤ (r : ℝ) / p) .of_discrete

/-- Random-variable form of the strict lower bound for the Pascal distribution: if `Y` has law
`pascalMeasure r p` with `0 < r` and `0 < p ≤ 1`, then `((r : ℝ) / (r + 1)) ^ r < P(Y ≤ E[Y])`. -/
theorem lt_measureReal_le_expectation_of_hasLaw_pascalMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℕ} {r : ℕ} {p : ℝ}
    (hY : HasLaw Y (pascalMeasure r p) P) (hr : 0 < r) (hp : 0 < p) (hp1 : p ≤ 1) :
    ((r : ℝ) / ((r : ℝ) + 1)) ^ r < P.real {ω | (Y ω : ℝ) ≤ ∫ ω', (Y ω' : ℝ) ∂P} := by
  rw [measureReal_le_expectation_eq_of_hasLaw_pascalMeasure hY hr hp hp1]
  exact lt_pascalMeasure_real_le_mean hr hp hp1

/-- Random-variable family form of the Pascal conjecture: for any family of random variables `Y p`
indexed by `p : Ioc (0 : ℝ) 1` having law `pascalMeasure r p` (`0 < r`), the infimum of
`P(Y p ≤ E[Y p])` equals `((r : ℝ) / (r + 1)) ^ r`. -/
theorem sInf_measureReal_le_expectation_of_hasLaw_pascalMeasure
    {Ω : Ioc (0 : ℝ) 1 → Type*} [∀ p, MeasurableSpace (Ω p)] {P : ∀ p, Measure (Ω p)}
    {Y : ∀ p, Ω p → ℕ} {r : ℕ} (hr : 0 < r)
    (hY : ∀ p : Ioc (0 : ℝ) 1, HasLaw (Y p) (pascalMeasure r (p : ℝ)) (P p)) :
    sInf
      (Set.range fun p : Ioc (0 : ℝ) 1 ↦
        (P p).real {ω | (Y p ω : ℝ) ≤ ∫ ω', (Y p ω' : ℝ) ∂(P p)}) =
      ((r : ℝ) / ((r : ℝ) + 1)) ^ r := by
  have hrange :
      (Set.range fun p : Ioc (0 : ℝ) 1 ↦
          (P p).real {ω | (Y p ω : ℝ) ≤ ∫ ω', (Y p ω' : ℝ) ∂(P p)}) =
        ((fun p : ℝ ↦ (pascalMeasure r p).real {j : ℕ | (j : ℝ) ≤ (r : ℝ) / p}) '' Ioc 0 1) := by
    rw [Set.image_eq_range]
    refine congrArg Set.range (funext fun p ↦ ?_)
    exact measureReal_le_expectation_eq_of_hasLaw_pascalMeasure (hY p) hr p.2.1 p.2.2
  rw [hrange, sInf_pascalMeasure_real_le_mean hr]

/-! ### Concrete specializations at `r = 1, 2, 3` and fractional shape `r = 1 / 2` -/

/-- At shape `r = 1`, the infimum of `P(B^*(1, p) ≤ 1 / p)` over `p ∈ (0, 1]` equals `1 / 2`. -/
theorem sInf_pascalMeasure_one_real_le_mean :
    sInf ((fun p : ℝ ↦ (pascalMeasure 1 p).real {j : ℕ | (j : ℝ) ≤ 1 / p}) '' Ioc 0 1) =
      1 / 2 := by
  have h := sInf_pascalMeasure_real_le_mean (r := 1) (by decide)
  norm_num at h ⊢
  exact h

/-- At shape `r = 2`, the infimum of `P(B^*(2, p) ≤ 2 / p)` over `p ∈ (0, 1]` equals `4 / 9`. -/
theorem sInf_pascalMeasure_two_real_le_mean :
    sInf ((fun p : ℝ ↦ (pascalMeasure 2 p).real {j : ℕ | (j : ℝ) ≤ 2 / p}) '' Ioc 0 1) =
      4 / 9 := by
  have h := sInf_pascalMeasure_real_le_mean (r := 2) (by decide)
  norm_num at h ⊢
  exact h

/-- At shape `r = 3`, the infimum of `P(B^*(3, p) ≤ 3 / p)` over `p ∈ (0, 1]` equals `27 / 64`. -/
theorem sInf_pascalMeasure_three_real_le_mean :
    sInf ((fun p : ℝ ↦ (pascalMeasure 3 p).real {j : ℕ | (j : ℝ) ≤ 3 / p}) '' Ioc 0 1) =
      27 / 64 := by
  have h := sInf_pascalMeasure_real_le_mean (r := 3) (by decide)
  norm_num at h ⊢
  exact h

/-- At non-integer shape `r = 1 / 2`, the infimum of `P(NB(1 / 2, p) ≤ (1 / 2)(1 - p) / p)` over
`p ∈ (0, 1]` equals `(1 / 3) ^ (1 / 2)`. -/
theorem sInf_negativeBinomialMeasure_one_half_real_le_mean :
    sInf
      ((fun p : ℝ ↦
        (negativeBinomialMeasure (1 / 2) p).real {k : ℕ | (k : ℝ) ≤ (1 / 2) * (1 - p) / p}) ''
        Ioc 0 1) =
      (1 / 3 : ℝ) ^ (1 / 2 : ℝ) := by
  rw [sInf_negativeBinomialMeasure_real_le_mean (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

end Papers.arxiv_2311_06877

end
