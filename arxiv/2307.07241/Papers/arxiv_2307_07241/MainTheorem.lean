module

/- Source paper attribution (adapted work): Adapted from "A universal right tail upper bound for
supercritical Galton-Watson processes with bounded offspring" by John Fernley and Emmanuel Jacob,
arXiv:2307.07241 (v2), https://arxiv.org/abs/2307.07241, Copyright © 2023 John Fernley and
Emmanuel Jacob, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode). Provided "as is" without warranties (see
Section 5 of CC BY 4.0). Modifications: adapted into an AI-generated Lean 4 formalization; no
endorsement by the original authors is implied. -/

public import «Papers».arxiv_2307_07241.BernsteinTail
public import «Papers».arxiv_2307_07241.InternalNodes
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Universal Right Tail Upper Bound for Supercritical Galton–Watson Processes

This module completes the formalization of Fernley–Jacob (`arXiv:2307.07241v2`), combining
Lemma 2.1 (`Papers.arxiv_2307_07241.InternalNodes`) and
Lemma 2.2 (`Papers.arxiv_2307_07241.BernsteinTail`) to prove
Theorem 1.1 (equation (2)) and Remark 1.3 (`c₁ = 1` for
large `x`, `c₂ = (log 3 - 1) / 40`), both on the canonical Ulam–Harris product space
`(List ℕ → ℕ, gwTreeMeasure μ)` and on arbitrary probability spaces `(Ω, P)` carrying an i.i.d.
offspring array `(ξ_{n,i})` and Galton–Watson recursion `Z_{n+1} = ∑_{i < Z_n} ξ_{n,i}`.

## Main declarations

- `Papers.arxiv_2307_07241.universalRightTailRate`: universal exponent constant
  `(Real.log 3 - 1) / 40`.
- `Papers.arxiv_2307_07241.gwTreeMeasure_real_martingale_ge_five_mul_le`: integer-grid bound
  `ℙ(W_n ≥ 5 a d r) ≤ exp(-(log 3 - 1) r) + exp(-(2/3) r)`.
- `Papers.arxiv_2307_07241.gwTreeMeasure_real_martingale_ge_le`,
  `Papers.arxiv_2307_07241.gwTreeMeasure_real_martingaleExtended_ge_le`,
  `Papers.arxiv_2307_07241.tail_GWBall_canonical`: Theorem 1.1 (`c₁ = 2`,
  `c₂ = (log 3 - 1) / 40`) on the canonical tree space for all `n ∈ ℕ∞` and `x ≥ 0`.
- `Papers.arxiv_2307_07241.gwTreeMeasure_real_martingale_ge_le_of_large`,
  `Papers.arxiv_2307_07241.gwTreeMeasure_real_martingaleExtended_ge_le_of_large`,
  `Papers.arxiv_2307_07241.gwTreeMeasure_real_martingaleExtended_ge_le_of_ge_160`: Remark 1.3
  (`c₁ = 1` for large `x`).
- `Papers.arxiv_2307_07241.hasLaw_gwDescendantMeasure_of_rec`,
  `Papers.arxiv_2307_07241.hasLaw_gwMartingale_of_gwProcess_rec`,
  `Papers.arxiv_2307_07241.ae_tendsto_of_gwProcess_rec`,
  `Papers.arxiv_2307_07241.measureReal_div_pow_ge_le_of_gwProcess_rec`,
  `Papers.arxiv_2307_07241.measureReal_limit_ge_le_of_tendsto_gwProcess_rec`,
  `Papers.arxiv_2307_07241.measureReal_div_pow_ge_le_of_gwProcess_rec_of_large`,
  `Papers.arxiv_2307_07241.measureReal_limit_ge_le_of_tendsto_gwProcess_rec_of_large`,
  `Papers.arxiv_2307_07241.tail_GWBall_of_hasLaw`, `Papers.arxiv_2307_07241.tail_GWBall`:
  arbitrary-probability-space transfers, unconditional martingale convergence proof, and
  Theorem 1.1.
- `Papers.arxiv_2307_07241.exists_nontrivial_tail_GWBall_witness`: joint non-vacuity and
  non-degeneracy witness on `binaryOffspringMeasure (1/4) 0 (3/4)` (`d = 2`, `m = 3/2`) and
  `Measure.infinitePi`.
- `Papers.arxiv_2307_07241.erratum_poisson_rate_product_ne`,
  `Papers.arxiv_2307_07241.erratum_poissonMeasure_tail_lt`,
  `Papers.arxiv_2307_07241.erratum_exp_mul_poisson_rate_gt_one`,
  `Papers.arxiv_2307_07241.erratum_leafWeightSum_at_numInternal_zero`,
  `Papers.arxiv_2307_07241.erratum_condExp_martingale_at_numInternal_zero`,
  `Papers.arxiv_2307_07241.erratum_condVar_martingale_at_numInternal_zero`:
  Lean counterexamples documenting the two compiled-source discrepancies in `arXiv:2307.07241v2`.

## Source correspondence

- `main.tex` (`arXiv:2307.07241v2`), Sections 1–2:
  - Theorem 1.1 (equation (2)):
    `Papers.arxiv_2307_07241.tail_GWBall`, `Papers.arxiv_2307_07241.tail_GWBall_canonical`,
    `Papers.arxiv_2307_07241.gwTreeMeasure_real_martingaleExtended_ge_le`.
  - Remark 1.3: `Papers.arxiv_2307_07241.universalRightTailRate`,
    `Papers.arxiv_2307_07241.gwTreeMeasure_real_martingaleExtended_ge_le_of_large`,
    `Papers.arxiv_2307_07241.measureReal_limit_ge_le_of_tendsto_gwProcess_rec_of_large`.
  - Section 2 integer-grid union bound:
    `Papers.arxiv_2307_07241.gwTreeMeasure_real_martingale_ge_five_mul_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2307_07241

open ProbabilityTheory

/-! ### 1. Universal constants and canonical-space tail bounds -/

section CanonicalSpaceBounds

/-- Universal exponential decay constant `c₂ = (Real.log 3 - 1) / 40` from Section 1. -/
def universalRightTailRate : ℝ := (Real.log 3 - 1) / 40

/-- Definitional unfolding of `Papers.arxiv_2307_07241.universalRightTailRate`. -/
theorem universalRightTailRate_def :
    universalRightTailRate = (Real.log 3 - 1) / 40 := by rfl

/-- Positivity of `Papers.arxiv_2307_07241.universalRightTailRate`. -/
theorem universalRightTailRate_pos : 0 < universalRightTailRate := by
  have hlog : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
  rw [universalRightTailRate_def]
  linarith

private lemma integrable_sq_of_Ioi_eq_zero' {μ : Measure ℕ} [IsProbabilityMeasure μ] {d : ℕ}
    (hμd : μ (Ioi d) = 0) : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ := by
  have hae_d : ∀ᵐ k : ℕ ∂μ, k ≤ d := by
    rw [ae_iff]; rwa [show {k : ℕ | ¬ k ≤ d} = Ioi d from by ext k; simp [mem_Ioi]]
  refine Integrable.of_bound (by fun_prop) ((d : ℝ) ^ 2) ?_
  filter_upwards [hae_d] with k hk
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) k]) (Nat.cast_le.mpr hk)

private lemma exp_neg_log_three_sub_one_eq :
    Real.exp (-(Real.log 3 - 1)) = Real.exp 1 / 3 := by
  rw [show -(Real.log 3 - 1) = 1 - Real.log 3 by ring, Real.exp_sub, Real.exp_log (by norm_num)]

private lemma exp_neg_log_three_sub_one_gt : (0.906 : ℝ) < Real.exp (-(Real.log 3 - 1)) := by
  rw [exp_neg_log_three_sub_one_eq]
  linarith [Real.exp_one_gt_d9]

private lemma exp_neg_log_three_sub_one_lt : Real.exp (-(Real.log 3 - 1)) < (0.907 : ℝ) := by
  rw [exp_neg_log_three_sub_one_eq]
  linarith [Real.exp_one_lt_d9]

private lemma exp_neg_two_thirds_lt : Real.exp (-(2 / 3 : ℝ)) < (50 / 97 : ℝ) := by
  have hexp_cube : (1.94 : ℝ) ^ 3 < (Real.exp (2 / 3 : ℝ)) ^ 3 := by
    have hpow : (Real.exp (2 / 3 : ℝ)) ^ 3 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    have h1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (1.94 : ℝ) ^ 3 < (2.718 : ℝ) ^ 2 := by norm_num
    exact h2.trans (pow_lt_pow_left₀ h1 (by norm_num) (by norm_num))
  have hgt : (1.94 : ℝ) < Real.exp (2 / 3 : ℝ) :=
    (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by norm_num)).mp hexp_cube
  rw [Real.exp_neg]
  calc (Real.exp (2 / 3 : ℝ))⁻¹ < (1.94 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hgt
    _ = (50 / 97 : ℝ) := by norm_num

private lemma exp_log_three_sub_one_add_exp_two_thirds_le {r : ℕ} (hr : 1 ≤ r) :
    Real.exp (-((Real.log 3 - 1) * (r : ℝ))) + Real.exp (-(2 / 3 : ℝ) * (r : ℝ)) ≤
      2 * Real.exp (-((Real.log 3 - 1) * ((r : ℝ) + 1))) := by
  set α : ℝ := Real.exp (-(Real.log 3 - 1))
  set β : ℝ := Real.exp (-(2 / 3 : ℝ))
  have hα_pos : 0 < α := Real.exp_pos _
  have hβ_pos : 0 < β := Real.exp_pos _
  have hα_gt : (0.906 : ℝ) < α := exp_neg_log_three_sub_one_gt
  have hα_lt : α < (0.907 : ℝ) := exp_neg_log_three_sub_one_lt
  have hβ_lt : β < (50 / 97 : ℝ) := exp_neg_two_thirds_lt
  have hβα : β ≤ α := by linarith
  have hsum1 : α + β ≤ 2 * α ^ 2 := by
    have h1 : α + β < 0.907 + 50 / 97 := add_lt_add hα_lt hβ_lt
    have h2 : (0.907 + 50 / 97 : ℝ) ≤ 2 * (0.906 : ℝ) ^ 2 := by norm_num
    have h3 : (0.906 : ℝ) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (by norm_num) hα_gt.le 2
    linarith
  have hr_eq : r = (r - 1) + 1 := by omega
  have hαr : Real.exp (-((Real.log 3 - 1) * (r : ℝ))) = α ^ r := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hβr : Real.exp (-(2 / 3 : ℝ) * (r : ℝ)) = β ^ r := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hαr1 : Real.exp (-((Real.log 3 - 1) * ((r : ℝ) + 1))) = α ^ (r + 1) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hαr, hβr, hαr1]
  conv_lhs => rw [hr_eq, pow_succ', pow_succ']
  have hβ_pow : β ^ (r - 1) ≤ α ^ (r - 1) := pow_le_pow_left₀ hβ_pos.le hβα (r - 1)
  have hβ_term : β * β ^ (r - 1) ≤ β * α ^ (r - 1) := mul_le_mul_of_nonneg_left hβ_pow hβ_pos.le
  calc α * α ^ (r - 1) + β * β ^ (r - 1)
      ≤ (α + β) * α ^ (r - 1) := by linarith
    _ ≤ (2 * α ^ 2) * α ^ (r - 1) := mul_le_mul_of_nonneg_right hsum1 (pow_nonneg hα_pos.le _)
    _ = 2 * α ^ (r + 1) := by
        have : r + 1 = 2 + (r - 1) := by omega
        rw [this, pow_add]; ring

private lemma five_div_seven_pow_add_exp_neg_two_thirds_pow_le {r : ℕ} (hr : 3 ≤ r) :
    ((7 / 5 : ℝ) ^ r)⁻¹ + Real.exp (-(2 / 3 : ℝ) * (r : ℝ)) ≤
      Real.exp (-((Real.log 3 - 1) * ((r : ℝ) + 1))) := by
  set α : ℝ := Real.exp (-(Real.log 3 - 1))
  set β : ℝ := Real.exp (-(2 / 3 : ℝ))
  have hα_pos : 0 < α := Real.exp_pos _
  have hβ_pos : 0 < β := Real.exp_pos _
  have hα_gt : (0.906 : ℝ) < α := exp_neg_log_three_sub_one_gt
  have hβ_lt : β < (50 / 97 : ℝ) := exp_neg_two_thirds_lt
  have h57_le_α : (5 / 7 : ℝ) ≤ α := by linarith
  have hβα : β ≤ α := by linarith
  have hinv_eq : ((7 / 5 : ℝ) ^ r)⁻¹ = (5 / 7 : ℝ) ^ r := by
    rw [← inv_pow]; norm_num
  have hβr : Real.exp (-(2 / 3 : ℝ) * (r : ℝ)) = β ^ r := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hαr1 : Real.exp (-((Real.log 3 - 1) * ((r : ℝ) + 1))) = α ^ (r + 1) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hinv_eq, hβr, hαr1]
  have hr_split : r = 3 + (r - 3) := by omega
  have hr1_split : r + 1 = 4 + (r - 3) := by omega
  have hsum3 : (5 / 7 : ℝ) ^ 3 + β ^ 3 ≤ α ^ 4 := by
    have hβ3 : β ^ 3 ≤ (50 / 97 : ℝ) ^ 3 := pow_le_pow_left₀ hβ_pos.le hβ_lt.le 3
    have hnum : (5 / 7 : ℝ) ^ 3 + (50 / 97 : ℝ) ^ 3 ≤ (0.906 : ℝ) ^ 4 := by norm_num
    have hα4 : (0.906 : ℝ) ^ 4 ≤ α ^ 4 := pow_le_pow_left₀ (by norm_num) hα_gt.le 4
    linarith
  have hpow_57 : (5 / 7 : ℝ) ^ (r - 3) ≤ α ^ (r - 3) :=
    pow_le_pow_left₀ (by norm_num) h57_le_α (r - 3)
  have hpow_β : β ^ (r - 3) ≤ α ^ (r - 3) :=
    pow_le_pow_left₀ hβ_pos.le hβα (r - 3)
  conv_lhs => rw [hr_split, pow_add, pow_add]
  rw [hr1_split, pow_add]
  calc (5 / 7 : ℝ) ^ 3 * (5 / 7 : ℝ) ^ (r - 3) + β ^ 3 * β ^ (r - 3)
      ≤ (5 / 7 : ℝ) ^ 3 * α ^ (r - 3) + β ^ 3 * α ^ (r - 3) :=
        add_le_add (mul_le_mul_of_nonneg_left hpow_57 (by positivity))
          (mul_le_mul_of_nonneg_left hpow_β (by positivity))
    _ = ((5 / 7 : ℝ) ^ 3 + β ^ 3) * α ^ (r - 3) := by ring
    _ ≤ α ^ 4 * α ^ (r - 3) := mul_le_mul_of_nonneg_right hsum3 (pow_nonneg hα_pos.le _)

/-- Combined Section 2 integer-grid tail bound (`main.tex`, Section 2): for any bounded
supercritical offspring measure `μ`, positive integer `r`, and `n : ℕ`,
`ℙ(W_n ≥ 5 a d r) ≤ exp (-(log 3 - 1) * r) + exp (-(2 / 3) * r)`. -/
theorem gwTreeMeasure_real_martingale_ge_five_mul_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {d : ℕ} (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (gwTreeMeasure μ).real {ω | 5 * (8 * offspringMean μ / (offspringMean μ - 1)) * (d : ℝ) *
        (r : ℝ) ≤ gwMartingale μ n ω} ≤
      Real.exp (-((Real.log 3 - 1) * (r : ℝ))) + Real.exp (-(2 / 3 : ℝ) * (r : ℝ)) := by
  set P := gwTreeMeasure μ
  set m := offspringMean μ
  set a := 8 * m / (m - 1)
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hm0 : 0 ≤ m := by linarith
  set A := {ω : List ℕ → ℕ | 5 * a * (d : ℝ) * (r : ℝ) ≤ gwMartingale μ n ω}
  set L := {ω : List ℕ → ℕ | (gwExploreDepth a d m r [] 0 ω).numInternal < r}
  set R := {ω : List ℕ → ℕ | r ≤ (gwExploreDepth a d m r [] 0 ω).numInternal}
  have hsub : A ⊆ (A ∩ L) ∪ R := fun ω hω ↦ by
    by_cases hlt : (gwExploreDepth a d m r [] 0 ω).numInternal < r
    · exact Or.inl ⟨hω, hlt⟩
    · exact Or.inr (Nat.le_of_not_lt hlt)
  have h1 : P.real A ≤ P.real (A ∩ L) + P.real R :=
    (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le (A ∩ L) R)
  have hL_le_one : P.real L ≤ 1 := measureReal_le_one
  have hbern := gwTreeMeasure_real_martingale_ge_and_numInternal_lt_le μ hμd hm hr n
  have hbern' : P.real (A ∩ L) ≤ Real.exp (-(2 / 3 : ℝ) * (r : ℝ)) := by
    have hmul : Real.exp (-(2 / 3 : ℝ) * (r : ℝ)) * P.real L ≤
        Real.exp (-(2 / 3 : ℝ) * (r : ℝ)) * 1 :=
      mul_le_mul_of_nonneg_left hL_le_one (Real.exp_pos _).le
    exact hbern.trans (hmul.trans_eq (mul_one _))
  have hint : P.real R ≤ Real.exp (-((Real.log 3 - 1) * (r : ℝ))) := by
    have h0 := gwTreeMeasure_real_numInternal_ge_le μ hμd hm hr
    rwa [internalNodeTailParam_def] at h0
  linarith only [h1, hbern', hint]

/-- Universal right tail upper bound (`c₁ = 2`, `c₂ = (log 3 - 1) / 40`) for finite generations
`n : ℕ` on the canonical tree space `(List ℕ → ℕ, gwTreeMeasure μ)`. -/
theorem gwTreeMeasure_real_martingale_ge_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {d : ℕ} (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (gwTreeMeasure μ).real {ω | x ≤ gwMartingale μ n ω} ≤
      2 * Real.exp (-universalRightTailRate * ((offspringMean μ - 1) / offspringMean μ) *
        (x / (d : ℝ))) := by
  set m := offspringMean μ
  set a := 8 * m / (m - 1)
  have hd2 : 2 ≤ d := two_le_of_Ioi_eq_zero_of_one_lt_offspringMean μ hμd hm
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hm_pos : 0 < m := by linarith
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have h5ad_pos : 0 < 5 * a * (d : ℝ) := by positivity
  set u := x / (5 * a * (d : ℝ))
  have hu_nn : 0 ≤ u := div_nonneg hx h5ad_pos.le
  have hexp_eq : -universalRightTailRate * ((m - 1) / m) * (x / (d : ℝ)) =
      -((Real.log 3 - 1) * u) := by
    rw [universalRightTailRate_def]
    dsimp [u, a]
    field_simp [hm_pos.ne', hm1_pos.ne', hd_pos.ne']
    ring
  rw [hexp_eq]
  have hlog_pos : 0 < Real.log 3 - 1 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr
    Real.exp_one_lt_three |> sub_pos.mpr
  by_cases hu1 : u < 1
  · have hprob1 : (gwTreeMeasure μ).real {ω | x ≤ gwMartingale μ n ω} ≤ 1 := measureReal_le_one
    have hrate_le : -(Real.log 3 - 1) ≤ -((Real.log 3 - 1) * u) := by
      have : (Real.log 3 - 1) * u ≤ Real.log 3 - 1 := by nlinarith only [hlog_pos, hu1]
      linarith only [this]
    have hexp_lb : (0.906 : ℝ) ≤ Real.exp (-((Real.log 3 - 1) * u)) :=
      exp_neg_log_three_sub_one_gt.le.trans (Real.exp_le_exp.mpr hrate_le)
    linarith only [hprob1, hexp_lb]
  · push Not at hu1
    set r : ℕ := Nat.floor u
    have hr_pos : 1 ≤ r := Nat.floor_pos.mpr hu1
    have hr_le_u : (r : ℝ) ≤ u := Nat.floor_le hu_nn
    have hu_lt_r1 : u < (r : ℝ) + 1 := Nat.lt_floor_add_one u
    have hx_ge : 5 * a * (d : ℝ) * (r : ℝ) ≤ x := by
      calc 5 * a * (d : ℝ) * (r : ℝ) ≤ 5 * a * (d : ℝ) * u :=
            mul_le_mul_of_nonneg_left hr_le_u h5ad_pos.le
        _ = x := by dsimp [u]; field_simp [h5ad_pos.ne']
    have hmono : (gwTreeMeasure μ).real {ω | x ≤ gwMartingale μ n ω} ≤
        (gwTreeMeasure μ).real {ω | 5 * a * (d : ℝ) * (r : ℝ) ≤ gwMartingale μ n ω} :=
      measureReal_mono (fun ω hω ↦ hx_ge.trans hω) (measure_ne_top _ _)
    have hgrid := gwTreeMeasure_real_martingale_ge_five_mul_le μ hμd hm hr_pos n
    have hnum := exp_log_three_sub_one_add_exp_two_thirds_le hr_pos
    have hexp_mono : Real.exp (-((Real.log 3 - 1) * ((r : ℝ) + 1))) ≤
        Real.exp (-((Real.log 3 - 1) * u)) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hlog_pos, hu_lt_r1]
    exact hmono.trans (hgrid.trans (hnum.trans (mul_le_mul_of_nonneg_left hexp_mono (by norm_num))))

/-- Remark 1.3 (`c₁ = 1` for large `x`) at finite generations `n : ℕ` on the canonical space,
for all `x ≥ 120 * d * m / (m - 1)`. -/
theorem gwTreeMeasure_real_martingale_ge_le_of_large (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {d : ℕ} (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ) (n : ℕ) {x : ℝ}
    (hx : 120 * (d : ℝ) * offspringMean μ / (offspringMean μ - 1) ≤ x) :
    (gwTreeMeasure μ).real {ω | x ≤ gwMartingale μ n ω} ≤
      Real.exp (-universalRightTailRate * ((offspringMean μ - 1) / offspringMean μ) *
        (x / (d : ℝ))) := by
  set P := gwTreeMeasure μ
  set m := offspringMean μ
  set a := 8 * m / (m - 1)
  have hd2 : 2 ≤ d := two_le_of_Ioi_eq_zero_of_one_lt_offspringMean μ hμd hm
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hm_pos : 0 < m := by linarith
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have h5ad_pos : 0 < 5 * a * (d : ℝ) := by positivity
  set u := x / (5 * a * (d : ℝ))
  have h120_eq : 3 * (5 * a * (d : ℝ)) = 120 * (d : ℝ) * m / (m - 1) := by
    dsimp [a]; ring
  have hu3 : 3 ≤ u := by
    rw [le_div_iff₀ h5ad_pos]
    linarith only [hx, h120_eq]
  have hu_nn : 0 ≤ u := by linarith only [hu3]
  set r : ℕ := Nat.floor u
  have hr3 : 3 ≤ r := Nat.le_floor hu3
  have hr1 : 1 ≤ r := by omega
  have hr_le_u : (r : ℝ) ≤ u := Nat.floor_le hu_nn
  have hu_lt_r1 : u < (r : ℝ) + 1 := Nat.lt_floor_add_one u
  have hx_ge : 5 * a * (d : ℝ) * (r : ℝ) ≤ x := by
    calc 5 * a * (d : ℝ) * (r : ℝ) ≤ 5 * a * (d : ℝ) * u :=
          mul_le_mul_of_nonneg_left hr_le_u h5ad_pos.le
      _ = x := by dsimp [u]; field_simp [h5ad_pos.ne']
  set A := {ω : List ℕ → ℕ | 5 * a * (d : ℝ) * (r : ℝ) ≤ gwMartingale μ n ω}
  set L := {ω : List ℕ → ℕ | (gwExploreDepth a d m r [] 0 ω).numInternal < r}
  set R := {ω : List ℕ → ℕ | r ≤ (gwExploreDepth a d m r [] 0 ω).numInternal}
  have hsub : {ω : List ℕ → ℕ | x ≤ gwMartingale μ n ω} ⊆ (A ∩ L) ∪ R := fun ω hω ↦ by
    have hωA : ω ∈ A := hx_ge.trans hω
    by_cases hlt : (gwExploreDepth a d m r [] 0 ω).numInternal < r
    · exact Or.inl ⟨hωA, hlt⟩
    · exact Or.inr (Nat.le_of_not_lt hlt)
  have hprob : P.real {ω | x ≤ gwMartingale μ n ω} ≤ P.real (A ∩ L) + P.real R :=
    (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le (A ∩ L) R)
  have hbern : P.real (A ∩ L) ≤ Real.exp (-(2 / 3 : ℝ) * (r : ℝ)) := by
    have h0 := gwTreeMeasure_real_martingale_ge_and_numInternal_lt_le μ hμd hm hr1 n
    have hL1 : P.real L ≤ 1 := measureReal_le_one
    have hmul : Real.exp (-(2 / 3 : ℝ) * (r : ℝ)) * P.real L ≤
        Real.exp (-(2 / 3 : ℝ) * (r : ℝ)) * 1 :=
      mul_le_mul_of_nonneg_left hL1 (Real.exp_pos _).le
    exact h0.trans (hmul.trans_eq (mul_one _))
  have hint_q : P.real R ≤ ((7 / 5 : ℝ) ^ r)⁻¹ := by
    have hexp_17_64 : Real.exp (17 / 64 : ℝ) ≤ 64 / 47 := by
      have hexp : (47 / 64 : ℝ) ≤ (Real.exp (17 / 64 : ℝ))⁻¹ := by
        rw [← Real.exp_neg]
        linarith [Real.add_one_le_exp (-(17 / 64 : ℝ))]
      calc Real.exp (17 / 64 : ℝ) = ((Real.exp (17 / 64 : ℝ))⁻¹)⁻¹ := (inv_inv _).symm
        _ ≤ (47 / 64 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp
        _ = 64 / 47 := by norm_num
    have hq2 : (7 / 5 : ℝ) * Real.exp (17 / 64 : ℝ) ≤ 2 := by
      calc (7 / 5 : ℝ) * Real.exp (17 / 64 : ℝ) ≤ (7 / 5 : ℝ) * (64 / 47) :=
            mul_le_mul_of_nonneg_left hexp_17_64 (by norm_num)
        _ ≤ 2 := by norm_num
    have hrate := gwTreeMeasure_real_exists_le_numInternal_le_of_rate μ hμd hm (qReal := 7 / 5)
      (by norm_num) hq2 hr1
    rw [internalNodeTailParam_def] at hrate
    have heq_R : R =
        {ω : List ℕ → ℕ | ∃ D : ℕ, r ≤ (gwExploreDepth a d m D [] 0 ω).numInternal} := by
      ext ω; exact exists_le_numInternal_iff a d m r ω
    rw [heq_R]
    exact hrate
  have hsum_le : P.real {ω | x ≤ gwMartingale μ n ω} ≤
      Real.exp (-((Real.log 3 - 1) * ((r : ℝ) + 1))) :=
    hprob.trans ((add_le_add hbern hint_q).trans
      (by linarith only [five_div_seven_pow_add_exp_neg_two_thirds_pow_le hr3]))
  have hlog_pos : 0 < Real.log 3 - 1 :=
    sub_pos.mpr ((Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three)
  have hexp_eq : -universalRightTailRate * ((m - 1) / m) * (x / (d : ℝ)) =
      -((Real.log 3 - 1) * u) := by
    rw [universalRightTailRate_def]
    dsimp [u, a]
    field_simp [hm_pos.ne', hm1_pos.ne', hd_pos.ne']
    ring
  rw [hexp_eq]
  refine hsum_le.trans (Real.exp_le_exp.mpr ?_)
  nlinarith only [hlog_pos, hu_lt_r1]

private lemma measureReal_limit_ge_le_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ℕ → Ω → ℝ) (W_inf : Ω → ℝ)
    (hW_meas : ∀ n : ℕ, Measurable (W n))
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n ↦ W n ω) atTop (𝓝 (W_inf ω)))
    (C : ℝ → ℝ) (hC_cont : Continuous C) {x₀ x : ℝ} (hx₀ : x₀ < x) (hx_pos : 0 < x)
    (hbd : ∀ y : ℝ, x₀ ≤ y → ∀ n : ℕ, P.real {ω | y ≤ W n ω} ≤ C y) :
    P.real {ω | x ≤ W_inf ω} ≤ C x := by
  let y : ℕ → ℝ := fun k ↦ x * (1 - 1 / ((k : ℝ) + 2))
  have hy_tendsto : Tendsto y atTop (𝓝 x) := by
    have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun k ↦ by dsimp; push_cast; rw [one_div, one_div]; ring_nf
    have h1 : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub h0
    simpa [y] using tendsto_const_nhds.mul h1
  have hy_lt : ∀ k : ℕ, y k < x := fun k ↦ by
    dsimp [y]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hfrac_pos : 0 < 1 / ((k : ℝ) + 2) := one_div_pos.mpr hk_pos
    nlinarith only [hx_pos, hfrac_pos]
  have hy_ev : ∀ᶠ k : ℕ in atTop, x₀ ≤ y k :=
    hy_tendsto.eventually (Ici_mem_nhds hx₀)
  have hP_le : ∀ᶠ k : ℕ in atTop, P.real {ω | x ≤ W_inf ω} ≤ C (y k) := by
    filter_upwards [hy_ev] with k hk
    let E_N : ℕ → Set Ω := fun N ↦ ⋂ n ≥ N, {ω | y k ≤ W n ω}
    have hE_N_mono : Monotone E_N := by
      intro N₁ N₂ hN ω hω
      simp only [E_N, Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
      exact fun n hn ↦ hω n (hN.trans hn)
    have hE_N_meas : ∀ N, MeasurableSet (E_N N) := fun N ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le measurable_const (hW_meas n)
    have hsub_ae : {ω | x ≤ W_inf ω} ⊆
        {ω | ¬ Tendsto (fun n ↦ W n ω) atTop (𝓝 (W_inf ω))} ∪ (⋃ N : ℕ, E_N N) := by
      intro ω hω
      by_cases hconv : Tendsto (fun n ↦ W n ω) atTop (𝓝 (W_inf ω))
      · refine Or.inr ?_
        have hlt : y k < W_inf ω := lt_of_lt_of_le (hy_lt k) hω
        rcases eventually_atTop.mp (hconv.eventually (Ioi_mem_nhds hlt)) with ⟨N, hN⟩
        exact Set.mem_iUnion.mpr ⟨N, Set.mem_iInter.mpr fun n ↦
          Set.mem_iInter.mpr fun hn ↦ (hN n hn).le⟩
      · exact Or.inl hconv
    have hnull : P {ω | ¬ Tendsto (fun n ↦ W n ω) atTop (𝓝 (W_inf ω))} = 0 := ae_iff.mp ht
    have hmeas_union : P {ω | x ≤ W_inf ω} ≤ P (⋃ N : ℕ, E_N N) := by
      calc P {ω | x ≤ W_inf ω}
          ≤ P ({ω | ¬ Tendsto (fun n ↦ W n ω) atTop (𝓝 (W_inf ω))} ∪ (⋃ N : ℕ, E_N N)) :=
            measure_mono hsub_ae
        _ ≤ P {ω | ¬ Tendsto (fun n ↦ W n ω) atTop (𝓝 (W_inf ω))} + P (⋃ N : ℕ, E_N N) :=
            measure_union_le _ _
        _ = P (⋃ N : ℕ, E_N N) := by rw [hnull, zero_add]
    have ht_E : Tendsto (fun N ↦ P.real (E_N N)) atTop (𝓝 (P.real (⋃ N : ℕ, E_N N))) :=
      (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
        (tendsto_measure_iUnion_atTop hE_N_mono)
    have hE_le : ∀ N : ℕ, P.real (E_N N) ≤ C (y k) := fun N ↦ by
      have hsubN : E_N N ⊆ {ω | y k ≤ W N ω} := fun ω hω ↦
        (Set.mem_iInter.mp ((Set.mem_iInter.mp hω) N)) le_rfl
      exact (measureReal_mono hsubN (measure_ne_top P _)).trans (hbd (y k) hk N)
    have hlim_le : P.real (⋃ N : ℕ, E_N N) ≤ C (y k) :=
      le_of_tendsto ht_E (Eventually.of_forall hE_le)
    have hmeas_real : P.real {ω | x ≤ W_inf ω} ≤ P.real (⋃ N : ℕ, E_N N) := by
      rw [Measure.real, Measure.real]
      exact ENNReal.toReal_mono (measure_ne_top P _) hmeas_union
    exact hmeas_real.trans hlim_le
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (hC_cont.continuousAt.tendsto.comp hy_tendsto)
    hP_le

/-- Universal right tail upper bound (`c₁ = 2`, `c₂ = (log 3 - 1) / 40`) on the canonical tree
space for all `n ∈ ℕ∞ = ℕ ∪ {+∞}` and `x ≥ 0`. -/
theorem gwTreeMeasure_real_martingaleExtended_ge_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {d : ℕ} (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ) (n : ℕ∞) {x : ℝ} (hx : 0 ≤ x) :
    (gwTreeMeasure μ).real {ω | x ≤ gwMartingaleExtended μ n ω} ≤
      2 * Real.exp (-universalRightTailRate * ((offspringMean μ - 1) / offspringMean μ) *
        (x / (d : ℝ))) := by
  cases n with
  | coe k =>
    simpa [gwMartingaleExtended_coe] using gwTreeMeasure_real_martingale_ge_le μ hμd hm k hx
  | top =>
    rcases hx.eq_or_lt with rfl | hx_pos
    · simp only [zero_div, mul_zero, Real.exp_zero, mul_one]
      exact measureReal_le_one.trans (by norm_num)
    · have hae := ae_tendsto_gwMartingaleLimit μ (integrable_sq_of_Ioi_eq_zero' hμd) hm
      have hcont : Continuous fun y : ℝ ↦
          2 * Real.exp (-universalRightTailRate * ((offspringMean μ - 1) / offspringMean μ) *
            (y / (d : ℝ))) := by fun_prop
      simpa [gwMartingaleExtended_top] using
        measureReal_limit_ge_le_of_ae_tendsto (gwTreeMeasure μ) (gwMartingale μ)
          (gwMartingaleLimit μ) (measurable_gwMartingale μ) hae _ hcont hx_pos hx_pos
          fun y hy k ↦ gwTreeMeasure_real_martingale_ge_le μ hμd hm k hy

/-- Remark 1.3 (`c₁ = 1`, `c₂ = (log 3 - 1) / 40`) for `n ∈ ℕ∞` on the canonical tree space
whenever `120 * d * m / (m - 1) < x`. -/
theorem gwTreeMeasure_real_martingaleExtended_ge_le_of_large (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {d : ℕ} (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ)
    (n : ℕ∞) {x : ℝ}
    (hx : 120 * (d : ℝ) * offspringMean μ / (offspringMean μ - 1) < x) :
    (gwTreeMeasure μ).real {ω | x ≤ gwMartingaleExtended μ n ω} ≤
      Real.exp (-universalRightTailRate * ((offspringMean μ - 1) / offspringMean μ) *
        (x / (d : ℝ))) := by
  cases n with
  | coe k =>
    simpa [gwMartingaleExtended_coe] using
      gwTreeMeasure_real_martingale_ge_le_of_large μ hμd hm k hx.le
  | top =>
    have hd2 : 2 ≤ d := two_le_of_Ioi_eq_zero_of_one_lt_offspringMean μ hμd hm
    have hx₀_nn : 0 ≤ 120 * (d : ℝ) * offspringMean μ / (offspringMean μ - 1) := by
      have : 0 < offspringMean μ - 1 := sub_pos.mpr hm
      positivity
    have hx_pos : 0 < x := lt_of_le_of_lt hx₀_nn hx
    have hae := ae_tendsto_gwMartingaleLimit μ (integrable_sq_of_Ioi_eq_zero' hμd) hm
    have hcont : Continuous fun y : ℝ ↦
        Real.exp (-universalRightTailRate * ((offspringMean μ - 1) / offspringMean μ) *
          (y / (d : ℝ))) := by fun_prop
    simpa [gwMartingaleExtended_top] using
      measureReal_limit_ge_le_of_ae_tendsto (gwTreeMeasure μ) (gwMartingale μ)
        (gwMartingaleLimit μ) (measurable_gwMartingale μ) hae _ hcont hx hx_pos
        fun y hy k ↦ gwTreeMeasure_real_martingale_ge_le_of_large μ hμd hm k hy

/-- Closed-threshold Remark 1.3 (`c₁ = 1`, `c₂ = (log 3 - 1) / 40`) for all `n ∈ ℕ∞` on the
canonical tree space whenever `160 * d * m / (m - 1) ≤ x`. -/
theorem gwTreeMeasure_real_martingaleExtended_ge_le_of_ge_160 (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {d : ℕ} (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ)
    (n : ℕ∞) {x : ℝ}
    (hx : 160 * (d : ℝ) * offspringMean μ / (offspringMean μ - 1) ≤ x) :
    (gwTreeMeasure μ).real {ω | x ≤ gwMartingaleExtended μ n ω} ≤
      Real.exp (-universalRightTailRate * ((offspringMean μ - 1) / offspringMean μ) *
        (x / (d : ℝ))) := by
  have hd2 : 2 ≤ d := two_le_of_Ioi_eq_zero_of_one_lt_offspringMean μ hμd hm
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hm_pos : 0 < offspringMean μ := by linarith
  have hm1_pos : 0 < offspringMean μ - 1 := sub_pos.mpr hm
  have hlt : 120 * (d : ℝ) * offspringMean μ / (offspringMean μ - 1) <
      160 * (d : ℝ) * offspringMean μ / (offspringMean μ - 1) := by
    have hpos : 0 < (d : ℝ) * offspringMean μ / (offspringMean μ - 1) := by positivity
    have h1 : 120 * ((d : ℝ) * offspringMean μ / (offspringMean μ - 1)) <
        160 * ((d : ℝ) * offspringMean μ / (offspringMean μ - 1)) := by linarith only [hpos]
    simpa [mul_div_assoc, mul_assoc] using h1
  exact gwTreeMeasure_real_martingaleExtended_ge_le_of_large μ hμd hm n (hlt.trans_le hx)

/-- Theorem 1.1 (equation (2)) on the canonical
Ulam–Harris Galton–Watson product space. -/
theorem tail_GWBall_canonical :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ {μ : Measure ℕ} [IsProbabilityMeasure μ] {d : ℕ},
        μ (Ioi d) = 0 → 1 < offspringMean μ →
        ∀ (n : ℕ∞) {x : ℝ}, 0 ≤ x →
          (gwTreeMeasure μ).real {ω | x ≤ gwMartingaleExtended μ n ω} ≤
            c₁ * Real.exp (-c₂ * ((offspringMean μ - 1) / offspringMean μ) * (x / (d : ℝ))) :=
  ⟨2, by norm_num, universalRightTailRate, universalRightTailRate_pos,
    fun hμd hm n _ hx ↦ gwTreeMeasure_real_martingaleExtended_ge_le _ hμd hm n hx⟩

end CanonicalSpaceBounds

/-! ### 2. Arbitrary-probability-space transfers and Theorem 1.1 -/

section ArbitraryProbabilitySpaceTransfers

private noncomputable def gwRecFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ξ : ℕ → ℕ → Ω → ℕ) (hξ_meas : ∀ n i, Measurable (ξ n i)) : Filtration ℕ mΩ where
  seq n := TauCeti.Probability.blockSigma (fun p : ℕ × ℕ ↦ ξ p.1 p.2) {p : ℕ × ℕ | p.1 < n}
  mono' _ _ hmn := TauCeti.Probability.blockSigma_mono fun _ hp ↦ lt_of_lt_of_le hp hmn
  le' _ := TauCeti.Probability.blockSigma_le _ fun p _ ↦ hξ_meas p.1 p.2

private lemma measurable_gwRecFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ξ : ℕ → ℕ → Ω → ℕ} (hξ_meas : ∀ n i, Measurable (ξ n i))
    {Z : ℕ → Ω → ℕ} (hZ0 : Z 0 = fun _ ↦ 1)
    (hZ_succ : ∀ n ω, Z (n + 1) ω = ∑ i ∈ Finset.range (Z n ω), ξ n i ω) :
    ∀ n : ℕ, Measurable[gwRecFiltration ξ hξ_meas n] (Z n) := by
  intro n
  induction n with
  | zero =>
    rw [hZ0]
    exact measurable_const
  | succ n ih =>
    let sumFn : ℕ × (ℕ → ℕ) → ℕ := fun z ↦ ∑ i ∈ Finset.range z.1, z.2 i
    have hsum : Measurable sumFn :=
      measurable_from_prod_countable_right fun k ↦
        Finset.measurable_sum (Finset.range k) fun i _ ↦ measurable_pi_apply i
    let pairFn : Ω → ℕ × (ℕ → ℕ) := fun ω ↦ (Z n ω, fun i ↦ ξ n i ω)
    have hZ_n1 : Measurable[gwRecFiltration ξ hξ_meas (n + 1)] (Z n) :=
      ih.mono ((gwRecFiltration ξ hξ_meas).mono n.le_succ) le_rfl
    have hξ_n1 : Measurable[gwRecFiltration ξ hξ_meas (n + 1)] (fun ω i ↦ ξ n i ω) :=
      @Measurable.of_eval _ _ _ (gwRecFiltration ξ hξ_meas (n + 1)) _ _ fun i ↦ by
        change @Measurable Ω ℕ
          (TauCeti.Probability.blockSigma (fun p : ℕ × ℕ ↦ ξ p.1 p.2) {p : ℕ × ℕ | p.1 < n + 1})
          inferInstance (fun ω ↦ ξ n i ω)
        simpa using TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := fun p : ℕ × ℕ ↦ ξ p.1 p.2) (S := {p : ℕ × ℕ | p.1 < n + 1})
          (show ((n, i) : ℕ × ℕ) ∈ {p : ℕ × ℕ | p.1 < n + 1} from Nat.lt_succ_self n)
    have hpair : @Measurable Ω (ℕ × (ℕ → ℕ)) (gwRecFiltration ξ hξ_meas (n + 1))
        inferInstance pairFn := by
      refine Measurable.of_le_map (sup_le ?_ ?_)
      · rw [MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.map_comp]; exact hZ_n1
      · rw [MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.map_comp]; exact hξ_n1
    have hcomp : Z (n + 1) = sumFn ∘ pairFn := funext fun ω ↦ hZ_succ n ω
    rw [hcomp]
    exact hsum.comp hpair

/-- Distributional invariance of the Galton–Watson population size recursion on any probability
space: if `(ξ_{n,i})` is an i.i.d. array with offspring law `μ`, `Z_0 = 1`, and
`Z_{n+1} = ∑_{i < Z_n} ξ_{n,i}`, then `Z_n` has law `gwDescendantMeasure μ n`. -/
theorem hasLaw_gwDescendantMeasure_of_rec {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {μ : Measure ℕ}
    {ξ : ℕ → ℕ → Ω → ℕ} (hξ_meas : ∀ n i, Measurable (ξ n i))
    (hξ_ind : iIndepFun (fun p : ℕ × ℕ ↦ ξ p.1 p.2) P)
    (hξ_law : ∀ n i, HasLaw (ξ n i) μ P)
    {Z : ℕ → Ω → ℕ} (hZ0 : Z 0 = fun _ ↦ 1)
    (hZ_succ : ∀ n ω, Z (n + 1) ω = ∑ i ∈ Finset.range (Z n ω), ξ n i ω) (n : ℕ) :
    HasLaw (Z n) (gwDescendantMeasure μ n) P := by
  induction n with
  | zero =>
    rw [hZ0, gwDescendantMeasure_zero]
    exact hasLaw_dirac_of_ae_eq (Eventually.of_forall fun _ ↦ rfl)
  | succ n ih =>
    have hZ_meas : Measurable[gwRecFiltration ξ hξ_meas n] (Z n) :=
      measurable_gwRecFiltration hξ_meas hZ0 hZ_succ n
    let S_row : Set (ℕ × ℕ) := {p | p.1 = n}
    have hdisj : Disjoint {p : ℕ × ℕ | p.1 < n} S_row := Set.disjoint_left.mpr fun p hp1 hp2 ↦ by
      change p.1 < n at hp1
      change p.1 = n at hp2
      omega
    have hind_blocks := TauCeti.Probability.indep_blockSigma_of_disjoint hξ_ind
      (fun p ↦ hξ_meas p.1 p.2) hdisj
    have hrow_meas : Measurable[TauCeti.Probability.blockSigma
        (fun p : ℕ × ℕ ↦ ξ p.1 p.2) S_row] (fun ω i ↦ ξ n i ω) :=
      @Measurable.of_eval _ _ _
        (TauCeti.Probability.blockSigma (fun p : ℕ × ℕ ↦ ξ p.1 p.2) S_row) _ _ fun i ↦ by
        simpa using TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := fun p : ℕ × ℕ ↦ ξ p.1 p.2) (S := S_row) (show ((n, i) : ℕ × ℕ) ∈ S_row from rfl)
    have hInd_Z_row : IndepFun (Z n) (fun ω i ↦ ξ n i ω) P :=
      indep_of_indep_of_le hind_blocks hZ_meas.comap_le hrow_meas.comap_le
    have hrow_ind : iIndepFun (fun i ↦ ξ n i) P :=
      hξ_ind.precomp (g := fun i : ℕ ↦ (n, i)) fun _ _ h ↦ (Prod.mk.inj h).2
    have hlaw_succ := hrow_ind.hasLaw_sum_range_bind (hξ_law n) ih hInd_Z_row
    have hfun_eq : (fun ω ↦ ∑ i ∈ Finset.range (Z n ω), ξ n i ω) = Z (n + 1) :=
      funext fun ω ↦ (hZ_succ n ω).symm
    rw [hfun_eq, ← compoundRandomSumMeasure_def, gwDescendantMeasure_def,
      ← gwTransitionMeasure_succ] at hlaw_succ
    exact hlaw_succ

/-- Law equivalence between `(Z_n / m^n)` on an arbitrary probability space and
`gwMartingale μ n` under `gwTreeMeasure μ`. -/
theorem hasLaw_gwMartingale_of_gwProcess_rec {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {ξ : ℕ → ℕ → Ω → ℕ} (hξ_meas : ∀ n i, Measurable (ξ n i))
    (hξ_ind : iIndepFun (fun p : ℕ × ℕ ↦ ξ p.1 p.2) P)
    (hξ_law : ∀ n i, HasLaw (ξ n i) μ P)
    {Z : ℕ → Ω → ℕ} (hZ0 : Z 0 = fun _ ↦ 1)
    (hZ_succ : ∀ n ω, Z (n + 1) ω = ∑ i ∈ Finset.range (Z n ω), ξ n i ω) (n : ℕ) :
    HasLaw (fun ω ↦ (Z n ω : ℝ) / (offspringMean μ) ^ n)
      ((gwTreeMeasure μ).map (gwMartingale μ n)) P := by
  have hZ_law := hasLaw_gwDescendantMeasure_of_rec P hξ_meas hξ_ind hξ_law hZ0 hZ_succ n
  have hφ : Measurable (fun z : ℕ ↦ (z : ℝ) / (offspringMean μ) ^ n) :=
    (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).div_const _
  have hmap : (gwDescendantMeasure μ n).map (fun z : ℕ ↦ (z : ℝ) / (offspringMean μ) ^ n) =
      (gwTreeMeasure μ).map (gwMartingale μ n) := by
    rw [← gwTreeMeasure_map_ulamHarrisGenSize μ n,
      Measure.map_map hφ (measurable_ulamHarrisGenSize n)]
    rfl
  rw [← hmap]
  exact (hasLaw_map hφ.aemeasurable).comp hZ_law

/-- Almost-sure convergence of the normalized Galton–Watson process `W_n = Z_n / m^n` on any
probability space `(Ω, P)` with bounded supercritical i.i.d. offspring `(ξ_{n,i})`. -/
theorem ae_tendsto_of_gwProcess_rec {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {μ : Measure ℕ} [IsProbabilityMeasure μ] {d : ℕ}
    (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ)
    {ξ : ℕ → ℕ → Ω → ℕ} (hξ_meas : ∀ n i, Measurable (ξ n i))
    (hξ_ind : iIndepFun (fun p : ℕ × ℕ ↦ ξ p.1 p.2) P)
    (hξ_law : ∀ n i, HasLaw (ξ n i) μ P)
    {Z : ℕ → Ω → ℕ} (hZ0 : Z 0 = fun _ ↦ 1)
    (hZ_succ : ∀ n ω, Z (n + 1) ω = ∑ i ∈ Finset.range (Z n ω), ξ n i ω) :
    ∃ W_inf : Ω → ℝ, Measurable W_inf ∧ (∀ᵐ ω ∂P, 0 ≤ W_inf ω) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ (Z n ω : ℝ) / (offspringMean μ) ^ n) atTop (𝓝 (W_inf ω))) := by
  let ℱ := gwRecFiltration ξ hξ_meas
  let m := offspringMean μ
  let W : ℕ → Ω → ℝ := fun n ω ↦ (Z n ω : ℝ) / m ^ n
  have hm_pos : 0 < m := by linarith
  have hfin : HasFiniteOffspringMean μ := ⟨inferInstance, by
    have hae : ∀ᵐ k : ℕ ∂μ, k ≤ d := by
      rw [ae_iff]; rwa [show {k : ℕ | ¬ k ≤ d} = Ioi d from by ext k; simp [mem_Ioi]]
    refine Integrable.of_bound (by fun_prop) (d : ℝ) ?_
    filter_upwards [hae] with k hk
    rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]
    exact Nat.cast_le.mpr hk⟩
  have hZ_law : ∀ n, HasLaw (Z n) (gwDescendantMeasure μ n) P :=
    hasLaw_gwDescendantMeasure_of_rec P hξ_meas hξ_ind hξ_law hZ0 hZ_succ
  have hZ_ae_le : ∀ n, ∀ᵐ ω ∂P, Z n ω ≤ d ^ n := fun n ↦ by
    have hmeas_le : P {ω | ¬ Z n ω ≤ d ^ n} = 0 := by
      rw [show {ω | ¬ Z n ω ≤ d ^ n} = Z n ⁻¹' Ioi (d ^ n) from by ext ω; simp [mem_Ioi],
        ← Measure.map_apply
          ((measurable_gwRecFiltration hξ_meas hZ0 hZ_succ n).mono (ℱ.le n) le_rfl)
          measurableSet_Ioi,
        (hZ_law n).map_eq, gwDescendantMeasure_Ioi_pow_eq_zero μ hμd n]
    exact ae_iff.mpr hmeas_le
  have hW_adapt : StronglyAdapted ℱ W := fun n ↦
    ((measurable_from_top.comp (measurable_gwRecFiltration hξ_meas hZ0 hZ_succ n)).div_const
      _).stronglyMeasurable
  have hW_int : ∀ n, Integrable (W n) P := fun n ↦ by
    have hmeas : Measurable (W n) := (hW_adapt n).measurable.mono (ℱ.le n) le_rfl
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((d : ℝ) ^ n / m ^ n) ?_
    filter_upwards [hZ_ae_le n] with ω hω
    rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hm_pos.le n))]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hω) (pow_nonneg hm_pos.le n)
  have hξ_int : ∀ n i, Integrable (fun ω ↦ (ξ n i ω : ℝ)) P := fun n i ↦ by
    refine Integrable.of_bound (measurable_from_top.comp (hξ_meas n i)).aestronglyMeasurable
      (d : ℝ) ?_
    have hmeas_le : P {ω | ¬ ξ n i ω ≤ d} = 0 := by
      rw [show {ω | ¬ ξ n i ω ≤ d} = (ξ n i) ⁻¹' Ioi d from by ext ω; simp [mem_Ioi],
        ← Measure.map_apply (hξ_meas n i) measurableSet_Ioi, (hξ_law n i).map_eq, hμd]
    filter_upwards [ae_iff.mpr hmeas_le] with ω hω
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr hω
  have hξ_exp : ∀ n i, ∫ ω, (ξ n i ω : ℝ) ∂P = m := fun n i ↦ by
    rw [← integral_map (hξ_meas n i).aemeasurable
        (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).aestronglyMeasurable,
      (hξ_law n i).map_eq, ← offspringMean_def]
  have hW_mart : Martingale W ℱ P := by
    refine martingale_nat hW_adapt hW_int fun n ↦ ?_
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le n) (hW_int (n + 1))
      (fun A _ _ ↦ (hW_int n).integrableOn) (fun A hA _ ↦ ?_) (hW_adapt n).aestronglyMeasurable
    have hmA : MeasurableSet A := ℱ.le n A hA
    let f_term : ℕ → Ω → ℝ := fun i ω ↦
      (A ∩ {ω' | i < Z n ω'}).indicator (fun ω' ↦ (ξ n i ω' : ℝ) / m ^ (n + 1)) ω
    have hZ_meas_n : Measurable[ℱ n] (Z n) :=
      measurable_gwRecFiltration hξ_meas hZ0 hZ_succ n
    have hB_meas_F : ∀ i : ℕ, MeasurableSet[ℱ n] (A ∩ {ω' | i < Z n ω'}) := fun i ↦
      hA.inter (hZ_meas_n (measurableSet_Ioi (a := i)))
    have hB_meas : ∀ i : ℕ, MeasurableSet (A ∩ {ω' | i < Z n ω'}) :=
      fun i ↦ ℱ.le n _ (hB_meas_F i)
    have hf_ae : A.indicator (W (n + 1)) =ᵐ[P] fun ω ↦ ∑ i ∈ Finset.range (d ^ n), f_term i ω := by
      filter_upwards [hZ_ae_le n] with ω hω
      by_cases hωA : ω ∈ A
      · rw [Set.indicator_of_mem hωA]
        dsimp [W]
        rw [hZ_succ n ω, Nat.cast_sum, Finset.sum_div]
        have hsub : Finset.range (Z n ω) ⊆ Finset.range (d ^ n) := Finset.range_mono hω
        rw [← Finset.sum_sdiff hsub]
        have hzero : ∑ i ∈ Finset.range (d ^ n) \ Finset.range (Z n ω), f_term i ω = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hnot : ¬ i < Z n ω := by
            rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
            exact hi.2
          dsimp only [f_term]
          exact Set.indicator_of_notMem (fun (hmem : ω ∈ A ∩ {ω' | i < Z n ω'}) ↦ hnot hmem.2) _
        have hmem_sum : ∑ i ∈ Finset.range (Z n ω), f_term i ω =
            ∑ i ∈ Finset.range (Z n ω), (ξ n i ω : ℝ) / m ^ (n + 1) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          dsimp only [f_term]
          exact Set.indicator_of_mem
            (show ω ∈ A ∩ {ω' | i < Z n ω'} from ⟨hωA, Finset.mem_range.mp hi⟩) _
        rw [hzero, zero_add, hmem_sum]
      · rw [Set.indicator_of_notMem hωA]
        symm
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        dsimp only [f_term]
        exact Set.indicator_of_notMem (fun (hmem : ω ∈ A ∩ {ω' | i < Z n ω'}) ↦ hωA hmem.1) _
    have hf_int : ∀ i ∈ Finset.range (d ^ n), Integrable (f_term i) P := fun i _ ↦
      ((hξ_int n i).div_const _).indicator (hB_meas i)
    have hf_term_int : ∀ i : ℕ,
        ∫ ω, f_term i ω ∂P = (1 / m ^ n) * P.real (A ∩ {ω' | i < Z n ω'}) := fun i ↦ by
      have hdisj : Disjoint {p : ℕ × ℕ | p.1 < n} {(n, i)} :=
        Set.disjoint_singleton_right.mpr (by simp)
      have hind_σ := TauCeti.Probability.indep_blockSigma_of_disjoint hξ_ind
        (fun p ↦ hξ_meas p.1 p.2) hdisj
      have hle_i : MeasurableSpace.comap (ξ n i) inferInstance ≤
          TauCeti.Probability.blockSigma (fun p : ℕ × ℕ ↦ ξ p.1 p.2) {(n, i)} :=
        (TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := fun p : ℕ × ℕ ↦ ξ p.1 p.2) (S := {(n, i)}) rfl).comap_le
      have hind_ind : Indep (ℱ n) (MeasurableSpace.comap (ξ n i) inferInstance) P :=
        indep_of_indep_of_le hind_σ le_rfl hle_i
      have hind_fun : IndepFun ((A ∩ {ω' | i < Z n ω'}).indicator (fun _ ↦ (1 : ℝ)))
          (fun ω' ↦ (ξ n i ω' : ℝ) / m ^ (n + 1)) P :=
        (Indep.indicator_indepFun (1 : ℝ) (hB_meas_F i) hind_ind).comp
          measurable_id (measurable_from_top.div_const _)
      have hprod_eq : f_term i =
          ((A ∩ {ω' | i < Z n ω'}).indicator (fun _ ↦ (1 : ℝ))) *
            (fun ω' ↦ (ξ n i ω' : ℝ) / m ^ (n + 1)) := by
        ext ω
        by_cases hω : ω ∈ A ∩ {ω' | i < Z n ω'} <;> simp [f_term, hω]
      have h1_int : Integrable ((A ∩ {ω' | i < Z n ω'}).indicator (fun _ ↦ (1 : ℝ))) P :=
        (integrable_const 1).indicator (hB_meas i)
      have h2_int : Integrable (fun ω' ↦ (ξ n i ω' : ℝ) / m ^ (n + 1)) P :=
        (hξ_int n i).div_const _
      rw [hprod_eq, IndepFun.integral_mul_eq_mul_integral hind_fun h1_int.aestronglyMeasurable
        h2_int.aestronglyMeasurable, integral_indicator_const (1 : ℝ) (hB_meas i), smul_eq_mul,
        mul_one, integral_div, hξ_exp n i, pow_succ]
      field_simp [hm_pos.ne']
    have hrhs_ae : A.indicator (W n) =ᵐ[P] fun ω ↦
        ∑ i ∈ Finset.range (d ^ n),
          (A ∩ {ω' | i < Z n ω'}).indicator (fun _ ↦ (1 / m ^ n : ℝ)) ω := by
      filter_upwards [hZ_ae_le n] with ω hω
      by_cases hωA : ω ∈ A
      · rw [Set.indicator_of_mem hωA]
        dsimp [W]
        have hsub : Finset.range (Z n ω) ⊆ Finset.range (d ^ n) := Finset.range_mono hω
        rw [← Finset.sum_sdiff hsub]
        have hzero : ∑ i ∈ Finset.range (d ^ n) \ Finset.range (Z n ω),
            (A ∩ {ω' | i < Z n ω'}).indicator (fun _ ↦ (1 / m ^ n : ℝ)) ω = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hnot : ¬ i < Z n ω := by
            rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
            exact hi.2
          exact Set.indicator_of_notMem (fun (hmem : ω ∈ A ∩ {ω' | i < Z n ω'}) ↦ hnot hmem.2) _
        have hmem_sum : ∑ i ∈ Finset.range (Z n ω),
            (A ∩ {ω' | i < Z n ω'}).indicator (fun _ ↦ (1 / m ^ n : ℝ)) ω =
            (Z n ω : ℝ) / m ^ n := by
          have hcongr : ∑ i ∈ Finset.range (Z n ω),
              (A ∩ {ω' | i < Z n ω'}).indicator (fun _ ↦ (1 / m ^ n : ℝ)) ω =
              ∑ _ ∈ Finset.range (Z n ω), (1 / m ^ n : ℝ) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            exact Set.indicator_of_mem
              (show ω ∈ A ∩ {ω' | i < Z n ω'} from ⟨hωA, Finset.mem_range.mp hi⟩) _
          rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
        rw [hzero, zero_add, hmem_sum]
      · rw [Set.indicator_of_notMem hωA]
        symm
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        exact Set.indicator_of_notMem (fun (hmem : ω ∈ A ∩ {ω' | i < Z n ω'}) ↦ hωA hmem.1) _
    rw [← integral_indicator hmA, ← integral_indicator hmA, integral_congr_ae hf_ae,
      integral_finsetSum _ hf_int, integral_congr_ae hrhs_ae, integral_finsetSum _ fun i _ ↦
        (integrable_const _).indicator (hB_meas i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hf_term_int i, integral_indicator_const (1 / m ^ n : ℝ) (hB_meas i), smul_eq_mul, mul_comm]
  have heLp_bdd : ∀ n : ℕ, eLpNorm (W n) 1 P ≤ (1 : ℝ≥0) := fun n ↦ by
    have hnn : ∀ ω, 0 ≤ W n ω := fun ω ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg hm_pos.le n)
    have h_eq : eLpNorm (W n) 1 P = ENNReal.ofReal (∫ ω, W n ω ∂P) := by
      rw [eLpNorm_one_eq_lintegral_eNorm ((hW_adapt n).aestronglyMeasurable.mono (ℱ.le n))]
      have hcongr : (fun ω ↦ ‖W n ω‖ₑ) = fun ω ↦ ENNReal.ofReal (W n ω) := funext fun ω ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (hnn ω)]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hW_int n) (ae_of_all _ hnn)]
    have hint_eq : ∫ ω, W n ω ∂P = 1 := by
      have hlawW := hasLaw_gwMartingale_of_gwProcess_rec P hξ_meas hξ_ind hξ_law hZ0 hZ_succ n
      change ∫ ω, id ((Z n ω : ℝ) / (offspringMean μ) ^ n) ∂P = 1
      rw [← integral_map hlawW.aemeasurable aestronglyMeasurable_id, hlawW.map_eq,
        integral_map (measurable_gwMartingale μ n).aemeasurable aestronglyMeasurable_id]
      exact integral_gwMartingale μ hm_pos n
    rw [h_eq, hint_eq, ENNReal.ofReal_one, ENNReal.coe_one]
  have heLp_sup : ⨆ n, eLpNorm (W n) 1 P < ∞ :=
    (iSup_le heLp_bdd).trans_lt ENNReal.coe_lt_top
  refine ⟨ℱ.limitProcess W P, ?_, ?_, ?_⟩
  · exact (ℱ.stronglyMeasurable_limit_process' (X := W) (P := P)).measurable
  · filter_upwards [hW_mart.submartingale.ae_tendsto_limitProcess heLp_sup] with ω hω
    exact ge_of_tendsto hω (Eventually.of_forall fun n ↦
      div_nonneg (Nat.cast_nonneg _) (pow_nonneg hm_pos.le n))
  · exact hW_mart.submartingale.ae_tendsto_limitProcess heLp_sup

/-- Universal right tail upper bound (`c₁ = 2`, `c₂ = (log 3 - 1) / 40`) for finite generations
`n : ℕ` on an arbitrary probability space carrying an i.i.d. offspring array `(ξ_{n,i})`. -/
theorem measureReal_div_pow_ge_le_of_gwProcess_rec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {μ : Measure ℕ} [IsProbabilityMeasure μ] {d : ℕ}
    (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ)
    {ξ : ℕ → ℕ → Ω → ℕ} (hξ_meas : ∀ n i, Measurable (ξ n i))
    (hξ_ind : iIndepFun (fun p : ℕ × ℕ ↦ ξ p.1 p.2) P)
    (hξ_law : ∀ n i, HasLaw (ξ n i) μ P)
    {Z : ℕ → Ω → ℕ} (hZ0 : Z 0 = fun _ ↦ 1)
    (hZ_succ : ∀ n ω, Z (n + 1) ω = ∑ i ∈ Finset.range (Z n ω), ξ n i ω)
    (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | x ≤ (Z n ω : ℝ) / (offspringMean μ) ^ n} ≤
      2 * Real.exp (-universalRightTailRate * ((offspringMean μ - 1) / offspringMean μ) *
        (x / (d : ℝ))) := by
  have hlaw := hasLaw_gwMartingale_of_gwProcess_rec P hξ_meas hξ_ind hξ_law hZ0 hZ_succ n
  have hmeas_W : Measurable (fun ω ↦ (Z n ω : ℝ) / (offspringMean μ) ^ n) :=
    (measurable_from_top.comp ((measurable_gwRecFiltration hξ_meas hZ0 hZ_succ n).mono
      ((gwRecFiltration ξ hξ_meas).le n) le_rfl)).div_const _
  have hmap_eq : P.real {ω | x ≤ (Z n ω : ℝ) / (offspringMean μ) ^ n} =
      (gwTreeMeasure μ).real {ω | x ≤ gwMartingale μ n ω} := by
    rw [Measure.real, Measure.real]
    congr 1
    change P ((fun ω ↦ (Z n ω : ℝ) / (offspringMean μ) ^ n) ⁻¹' Ici x) =
      (gwTreeMeasure μ) ((gwMartingale μ n) ⁻¹' Ici x)
    rw [← Measure.map_apply hmeas_W measurableSet_Ici,
      ← Measure.map_apply (measurable_gwMartingale μ n) measurableSet_Ici, hlaw.map_eq]
  rw [hmap_eq]
  exact gwTreeMeasure_real_martingale_ge_le μ hμd hm n hx

/-- Universal right tail upper bound (`c₁ = 2`, `c₂ = (log 3 - 1) / 40`) for the almost-sure
limit `W_inf` of a Galton–Watson process on an arbitrary probability space. -/
theorem measureReal_limit_ge_le_of_tendsto_gwProcess_rec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {μ : Measure ℕ} [IsProbabilityMeasure μ] {d : ℕ}
    (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ)
    {ξ : ℕ → ℕ → Ω → ℕ} (hξ_meas : ∀ n i, Measurable (ξ n i))
    (hξ_ind : iIndepFun (fun p : ℕ × ℕ ↦ ξ p.1 p.2) P)
    (hξ_law : ∀ n i, HasLaw (ξ n i) μ P)
    {Z : ℕ → Ω → ℕ} (hZ0 : Z 0 = fun _ ↦ 1)
    (hZ_succ : ∀ n ω, Z (n + 1) ω = ∑ i ∈ Finset.range (Z n ω), ξ n i ω)
    {W_inf : Ω → ℝ}
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (Z n ω : ℝ) / (offspringMean μ) ^ n) atTop (𝓝 (W_inf ω)))
    {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | x ≤ W_inf ω} ≤
      2 * Real.exp (-universalRightTailRate * ((offspringMean μ - 1) / offspringMean μ) *
        (x / (d : ℝ))) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [zero_div, mul_zero, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (by norm_num)
  · have hmeas : ∀ n : ℕ, Measurable (fun ω ↦ (Z n ω : ℝ) / (offspringMean μ) ^ n) := fun n ↦
      (measurable_from_top.comp ((measurable_gwRecFiltration hξ_meas hZ0 hZ_succ n).mono
        ((gwRecFiltration ξ hξ_meas).le n) le_rfl)).div_const _
    have hcont : Continuous fun y : ℝ ↦
        2 * Real.exp (-universalRightTailRate * ((offspringMean μ - 1) / offspringMean μ) *
          (y / (d : ℝ))) := by fun_prop
    exact measureReal_limit_ge_le_of_ae_tendsto P _ W_inf hmeas ht _ hcont hx_pos hx_pos
      fun y hy n ↦ measureReal_div_pow_ge_le_of_gwProcess_rec P hμd hm hξ_meas hξ_ind hξ_law hZ0
        hZ_succ n hy

/-- Remark 1.3 (`c₁ = 1`, `c₂ = (log 3 - 1) / 40`) for finite generations `n : ℕ` on an
arbitrary probability space when `120 * d * m / (m - 1) ≤ x`. -/
theorem measureReal_div_pow_ge_le_of_gwProcess_rec_of_large {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {μ : Measure ℕ} [IsProbabilityMeasure μ] {d : ℕ}
    (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ)
    {ξ : ℕ → ℕ → Ω → ℕ} (hξ_meas : ∀ n i, Measurable (ξ n i))
    (hξ_ind : iIndepFun (fun p : ℕ × ℕ ↦ ξ p.1 p.2) P)
    (hξ_law : ∀ n i, HasLaw (ξ n i) μ P)
    {Z : ℕ → Ω → ℕ} (hZ0 : Z 0 = fun _ ↦ 1)
    (hZ_succ : ∀ n ω, Z (n + 1) ω = ∑ i ∈ Finset.range (Z n ω), ξ n i ω)
    (n : ℕ) {x : ℝ}
    (hx : 120 * (d : ℝ) * offspringMean μ / (offspringMean μ - 1) ≤ x) :
    P.real {ω | x ≤ (Z n ω : ℝ) / (offspringMean μ) ^ n} ≤
      Real.exp (-universalRightTailRate * ((offspringMean μ - 1) / offspringMean μ) *
        (x / (d : ℝ))) := by
  have hlaw := hasLaw_gwMartingale_of_gwProcess_rec P hξ_meas hξ_ind hξ_law hZ0 hZ_succ n
  have hmeas_W : Measurable (fun ω ↦ (Z n ω : ℝ) / (offspringMean μ) ^ n) :=
    (measurable_from_top.comp ((measurable_gwRecFiltration hξ_meas hZ0 hZ_succ n).mono
      ((gwRecFiltration ξ hξ_meas).le n) le_rfl)).div_const _
  have hmap_eq : P.real {ω | x ≤ (Z n ω : ℝ) / (offspringMean μ) ^ n} =
      (gwTreeMeasure μ).real {ω | x ≤ gwMartingale μ n ω} := by
    rw [Measure.real, Measure.real]
    congr 1
    change P ((fun ω ↦ (Z n ω : ℝ) / (offspringMean μ) ^ n) ⁻¹' Ici x) =
      (gwTreeMeasure μ) ((gwMartingale μ n) ⁻¹' Ici x)
    rw [← Measure.map_apply hmeas_W measurableSet_Ici,
      ← Measure.map_apply (measurable_gwMartingale μ n) measurableSet_Ici, hlaw.map_eq]
  rw [hmap_eq]
  exact gwTreeMeasure_real_martingale_ge_le_of_large μ hμd hm n hx

/-- Remark 1.3 (`c₁ = 1`, `c₂ = (log 3 - 1) / 40`) for the almost-sure limit `W_inf` on an
arbitrary probability space when `120 * d * m / (m - 1) < x`. -/
theorem measureReal_limit_ge_le_of_tendsto_gwProcess_rec_of_large {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P] {μ : Measure ℕ}
    [IsProbabilityMeasure μ] {d : ℕ} (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ)
    {ξ : ℕ → ℕ → Ω → ℕ} (hξ_meas : ∀ n i, Measurable (ξ n i))
    (hξ_ind : iIndepFun (fun p : ℕ × ℕ ↦ ξ p.1 p.2) P)
    (hξ_law : ∀ n i, HasLaw (ξ n i) μ P)
    {Z : ℕ → Ω → ℕ} (hZ0 : Z 0 = fun _ ↦ 1)
    (hZ_succ : ∀ n ω, Z (n + 1) ω = ∑ i ∈ Finset.range (Z n ω), ξ n i ω)
    {W_inf : Ω → ℝ}
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (Z n ω : ℝ) / (offspringMean μ) ^ n) atTop (𝓝 (W_inf ω)))
    {x : ℝ}
    (hx : 120 * (d : ℝ) * offspringMean μ / (offspringMean μ - 1) < x) :
    P.real {ω | x ≤ W_inf ω} ≤
      Real.exp (-universalRightTailRate * ((offspringMean μ - 1) / offspringMean μ) *
        (x / (d : ℝ))) := by
  have hd2 : 2 ≤ d := two_le_of_Ioi_eq_zero_of_one_lt_offspringMean μ hμd hm
  have hx₀_nn : 0 ≤ 120 * (d : ℝ) * offspringMean μ / (offspringMean μ - 1) := by
    have : 0 < offspringMean μ - 1 := sub_pos.mpr hm
    positivity
  have hx_pos : 0 < x := lt_of_le_of_lt hx₀_nn hx
  have hmeas : ∀ n : ℕ, Measurable (fun ω ↦ (Z n ω : ℝ) / (offspringMean μ) ^ n) := fun n ↦
    (measurable_from_top.comp ((measurable_gwRecFiltration hξ_meas hZ0 hZ_succ n).mono
      ((gwRecFiltration ξ hξ_meas).le n) le_rfl)).div_const _
  have hcont : Continuous fun y : ℝ ↦
      Real.exp (-universalRightTailRate * ((offspringMean μ - 1) / offspringMean μ) *
        (y / (d : ℝ))) := by fun_prop
  exact measureReal_limit_ge_le_of_ae_tendsto P _ W_inf hmeas ht _ hcont hx hx_pos
    fun y hy n ↦ measureReal_div_pow_ge_le_of_gwProcess_rec_of_large P hμd hm hξ_meas hξ_ind hξ_law
      hZ0 hZ_succ n hy

/-- Distributional (`HasLaw`) pushforward form of Theorem 1.1: any random
variable `W : Ω → ℝ` having the same distribution as `gwMartingaleExtended μ n` satisfies the
same universal exponential right tail bound. -/
theorem tail_GWBall_of_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {μ : Measure ℕ} [IsProbabilityMeasure μ] {d : ℕ} (hμd : μ (Ioi d) = 0)
    (hm : 1 < offspringMean μ) (n : ℕ∞) {W : Ω → ℝ}
    (hW : HasLaw W ((gwTreeMeasure μ).map (gwMartingaleExtended μ n)) P)
    {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | x ≤ W ω} ≤
      2 * Real.exp (-universalRightTailRate * ((offspringMean μ - 1) / offspringMean μ) *
        (x / (d : ℝ))) := by
  have hmap_eq : P.real {ω | x ≤ W ω} =
      (gwTreeMeasure μ).real {ω | x ≤ gwMartingaleExtended μ n ω} := by
    rw [Measure.real, Measure.real]
    congr 1
    change P (W ⁻¹' Ici x) = (gwTreeMeasure μ) ((gwMartingaleExtended μ n) ⁻¹' Ici x)
    rw [← Measure.map_apply_of_aemeasurable hW.aemeasurable measurableSet_Ici, hW.map_eq,
      Measure.map_apply (measurable_gwMartingaleExtended μ n) measurableSet_Ici]
  rw [hmap_eq]
  exact gwTreeMeasure_real_martingaleExtended_ge_le μ hμd hm n hx

/-- Theorem 1.1 (equation (2)) on an arbitrary probability
space `(Ω, P)` carrying a Galton–Watson process `Z` generated by an i.i.d. array `(ξ_{n,i})` with
bounded supercritical law `μ` and almost-sure martingale limit `W_inf` (which exists by
`Papers.arxiv_2307_07241.ae_tendsto_of_gwProcess_rec`). -/
theorem tail_GWBall :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {μ : Measure ℕ} [IsProbabilityMeasure μ] {d : ℕ},
        μ (Ioi d) = 0 → 1 < offspringMean μ →
        ∀ {ξ : ℕ → ℕ → Ω → ℕ},
          (∀ n i, Measurable (ξ n i)) →
          iIndepFun (fun p : ℕ × ℕ ↦ ξ p.1 p.2) P →
          (∀ n i, HasLaw (ξ n i) μ P) →
        ∀ {Z : ℕ → Ω → ℕ},
          Z 0 = (fun _ ↦ 1) →
          (∀ n ω, Z (n + 1) ω = ∑ i ∈ Finset.range (Z n ω), ξ n i ω) →
        ∀ {W_inf : Ω → ℝ},
          (∀ᵐ ω ∂P, Tendsto (fun k ↦ (Z k ω : ℝ) / (offspringMean μ) ^ k) atTop (𝓝 (W_inf ω))) →
        ∀ (n : ℕ∞) {x : ℝ}, 0 ≤ x →
          P.real {ω | x ≤ WithTop.recTopCoe (W_inf ω)
            (fun k ↦ (Z k ω : ℝ) / (offspringMean μ) ^ k) n} ≤
            c₁ * Real.exp (-c₂ * ((offspringMean μ - 1) / offspringMean μ) * (x / (d : ℝ))) := by
  refine ⟨2, by norm_num, universalRightTailRate, universalRightTailRate_pos, ?_⟩
  intro Ω _ P _ μ _ d hμd hm ξ hξ_meas hξ_ind hξ_law Z hZ0 hZ_succ W_inf ht n x hx
  cases n with
  | coe k =>
    exact measureReal_div_pow_ge_le_of_gwProcess_rec P hμd hm hξ_meas hξ_ind hξ_law hZ0 hZ_succ
      k hx
  | top =>
    exact measureReal_limit_ge_le_of_tendsto_gwProcess_rec P hμd hm hξ_meas hξ_ind hξ_law hZ0
      hZ_succ ht hx

end ArbitraryProbabilitySpaceTransfers

/-! ### 3. Joint non-vacuity and non-degeneracy witness -/

section NonVacuityWitness

private noncomputable def witnessRecPop (ξ : ℕ → ℕ → (ℕ × ℕ → ℕ) → ℕ) :
    ℕ → (ℕ × ℕ → ℕ) → ℕ
  | 0, _ => 1
  | n + 1, ω => ∑ i ∈ Finset.range (witnessRecPop ξ n ω), ξ n i ω

private lemma binaryOffspringMeasure_witness_Ioi_eq_zero :
    binaryOffspringMeasure (1 / 4) 0 (3 / 4) (Ioi 2) = 0 := by
  have hi0 : (0 : ℕ) ∉ Ioi 2 := by simp
  have hi1 : (1 : ℕ) ∉ Ioi 2 := by simp
  have hi2 : (2 : ℕ) ∉ Ioi 2 := by simp
  simp [binaryOffspringMeasure_apply, hi0, hi1, hi2]

private lemma witness_root_zero_pos :
    0 < (gwTreeMeasure (binaryOffspringMeasure (1 / 4) 0 (3 / 4))) {ω : List ℕ → ℕ | ω [] = 0} := by
  have : IsProbabilityMeasure (binaryOffspringMeasure (1 / 4) 0 (3 / 4)) :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  rw [show {ω : List ℕ → ℕ | ω [] = 0} = (fun ω : List ℕ → ℕ ↦ ω []) ⁻¹' {0} from rfl,
    ← Measure.map_apply (measurable_pi_apply []) (measurableSet_singleton 0),
    gwTreeMeasure_map_eval]
  simp [binaryOffspringMeasure_apply]

/-- Non-vacuity and non-degeneracy witness for Theorem 1.1 on
`binaryOffspringMeasure (1/4) 0 (3/4)` (`d = 2`, `m = 3/2`) both on the canonical tree space
and via an explicit i.i.d. array recursion on `Measure.infinitePi`. -/
theorem exists_nontrivial_tail_GWBall_witness :
    ∃ (μ : Measure ℕ) (_ : IsProbabilityMeasure μ) (d : ℕ)
      (_ : μ (Ioi d) = 0) (_ : 1 < offspringMean μ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → ℕ → Ω → ℕ) (_ : ∀ n i, Measurable (ξ n i))
      (_ : iIndepFun (fun p : ℕ × ℕ ↦ ξ p.1 p.2) P) (_ : ∀ n i, HasLaw (ξ n i) μ P)
      (Z : ℕ → Ω → ℕ) (_ : Z 0 = fun _ ↦ 1)
      (_ : ∀ n ω, Z (n + 1) ω = ∑ i ∈ Finset.range (Z n ω), ξ n i ω)
      (W_inf : Ω → ℝ)
      (_ : ∀ᵐ ω ∂P, Tendsto (fun k ↦ (Z k ω : ℝ) / (offspringMean μ) ^ k) atTop (𝓝 (W_inf ω))),
      0 < (gwTreeMeasure μ).real {ω | (4 / 3 : ℝ) ≤ gwMartingale μ 1 ω} ∧
      P.real {ω | (100 : ℝ) ≤ W_inf ω} ≤
        2 * Real.exp (-universalRightTailRate * ((offspringMean μ - 1) / offspringMean μ) *
          ((100 : ℝ) / (d : ℝ))) := by
  let μ := binaryOffspringMeasure (1 / 4) 0 (3 / 4)
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hIoi : μ (Ioi 2) = 0 := binaryOffspringMeasure_witness_Ioi_eq_zero
  have hm : 1 < offspringMean μ := by
    rw [offspringMean_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num)]
    norm_num
  have hm_eq : offspringMean μ = 3 / 2 := by
    rw [offspringMean_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num)]
    norm_num
  let Ω := ℕ × ℕ → ℕ
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ × ℕ ↦ μ)
  let ξ : ℕ → ℕ → Ω → ℕ := fun n i ω ↦ ω (n, i)
  have hξ_meas : ∀ n i, Measurable (ξ n i) := fun n i ↦ measurable_pi_apply (n, i)
  have hξ_ind : iIndepFun (fun p : ℕ × ℕ ↦ ξ p.1 p.2) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ × ℕ ↦ μ) (X := fun _ k ↦ k) (fun _ ↦ measurable_id)
  have hξ_law : ∀ n i, HasLaw (ξ n i) μ P :=
    fun n i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ ↦ μ) (n, i)).hasLaw
  let Z : ℕ → Ω → ℕ := witnessRecPop ξ
  have hZ0 : Z 0 = fun _ ↦ 1 := rfl
  have hZ_succ : ∀ n ω, Z (n + 1) ω = ∑ i ∈ Finset.range (Z n ω), ξ n i ω := fun _ _ ↦ rfl
  rcases ae_tendsto_of_gwProcess_rec P hIoi hm hξ_meas hξ_ind hξ_law hZ0 hZ_succ with
    ⟨W_inf, _, _, ht⟩
  have hnondeg : 0 < (gwTreeMeasure μ).real {ω | (4 / 3 : ℝ) ≤ gwMartingale μ 1 ω} := by
    have hsub : {ω : List ℕ → ℕ | ω [] = 2} ⊆ {ω | (4 / 3 : ℝ) ≤ gwMartingale μ 1 ω} := by
      intro ω hω
      change (4 / 3 : ℝ) ≤ (ulamHarrisGenSize ω 1 : ℝ) / (offspringMean μ) ^ 1
      rw [ulamHarrisGenSize_one, hω, hm_eq]
      norm_num
    have heval : (gwTreeMeasure μ).real {ω : List ℕ → ℕ | ω [] = 2} = 3 / 4 := by
      rw [Measure.real, show {ω : List ℕ → ℕ | ω [] = 2} = (fun ω : List ℕ → ℕ ↦ ω []) ⁻¹' {2}
        from rfl, ← Measure.map_apply (measurable_pi_apply []) (measurableSet_singleton 2),
        gwTreeMeasure_map_eval]
      simp [μ, binaryOffspringMeasure_apply, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    have hpos : 0 < (gwTreeMeasure μ).real {ω : List ℕ → ℕ | ω [] = 2} := by linarith
    exact hpos.trans_le (measureReal_mono hsub (measure_ne_top _ _))
  have htail := measureReal_limit_ge_le_of_tendsto_gwProcess_rec P hIoi hm hξ_meas hξ_ind hξ_law hZ0
    hZ_succ ht (by norm_num : (0 : ℝ) ≤ 100)
  exact ⟨μ, hprob, 2, hIoi, hm, Ω, inferInstance, P, inferInstance, ξ, hξ_meas, hξ_ind, hξ_law,
    Z, hZ0, hZ_succ, W_inf, ht, hnondeg, htail⟩

end NonVacuityWitness

/-! ### 4. Compiled-source discrepancy counterexamples -/

section ErrataCounterexamples

/-- Formalization note (`arXiv:2307.07241v2`, Section 2, lines 404–413): the Poisson parameter
product in the proof of Lemma 2.1 is `(3 / 8) * (16 / 15) = 2 / 5 ≠ 1 / 3`. -/
theorem erratum_poisson_rate_product_ne :
    (3 / 8 : ℝ) * (16 / 15) = 2 / 5 ∧ (3 / 8 : ℝ) * (16 / 15) ≠ 1 / 3 := by
  constructor <;> norm_num

/-- Formalization note (`arXiv:2307.07241v2`, Section 2, lines 404–413): `Po(1 / 3)` is strictly
stochastically smaller than `Po(2 / 5)` at `{k | 1 ≤ k}`. -/
theorem erratum_poissonMeasure_tail_lt :
    (poissonMeasure (1 / 3 : ℝ≥0)).real (Ici 1) <
      (poissonMeasure (2 / 5 : ℝ≥0)).real (Ici 1) := by
  have hcompl : ({0} : Set ℕ)ᶜ = Ici 1 := by ext k; simp; omega
  rw [← hcompl, probReal_compl_eq_one_sub (measurableSet_singleton 0),
    probReal_compl_eq_one_sub (measurableSet_singleton 0), poissonMeasure_real_singleton,
    poissonMeasure_real_singleton]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat]
  linarith [Real.exp_strictMono (show -(2 / 5 : ℝ) < -(1 / 3 : ℝ) by norm_num)]

/-- Formalization note (`arXiv:2307.07241v2`, Section 2, lines 404–413): at the true Poisson rate
`m = (3 / 8) * (16 / 15) = 2 / 5`, `e * m > 1`, so the simplified bound `(e m)^r`
exceeds `1` rather than giving exponential decay. -/
theorem erratum_exp_mul_poisson_rate_gt_one :
    1 < Real.exp 1 * ((3 / 8 : ℝ) * (16 / 15)) := by
  linarith [Real.exp_one_gt_d9]

private lemma witness_root_zero_mem_leaf_event (μ : Measure ℕ) (hm : 1 < offspringMean μ) :
    let m := offspringMean μ
    let a := 8 * m / (m - 1)
    {ω : List ℕ → ℕ | ω [] = 0} ⊆
      {ω : List ℕ → ℕ | gwExploreDepth a 2 m 1 [] 0 ω = ExploreTree.leaf [] 0} := by
  intro m a ω hω
  have hm_pos : 0 < m := by linarith
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hnt : ¬ gwTriggers a 2 m 0 (ulamHarrisShift [] ω) := by
    rintro ⟨g, hg⟩
    rw [gwTriggersAt_def, ulamHarrisShift_nil] at hg
    have hzero : ulamHarrisGenSize ω (g + 1) = 0 := by
      have h1 : ulamHarrisGenSize ω 1 = 0 := by simpa [ulamHarrisGenSize_one] using hω
      clear hg
      induction g with
      | zero => exact h1
      | succ g ih =>
        rw [ulamHarrisGenSize_apply, Finset.card_eq_zero] at ih
        rw [ulamHarrisGenSize_succ_eq_sum, ih, Finset.sum_empty]
    rw [hzero, Nat.cast_zero] at hg
    have hpos : 0 < a * 2 * m ^ (0 + g + 1) := by positivity
    simp only [Nat.cast_ofNat] at hg
    linarith only [hg, hpos]
  change gwExploreDepth a 2 m (0 + 1) [] 0 ω = ExploreTree.leaf [] 0
  rw [gwExploreDepth_succ, (gwBfsTrace_eq_none_iff a 2 m 0 (ulamHarrisShift [] ω)).mpr hnt]

private lemma witness_two_zero_zero_mem_leaf_event (μ : Measure ℕ) (hm : 1 < offspringMean μ) :
    let m := offspringMean μ
    let a := 8 * m / (m - 1)
    {ω : List ℕ → ℕ | ω [] = 2 ∧ ω [0] = 0 ∧ ω [1] = 0} ⊆
      {ω : List ℕ → ℕ | gwExploreDepth a 2 m 1 [] 0 ω = ExploreTree.leaf [] 0} := by
  intro m a ω ⟨hroot, h0, h1⟩
  have hm_pos : 0 < m := by linarith
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm
  have ha8 : 8 < a := by dsimp [a]; rw [lt_div_iff₀ hm1_pos]; linarith
  have hnt : ¬ gwTriggers a 2 m 0 (ulamHarrisShift [] ω) := by
    rintro ⟨g, hg⟩
    rw [gwTriggersAt_def, ulamHarrisShift_nil] at hg
    cases g with
    | zero =>
      rw [ulamHarrisGenSize_one, hroot] at hg
      have hpow : 1 ≤ m ^ (0 + 0 + 1) := one_le_pow₀ hm.le
      have h2_le : (2 : ℝ) ≤ a * 2 * m ^ (0 + 0 + 1) := by nlinarith only [ha8, hpow]
      simp only [Nat.cast_ofNat] at hg
      linarith only [hg, h2_le]
    | succ g =>
      have hZ2 : ulamHarrisGenSize ω 2 = 0 := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, ulamHarrisGenSize_succ_eq_sum]
        have hgen1 : ulamHarrisGenFinset ω 1 = {[0], [1]} := by
          ext u
          simp only [ulamHarrisGenFinset_succ, ulamHarrisGenFinset_zero, Finset.mem_biUnion,
            Finset.mem_singleton, exists_eq_left, hroot, Finset.mem_image, Finset.mem_range,
            Finset.mem_insert, List.nil_append]
          constructor
          · rintro ⟨k, hk, rfl⟩
            have hcases : k = 0 ∨ k = 1 := by omega
            rcases hcases with rfl | rfl <;> simp
          · rintro (rfl | rfl)
            · exact ⟨0, by norm_num, rfl⟩
            · exact ⟨1, by norm_num, rfl⟩
        rw [hgen1]
        simp [h0, h1]
      have hZ_zero : ulamHarrisGenSize ω (g + 2) = 0 := by
        clear hg
        induction g with
        | zero => exact hZ2
        | succ g ih =>
          rw [ulamHarrisGenSize_apply, Finset.card_eq_zero] at ih
          rw [show g + 1 + 2 = (g + 2) + 1 from by omega, ulamHarrisGenSize_succ_eq_sum, ih,
            Finset.sum_empty]
      rw [show g + 1 + 1 = g + 2 from by omega, hZ_zero, Nat.cast_zero] at hg
      have hpos : 0 < a * 2 * m ^ (0 + (g + 1) + 1) := by positivity
      simp only [Nat.cast_ofNat] at hg
      linarith only [hg, hpos]
  change gwExploreDepth a 2 m (0 + 1) [] 0 ω = ExploreTree.leaf [] 0
  rw [gwExploreDepth_succ, (gwBfsTrace_eq_none_iff a 2 m 0 (ulamHarrisShift [] ω)).mpr hnt]

/-- Formalization note (`arXiv:2307.07241v2`, Section 2, line 441): on the bounded supercritical
offspring law `binaryOffspringMeasure (1/4) 0 (3/4)`, the zero-internal-node tree
`T = ExploreTree.leaf [] 0` has strictly positive probability `≥ 1/4`, yet satisfies
`∑_{j ∈ T.leaves} m^{-k_j} = 1 > 0 = 3 * a * d * |i_T|`. -/
theorem erratum_leafWeightSum_at_numInternal_zero :
    let μ := binaryOffspringMeasure (1 / 4) 0 (3 / 4)
    let m := offspringMean μ
    let a := 8 * m / (m - 1)
    let T := ExploreTree.leaf [] 0
    IsProbabilityMeasure μ ∧ μ (Ioi 2) = 0 ∧ 1 < m ∧
      (gwTreeMeasure μ) {ω | gwExploreDepth a 2 m 1 [] 0 ω = T} ≠ 0 ∧
      T.numInternal = 0 ∧
      3 * a * (2 : ℝ) * (T.numInternal : ℝ) < (T.leaves.map fun j ↦ m ^ (-(j.2 : ℤ))).sum := by
  intro μ m a T
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hIoi : μ (Ioi 2) = 0 := binaryOffspringMeasure_witness_Ioi_eq_zero
  have hm : 1 < m := by
    dsimp [m]
    rw [offspringMean_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num)]
    norm_num
  have hsub := witness_root_zero_mem_leaf_event μ hm
  have hroot_pos : 0 < (gwTreeMeasure μ) {ω : List ℕ → ℕ | ω [] = 0} := witness_root_zero_pos
  have hne : (gwTreeMeasure μ) {ω | gwExploreDepth a 2 m 1 [] 0 ω = T} ≠ 0 :=
    ne_of_gt (hroot_pos.trans_le (measure_mono hsub))
  refine ⟨hprob, hIoi, hm, hne, ExploreTree.numInternal_leaf [] 0, ?_⟩
  simp [T, ExploreTree.leaves_leaf, ExploreTree.numInternal_leaf]

/-- Formalization note (`arXiv:2307.07241v2`, Section 2, line 447): on
`binaryOffspringMeasure (1/4) 0 (3/4)` at `T = ExploreTree.leaf [] 0` (`|i_T| = 0`, positive
probability event), `𝔼[W_0 ∣ T] = 1 > 0 = 4 * a * d * |i_T|`. -/
theorem erratum_condExp_martingale_at_numInternal_zero :
    let μ := binaryOffspringMeasure (1 / 4) 0 (3 / 4)
    let m := offspringMean μ
    let a := 8 * m / (m - 1)
    let T := ExploreTree.leaf [] 0
    let S := {ω : List ℕ → ℕ | gwExploreDepth a 2 m 1 [] 0 ω = T}
    (gwTreeMeasure μ) S ≠ 0 ∧ T.numInternal = 0 ∧
      4 * a * (2 : ℝ) * (T.numInternal : ℝ) <
        ∫ ω, gwMartingale μ 0 ω ∂(gwTreeMeasure μ)[| S] := by
  intro μ m a T S
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hm : 1 < m := by
    dsimp [m]
    rw [offspringMean_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num)]
    norm_num
  have hsub := witness_root_zero_mem_leaf_event μ hm
  have hroot_pos : 0 < (gwTreeMeasure μ) {ω : List ℕ → ℕ | ω [] = 0} := witness_root_zero_pos
  have hne : (gwTreeMeasure μ) S ≠ 0 := ne_of_gt (hroot_pos.trans_le (measure_mono hsub))
  have : IsProbabilityMeasure (gwTreeMeasure μ)[| S] := cond_isProbabilityMeasure hne
  refine ⟨hne, ExploreTree.numInternal_leaf [] 0, ?_⟩
  simp [T, ExploreTree.numInternal_leaf, gwMartingale_zero]

/-- Formalization note (`arXiv:2307.07241v2`, Section 2, line 445): on
`binaryOffspringMeasure (1/4) 0 (3/4)` at `T = ExploreTree.leaf [] 0` (`|i_T| = 0`, positive
probability event), the conditional variance of `W_1` given `T` is strictly positive
(`> 0 = (3/8) * a^2 * d^2 * |i_T|`). -/
theorem erratum_condVar_martingale_at_numInternal_zero :
    let μ := binaryOffspringMeasure (1 / 4) 0 (3 / 4)
    let m := offspringMean μ
    let a := 8 * m / (m - 1)
    let T := ExploreTree.leaf [] 0
    let S := {ω : List ℕ → ℕ | gwExploreDepth a 2 m 1 [] 0 ω = T}
    let Q := (gwTreeMeasure μ)[| S]
    (gwTreeMeasure μ) S ≠ 0 ∧ T.numInternal = 0 ∧
      (3 / 8 : ℝ) * a ^ 2 * (2 : ℝ) ^ 2 * (T.numInternal : ℝ) <
        ∫ ω, (gwMartingale μ 1 ω - ∫ ω', gwMartingale μ 1 ω' ∂Q) ^ 2 ∂Q := by
  intro μ m a T S Q
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hm_eq : m = 3 / 2 := by
    dsimp [m]
    rw [offspringMean_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num)]
    norm_num
  have hm : 1 < m := by rw [hm_eq]; norm_num
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hS_meas : MeasurableSet S := measurableSet_gwExploreDepth_eq ha0 (by linarith) 1 [] 0 T
  let E₀ : Set (List ℕ → ℕ) := {ω | ω [] = 0}
  let E₂ : Set (List ℕ → ℕ) := {ω | ω [] = 2 ∧ ω [0] = 0 ∧ ω [1] = 0}
  have hE₀_sub : E₀ ⊆ S := witness_root_zero_mem_leaf_event μ hm
  have hE₂_sub : E₂ ⊆ S := witness_two_zero_zero_mem_leaf_event μ hm
  have hE₀_meas : MeasurableSet E₀ := (measurable_pi_apply []) (measurableSet_singleton 0)
  have hE₂_meas : MeasurableSet E₂ :=
    ((measurable_pi_apply []) (measurableSet_singleton 2)).inter
      (((measurable_pi_apply [0]) (measurableSet_singleton 0)).inter
        ((measurable_pi_apply [1]) (measurableSet_singleton 0)))
  have hE₀_pos : 0 < (gwTreeMeasure μ) E₀ := witness_root_zero_pos
  have hE₂_pos : 0 < (gwTreeMeasure μ) E₂ := by
    let φ : Fin 3 → List ℕ := ![ [], [0], [1] ]
    have hφ_inj : Function.Injective φ := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [φ]
    have hmap : (gwTreeMeasure μ).map (fun ω (i : Fin 3) ↦ ω (φ i)) =
        Measure.pi (fun _ : Fin 3 ↦ μ) := by
      have hind := ((iIndepFun_eval_gwTreeMeasure μ).precomp hφ_inj).map_fun_eq_pi_map
        (fun i ↦ (measurable_pi_apply (φ i)).aemeasurable)
      simpa [gwTreeMeasure_map_eval] using hind
    have hE₂_eq : E₂ = (fun ω (i : Fin 3) ↦ ω (φ i)) ⁻¹'
        ({![2, 0, 0]} : Set (Fin 3 → ℕ)) := by
      ext ω
      simp only [E₂, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
      constructor
      · intro ⟨h₀, h₁, h₂⟩ i
        fin_cases i <;> simp [φ, h₀, h₁, h₂]
      · intro h
        exact ⟨by simpa [φ] using h 0, by simpa [φ] using h 1, by simpa [φ] using h 2⟩
    rw [hE₂_eq, ← Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (φ i))
      (measurableSet_singleton _), hmap, Measure.pi_singleton]
    have hμ2 : 0 < μ {2} := by simp [μ, binaryOffspringMeasure_apply]
    have hμ0 : 0 < μ {0} := by simp [μ, binaryOffspringMeasure_apply]
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact ENNReal.mul_pos (ENNReal.mul_pos hμ2.ne' hμ0.ne').ne' hμ0.ne'
  have hS_ne : (gwTreeMeasure μ) S ≠ 0 := ne_of_gt (hE₀_pos.trans_le (measure_mono hE₀_sub))
  have : IsProbabilityMeasure Q := cond_isProbabilityMeasure hS_ne
  refine ⟨hS_ne, ExploreTree.numInternal_leaf [] 0, ?_⟩
  simp only [T, ExploreTree.numInternal_leaf, Nat.cast_zero, mul_zero]
  set c := ∫ ω', gwMartingale μ 1 ω' ∂Q
  have hIoi : μ (Ioi 2) = 0 := binaryOffspringMeasure_witness_Ioi_eq_zero
  have hae_d : ∀ᵐ ω ∂(gwTreeMeasure μ), ∀ u : List ℕ, ω u ≤ 2 := by
    rw [ae_all_iff]
    intro u
    rw [ae_iff, show {ω : List ℕ → ℕ | ¬ ω u ≤ 2} = (fun ω ↦ ω u) ⁻¹' Ioi 2 from by
      ext ω; simp [mem_Ioi]]
    rw [← Measure.map_apply (measurable_pi_apply u) measurableSet_Ioi, gwTreeMeasure_map_eval, hIoi]
  have hf_int : Integrable (fun ω ↦ (gwMartingale μ 1 ω - c) ^ 2) Q := by
    refine Integrable.of_bound
      (((measurable_gwMartingale μ 1).sub_const c).pow_const 2).aestronglyMeasurable
      ((4 / 3 + |c|) ^ 2) ?_
    have hae_Q : ∀ᵐ ω ∂Q, ∀ u : List ℕ, ω u ≤ 2 :=
      ae_iff.mpr (by
        have h0 := ae_iff.mp hae_d
        rw [ProbabilityTheory.cond_apply hS_meas]
        have hsub0 : S ∩ {ω | ¬ ∀ u : List ℕ, ω u ≤ 2} ⊆ {ω | ¬ ∀ u : List ℕ, ω u ≤ 2} :=
          Set.inter_subset_right
        rw [measure_mono_null hsub0 h0, mul_zero])
    filter_upwards [hae_Q] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hW1_nn : 0 ≤ gwMartingale μ 1 ω := gwMartingale_nonneg μ 1 ω
    have hW1_le : gwMartingale μ 1 ω ≤ 4 / 3 := by
      rw [gwMartingale_def, ulamHarrisGenSize_one, show offspringMean μ = m from rfl, hm_eq,
        pow_one]
      have hω0 : (ω [] : ℝ) ≤ 2 := Nat.cast_le.mpr (hω [])
      linarith only [hω0]
    have habs : |gwMartingale μ 1 ω - c| ≤ 4 / 3 + |c| :=
      (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg hW1_nn]; exact hW1_le) le_rfl)
    exact sq_le_sq' (neg_le_of_abs_le habs) (le_of_abs_le habs)
  have hQ_pos : ∀ {E : Set (List ℕ → ℕ)}, E ⊆ S → 0 < (gwTreeMeasure μ) E → 0 < Q.real E := by
    intro E hES hEpos
    rw [Measure.real, ENNReal.toReal_pos_iff]
    refine ⟨?_, measure_lt_top Q E⟩
    rw [ProbabilityTheory.cond_apply hS_meas, Set.inter_eq_self_of_subset_right hES]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) hEpos.ne'
  by_cases hc : c = 0
  · have hE₂_Q : 0 < Q.real E₂ := hQ_pos hE₂_sub hE₂_pos
    have hlb : (4 / 3 : ℝ) ^ 2 * Q.real E₂ ≤ ∫ ω in E₂, (gwMartingale μ 1 ω - c) ^ 2 ∂Q := by
      have hcongr : ∀ ω ∈ E₂, (4 / 3 : ℝ) ^ 2 = (gwMartingale μ 1 ω - c) ^ 2 := fun ω hω ↦ by
        rw [gwMartingale_def, ulamHarrisGenSize_one, hω.1, show offspringMean μ = m from rfl, hm_eq,
          hc]
        norm_num
      rw [setIntegral_congr_fun hE₂_meas fun ω hω ↦ (hcongr ω hω).symm, setIntegral_const,
        smul_eq_mul, mul_comm]
    have hmono : ∫ ω in E₂, (gwMartingale μ 1 ω - c) ^ 2 ∂Q ≤
        ∫ ω, (gwMartingale μ 1 ω - c) ^ 2 ∂Q :=
      setIntegral_le_integral hf_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hpos : 0 < (4 / 3 : ℝ) ^ 2 * Q.real E₂ := mul_pos (by norm_num) hE₂_Q
    exact hpos.trans_le (hlb.trans hmono)
  · have hE₀_Q : 0 < Q.real E₀ := hQ_pos hE₀_sub hE₀_pos
    have hlb : c ^ 2 * Q.real E₀ ≤ ∫ ω in E₀, (gwMartingale μ 1 ω - c) ^ 2 ∂Q := by
      have hcongr : ∀ ω ∈ E₀, c ^ 2 = (gwMartingale μ 1 ω - c) ^ 2 := fun ω hω ↦ by
        have hmem : ω [] = 0 := hω
        rw [gwMartingale_def, ulamHarrisGenSize_one, hmem]
        simp
      rw [setIntegral_congr_fun hE₀_meas fun ω hω ↦ (hcongr ω hω).symm, setIntegral_const,
        smul_eq_mul, mul_comm]
    have hmono : ∫ ω in E₀, (gwMartingale μ 1 ω - c) ^ 2 ∂Q ≤
        ∫ ω, (gwMartingale μ 1 ω - c) ^ 2 ∂Q :=
      setIntegral_le_integral hf_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hpos : 0 < c ^ 2 * Q.real E₀ := mul_pos (sq_pos_of_ne_zero hc) hE₀_Q
    exact hpos.trans_le (hlb.trans hmono)

end ErrataCounterexamples

end Papers.arxiv_2307_07241
