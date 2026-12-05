module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Polunin, Vladimir Vasilyev,
   Nelly Erygina, "Mapping properties of certain integral operators", arXiv:2305.08214 (v1),
   https://arxiv.org/abs/2305.08214v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2305_08214.Defs

import Papers.arxiv_2305_08214.SecondVariant
import PaperLib.Analysis.IntegralOperator.MixedHilleTamarkin

/-!
# Counterexamples to the Unedited Threshold on Second-Variant Weighted Spaces

This module constructs standing-assumption-compliant counterexamples and a direct disproof showing
that the unedited lower bound on $\varkappa$ printed in Theorem 3 of Victor Polunin, Vladimir
Vasilyev, and Nelly Erygina, *Mapping properties of certain integral operators*
(`arXiv:2305.08214v1`, Section 3.2, `main.tex` lines 248 and 287), fails in the strictly expanding
exponent regime $p_1 < p_2$.

In `main.tex` line 248 (derived in line 287), Theorem 3 asks for
$$\varkappa > \max\!\left\{\frac{1}{q_1} - \frac{2s_1}{p_2},\;
  \frac{1}{p_2} + \frac{1}{q_1} + \frac{2s_2}{p_2} - \frac{2s_1}{p_1}\right\}$$
for $s_1 < 0$. While this condition suffices when $p_2 \le p_1$
(`Papers.arxiv_2305_08214.secondPowerKernelCLMOfLe`), at
$(p_1, q_1, p_2, s_1, s_2, \varkappa) = (2, 2, 4, -2, -10, 2)$ with
$K(x, y) = (1 + |x| + |y|)^{-2}$ (`Papers.arxiv_2305_08214.modelPowerKernel ℝ 2`):

1. All standing exponent hypotheses, the printed inequality
   $\max\{1/q_1 - 2s_1/p_2,\, 1/p_2 + 1/q_1 + 2s_2/p_2 - 2s_1/p_1\} = 3/2 < 2$, and the two-sided
   kernel condition `Papers.arxiv_2305_08214.IsPowerEquivKernel (modelPowerKernel ℝ 2) 2` hold
   simultaneously (`Papers.arxiv_2305_08214.unedited_secondPowerKernel_hypotheses_witness`).
2. The linear-growth function $y \mapsto 1 + |y|$ lies in
   `Papers.arxiv_2305_08214.WeightedSobolevSecond ℝ 2 (-2)`
   (`Papers.arxiv_2305_08214.memLp_one_add_abs_second_two_neg_two`), yet the fiber
   $y \mapsto K(x, y)(1 + |y|)$ fails to be Lebesgue integrable on $\mathbb{R}$ at **every**
   point $x \in \mathbb{R}$
   (`Papers.arxiv_2305_08214.not_integrable_modelPowerKernel_two_mul_one_add_abs`).
3. The compactly supported truncations
   `secondCounterexampleSeq n = (Set.Icc 0 n).indicator (fun y ↦ 1 + |y|)` lie in
   `WeightedSobolevSecond ℝ 2 (-2)` with norm at most $\sqrt{2}$
   (`Papers.arxiv_2305_08214.memLp_secondCounterexampleSeq`,
   `Papers.arxiv_2305_08214.norm_secondCounterexampleSeq_toLp_le`), have integrable kernel
   images belonging to `WeightedSobolevSecond ℝ 4 (-10)`
   (`Papers.arxiv_2305_08214.integrable_modelPowerKernel_two_mul_secondCounterexampleSeq`,
   `Papers.arxiv_2305_08214.memLp_integral_modelPowerKernel_two_secondCounterexampleSeq`), and
   satisfy the dyadic lower bounds $m / 8$ on $[0, 1]$ and $m / 256$ in target norm
   (`Papers.arxiv_2305_08214.le_integral_modelPowerKernel_two_secondCounterexampleSeq_two_pow`,
   `Papers.arxiv_2305_08214.le_norm_integral_secondCounterexampleSeq_two_pow`), ruling out any
   uniform norm bound (`Papers.arxiv_2305_08214.not_exists_norm_bound_secondCounterexampleSeq`),
   any continuous linear operator agreeing almost everywhere with the integral on the truncations
   (`Papers.arxiv_2305_08214.not_exists_clm_agreeing_on_secondCounterexampleSeq`), and the
   universally quantified printed Theorem 3 statement itself
   (`Papers.arxiv_2305_08214.not_unedited_secondPowerKernel_bounded`).

## Main declarations

* `Papers.arxiv_2305_08214.unedited_secondPowerKernel_hypotheses_witness`: standing and printed
  Theorem 3 hypotheses witness at `(p₁, q₁, p₂, s₁, s₂, κ) = (2, 2, 4, -2, -10, 2)` and
  `K = modelPowerKernel ℝ 2`.
* `Papers.arxiv_2305_08214.memLp_one_add_abs_second_two_neg_two`,
  `Papers.arxiv_2305_08214.not_integrable_modelPowerKernel_two_mul_one_add_abs`: pointwise
  non-integrability of `y ↦ modelPowerKernel ℝ 2 x y * (1 + |y|)` at every `x : ℝ` for
  `1 + |·| ∈ WeightedSobolevSecond ℝ 2 (-2)`.
* `Papers.arxiv_2305_08214.secondCounterexampleSeq`,
  `Papers.arxiv_2305_08214.secondCounterexampleSeq_def`,
  `Papers.arxiv_2305_08214.secondCounterexampleSeq_apply`,
  `Papers.arxiv_2305_08214.memLp_secondCounterexampleSeq`,
  `Papers.arxiv_2305_08214.norm_secondCounterexampleSeq_toLp_le`,
  `Papers.arxiv_2305_08214.integrable_modelPowerKernel_two_mul_secondCounterexampleSeq`,
  `Papers.arxiv_2305_08214.memLp_integral_modelPowerKernel_two_secondCounterexampleSeq`,
  `Papers.arxiv_2305_08214.le_integral_modelPowerKernel_two_secondCounterexampleSeq_two_pow`,
  `Papers.arxiv_2305_08214.le_norm_integral_secondCounterexampleSeq_two_pow`,
  `Papers.arxiv_2305_08214.not_exists_norm_bound_secondCounterexampleSeq`,
  `Papers.arxiv_2305_08214.not_exists_clm_agreeing_on_secondCounterexampleSeq`: compactly
  supported truncation family witnessing norm blowup and non-existence of a continuous linear
  integral operator.
* `Papers.arxiv_2305_08214.not_unedited_secondPowerKernel_bounded`: direct disproof negating the
  printed Theorem 3 boundedness statement with denominator `2 * s₁ / p₂`.

## Source correspondence

* `arXiv:2305.08214v1`, Section 3.2, Theorem 3 (`main.tex` lines 248 and 287): counterexamples and
  formal refutation of the printed lower bound $\varkappa > \max\{1/q_1 - 2s_1/p_2,\,
  1/p_2 + 1/q_1 + 2s_2/p_2 - 2s_1/p_1\}$ when $p_1 < p_2$
  (`Papers.arxiv_2305_08214.unedited_secondPowerKernel_hypotheses_witness`,
  `Papers.arxiv_2305_08214.not_integrable_modelPowerKernel_two_mul_one_add_abs`,
  `Papers.arxiv_2305_08214.not_exists_clm_agreeing_on_secondCounterexampleSeq`,
  `Papers.arxiv_2305_08214.not_unedited_secondPowerKernel_bounded`).

## Formalization Notes

* `arXiv:2305.08214v1`, Section 3.2, Theorem 3 (`main.tex` lines 248 and 287; also note a minor
  subscript typo $p-1$ for $p_1$ in $(1 + |y|)^{-2s_1/{p-1}}$ at line 279): line 287 rewrites the
  inner-integral convergence inequality $-q_1(2s_1/p_1 + \varkappa) < -1$ as
  $\varkappa > 1/q_1 - 2s_1/p_2$, carrying the denominator $p_2$ instead of $p_1$ into the first
  branch of the lower bound on $\varkappa$ in Theorem 3 (line 248). For $q_1 > 0$,
  $-q_1(2s_1/p_1 + \varkappa) < -1$ is algebraically equivalent to $\varkappa > 1/q_1 - 2s_1/p_1$.
  When $p_1 < p_2$, the printed statement is false as formalized in
  `Papers.arxiv_2305_08214.not_unedited_secondPowerKernel_bounded`,
  `Papers.arxiv_2305_08214.not_integrable_modelPowerKernel_two_mul_one_add_abs`,
  `Papers.arxiv_2305_08214.not_exists_norm_bound_secondCounterexampleSeq`, and
  `Papers.arxiv_2305_08214.not_exists_clm_agreeing_on_secondCounterexampleSeq`. Replacing
  $2s_1/p_2$ with $2s_1/p_1$ restores Theorem 3 (`Papers.arxiv_2305_08214.secondPowerKernelCLM`
  in `Papers/arxiv_2305_08214/SecondVariant.lean`), and when $p_2 \le p_1$ the printed condition
  already suffices (`Papers.arxiv_2305_08214.secondPowerKernelCLMOfLe`).
-/

public section

namespace Papers.arxiv_2305_08214

open MeasureTheory
open scoped ENNReal NNReal

/-! ### Counterexamples to the unedited `2 * s₁ / p₂` threshold (`p₁ = 2 < p₂ = 4`) -/

/-- Parameter and kernel witness `(p₁, q₁, p₂, s₁, s₂, κ) = (2, 2, 4, -2, -10, 2)` satisfying all
standing exponent hypotheses together with the unedited threshold
`max (1 / q₁ - 2 * s₁ / p₂) (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁) = 3 / 2 < 2 = κ` and
two-sided kernel equivalence `IsPowerEquivKernel (modelPowerKernel ℝ 2) 2`. -/
theorem unedited_secondPowerKernel_hypotheses_witness :
    (1 : ℝ) < 2 ∧ (1 : ℝ) < 4 ∧ (1 : ℝ) / 2 + 1 / 2 = 1 ∧ (-2 : ℝ) < 0 ∧
      max ((1 : ℝ) / 2 - 2 * (-2) / 4) (1 / 4 + 1 / 2 + 2 * (-10) / 4 - 2 * (-2) / 2) < 2 ∧
      IsPowerEquivKernel (modelPowerKernel ℝ 2) 2 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    isPowerEquivKernel_modelPowerKernel ℝ 2⟩

/-- The linear-growth function `y ↦ 1 + |y|` belongs to `WeightedSobolevSecond ℝ 2 (-2)` since
`∫ (1 + |y|) ^ 2 * (1 + |y|) ^ (-4) = ∫ (1 + |y|) ^ (-2) < ∞`. -/
theorem memLp_one_add_abs_second_two_neg_two :
    MemLp (fun y : ℝ ↦ 1 + |y|) (ENNReal.ofReal 2) (powerWeightMeasure (2 * (-2))) := by
  have h := (memLp_one_add_abs_rpow_second_iff (p := 2) (α := 1) (s := -2) zero_lt_two).2
    (by norm_num)
  simpa only [Real.rpow_one] using h

/-- Pointwise divergence counterexample to the unedited `2 * s₁ / p₂` threshold: although
`y ↦ 1 + |y|` lies in `WeightedSobolevSecond ℝ 2 (-2)` and `(p₁, q₁, p₂, s₁, s₂, κ) =
(2, 2, 4, -2, -10, 2)` satisfies the unedited inequality, the fiber
`y ↦ modelPowerKernel ℝ 2 x y * (1 + |y|)` fails to be Lebesgue integrable on `ℝ` at **every**
point `x : ℝ`. -/
theorem not_integrable_modelPowerKernel_two_mul_one_add_abs (x : ℝ) :
    ¬ Integrable (fun y : ℝ ↦ modelPowerKernel ℝ 2 x y * (1 + |y|)) volume := by
  intro hint
  have hx0 : 0 < 1 + |x| := one_add_abs_pos x
  have hdom : Integrable (fun y : ℝ ↦ (1 + |x|) ^ (-2 : ℝ) * (1 + |y|) ^ (-1 : ℝ)) volume := by
    refine hint.mono'
      (continuous_const.mul (continuous_one_add_abs_rpow (-1))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    have hy0 : 0 < 1 + |y| := one_add_abs_pos y
    have hxy0 : 0 < 1 + |x| + |y| := by positivity
    have hprod : 1 + |x| + |y| ≤ (1 + |x|) * (1 + |y|) := by
      nlinarith [abs_nonneg x, abs_nonneg y]
    have hrpow : ((1 + |x|) * (1 + |y|)) ^ (-2 : ℝ) ≤ (1 + |x| + |y|) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hxy0 hprod (by norm_num)
    rw [Real.norm_of_nonneg (mul_nonneg (one_add_abs_rpow_nonneg (-2) x)
      (one_add_abs_rpow_nonneg (-1) y)), modelPowerKernel_apply, RCLike.ofReal_real_eq_id, id_eq]
    calc (1 + |x|) ^ (-2 : ℝ) * (1 + |y|) ^ (-1 : ℝ)
        = (1 + |x|) ^ (-2 : ℝ) * ((1 + |y|) ^ (-2 : ℝ) * (1 + |y|) ^ (1 : ℝ)) := by
          rw [← Real.rpow_add hy0]
          norm_num
      _ = ((1 + |x|) * (1 + |y|)) ^ (-2 : ℝ) * (1 + |y|) := by
          rw [Real.mul_rpow hx0.le hy0.le, Real.rpow_one, mul_assoc]
      _ ≤ (1 + |x| + |y|) ^ (-2 : ℝ) * (1 + |y|) :=
          mul_le_mul_of_nonneg_right hrpow hy0.le
  have hinv_int : Integrable (fun y : ℝ ↦ (1 + |y|) ^ (-1 : ℝ)) volume := by
    refine (hdom.const_mul ((1 + |x|) ^ (2 : ℝ))).congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← mul_assoc, ← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero, one_mul]
  have hlt : (-1 : ℝ) < -1 := integrable_one_add_abs_rpow_iff.1 hinv_int
  norm_num at hlt

/-- Compactly supported truncation `(Set.Icc 0 n).indicator (fun y ↦ 1 + |y|)` of `1 + |y|`, used
to witness norm-unboundedness of `modelPowerKernel ℝ 2` from `WeightedSobolevSecond ℝ 2 (-2)` to
`WeightedSobolevSecond ℝ 4 (-10)` on integrable inputs. -/
noncomputable def secondCounterexampleSeq (n : ℕ) : ℝ → ℝ :=
  (Set.Icc (0 : ℝ) n).indicator fun y ↦ 1 + |y|

/-- Unfolding equation for `secondCounterexampleSeq`. -/
theorem secondCounterexampleSeq_def (n : ℕ) :
    secondCounterexampleSeq n = (Set.Icc (0 : ℝ) n).indicator fun y ↦ 1 + |y| := by
  rfl

@[simp, grind =]
theorem secondCounterexampleSeq_apply (n : ℕ) (y : ℝ) :
    secondCounterexampleSeq n y = ((Set.Icc (0 : ℝ) n).indicator fun t ↦ 1 + |t|) y := by
  rfl

private theorem measurable_secondCounterexampleSeq (n : ℕ) :
    Measurable (secondCounterexampleSeq n) := by
  rw [secondCounterexampleSeq_def]
  exact (continuous_const.add continuous_abs).measurable.indicator measurableSet_Icc

/-- Every truncation `secondCounterexampleSeq n` belongs to `WeightedSobolevSecond ℝ 2 (-2)`. -/
theorem memLp_secondCounterexampleSeq (n : ℕ) :
    MemLp (secondCounterexampleSeq n) (ENNReal.ofReal 2) (powerWeightMeasure (2 * (-2))) := by
  refine memLp_one_add_abs_second_two_neg_two.mono'
    (aestronglyMeasurable_powerWeightMeasure_iff.2
      (measurable_secondCounterexampleSeq n).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [secondCounterexampleSeq_apply]
  exact (norm_indicator_le_norm_self (fun t : ℝ ↦ 1 + |t|) y).trans_eq
    (Real.norm_of_nonneg (one_add_abs_pos y).le)

/-- Uniform source-norm bound: for every `n : ℕ`, the `WeightedSobolevSecond ℝ 2 (-2)` norm of
`secondCounterexampleSeq n` is at most `√2`. -/
theorem norm_secondCounterexampleSeq_toLp_le (n : ℕ) :
    ‖(memLp_secondCounterexampleSeq n).toLp (secondCounterexampleSeq n)‖ ≤ Real.sqrt 2 := by
  let fn : WeightedSobolevSecond ℝ 2 (-2) :=
    (memLp_secondCounterexampleSeq n).toLp (secondCounterexampleSeq n)
  have hsq : ‖fn‖ ^ 2 ≤ 2 := by
    rw [← Real.rpow_two, norm_rpow_weightedSobolevSecond_eq fn]
    have hcongr : ∫ y : ℝ, ‖fn y‖ ^ (2 : ℝ) * (1 + |y|) ^ (2 * (-2 : ℝ)) =
        ∫ y : ℝ, ‖secondCounterexampleSeq n y‖ ^ (2 : ℝ) * (1 + |y|) ^ (2 * (-2 : ℝ)) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_eq_powerWeightMeasure_iff.1
        (MemLp.coeFn_toLp (memLp_secondCounterexampleSeq n))] with y hy
      rw [hy]
    have hdom_int : Integrable (fun y : ℝ ↦ (1 + |y|) ^ (-2 : ℝ)) volume :=
      integrable_one_add_abs_rpow_iff.2 (by norm_num)
    have hfn_int :
        Integrable (fun y : ℝ ↦ ‖secondCounterexampleSeq n y‖ ^ (2 : ℝ) *
          (1 + |y|) ^ (2 * (-2 : ℝ))) volume :=
      ((memLp_powerWeightMeasure_iff zero_lt_two).1 (memLp_secondCounterexampleSeq n)).2
    rw [hcongr]
    calc ∫ y : ℝ, ‖secondCounterexampleSeq n y‖ ^ (2 : ℝ) * (1 + |y|) ^ (2 * (-2 : ℝ))
        ≤ ∫ y : ℝ, (1 + |y|) ^ (-2 : ℝ) := by
          refine integral_mono hfn_int hdom_int fun y ↦ ?_
          have hy0 : 0 < 1 + |y| := one_add_abs_pos y
          have hle : ‖secondCounterexampleSeq n y‖ ≤ 1 + |y| := by
            rw [secondCounterexampleSeq_apply]
            exact (norm_indicator_le_norm_self (fun t : ℝ ↦ 1 + |t|) y).trans_eq
              (Real.norm_of_nonneg hy0.le)
          calc ‖secondCounterexampleSeq n y‖ ^ (2 : ℝ) * (1 + |y|) ^ (2 * (-2 : ℝ))
              ≤ (1 + |y|) ^ (2 : ℝ) * (1 + |y|) ^ (2 * (-2 : ℝ)) :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hle zero_le_two)
                  (one_add_abs_rpow_nonneg _ y)
            _ = (1 + |y|) ^ (-2 : ℝ) := by
                rw [← Real.rpow_add hy0]
                norm_num
      _ = 2 := by
          rw [integral_one_add_abs_rpow (by norm_num : (-2 : ℝ) < -1)]
          norm_num
  exact Real.le_sqrt_of_sq_le hsq

/-- For every `n : ℕ` and every `x : ℝ`, the fiber
`y ↦ modelPowerKernel ℝ 2 x y * secondCounterexampleSeq n y` is Lebesgue integrable on `ℝ`. -/
theorem integrable_modelPowerKernel_two_mul_secondCounterexampleSeq (n : ℕ) (x : ℝ) :
    Integrable (fun y : ℝ ↦ modelPowerKernel ℝ 2 x y * secondCounterexampleSeq n y) volume := by
  let g : ℝ → ℝ := fun y ↦ ((1 + |x| + |y|) ^ (-2 : ℝ)) * (1 + |y|)
  have hg_cont : Continuous g :=
    (((continuous_const.add continuous_abs).rpow_const fun _ ↦
      Or.inl (by positivity : (1 + |x| + |(_ : ℝ)|) ≠ 0)).mul
      (continuous_const.add continuous_abs))
  have hg_ind : Integrable ((Set.Icc (0 : ℝ) n).indicator g) volume :=
    (integrable_indicator_iff measurableSet_Icc).2 hg_cont.integrableOn_Icc
  refine hg_ind.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [g]
  rw [modelPowerKernel_apply, RCLike.ofReal_real_eq_id, id_eq, secondCounterexampleSeq_apply]
  by_cases hy : y ∈ Set.Icc (0 : ℝ) n
  · simp [Set.indicator_of_mem hy]
  · simp [Set.indicator_of_notMem hy]

/-- For every `n : ℕ`, the integral image
`x ↦ ∫ y : ℝ, modelPowerKernel ℝ 2 x y * secondCounterexampleSeq n y` belongs to
`WeightedSobolevSecond ℝ 4 (-10)`. -/
theorem memLp_integral_modelPowerKernel_two_secondCounterexampleSeq (n : ℕ) :
    MemLp (fun x : ℝ ↦ ∫ y : ℝ, modelPowerKernel ℝ 2 x y * secondCounterexampleSeq n y)
      (ENNReal.ofReal 4) (powerWeightMeasure (2 * (-10))) := by
  have hf_aux :
      MemLp (secondCounterexampleSeq n) (ENNReal.ofReal 2)
        (powerWeightMeasure (2 * (-1 / 4))) := by
    rw [memLp_powerWeightMeasure_iff zero_lt_two]
    refine ⟨(measurable_secondCounterexampleSeq n).aestronglyMeasurable, ?_⟩
    let h : ℝ → ℝ := fun y ↦ (1 + |y|) ^ (2 : ℝ) * (1 + |y|) ^ (2 * (-1 / 4 : ℝ))
    have hh_cont : Continuous h :=
      (continuous_one_add_abs_rpow 2).mul (continuous_one_add_abs_rpow (2 * (-1 / 4)))
    have hh_ind : Integrable ((Set.Icc (0 : ℝ) n).indicator h) volume :=
      (integrable_indicator_iff measurableSet_Icc).2 hh_cont.integrableOn_Icc
    refine hh_ind.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [h]
    rw [secondCounterexampleSeq_apply]
    by_cases hy : y ∈ Set.Icc (0 : ℝ) n
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy,
        Real.norm_of_nonneg (one_add_abs_pos y).le]
    · simp [Set.indicator_of_notMem hy]
  let fn₀ : WeightedSobolevSecond ℝ 2 (-1 / 4) := hf_aux.toLp (secondCounterexampleSeq n)
  let gn : WeightedSobolevSecond ℝ 4 (-10) :=
    secondPowerKernelCLM (modelPowerKernel ℝ 2) (p₁ := 2) (p₂ := 4) (q₁ := 2)
      (s₁ := -1 / 4) (s₂ := -10) (κ := 2)
      (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
      (isPowerBoundedKernel_modelPowerKernel ℝ 2)
      (by norm_num : (-1 / 4 : ℝ) < 0)
      (by norm_num : max ((1 : ℝ) / 2 - 2 * (-1 / 4) / 2)
        (1 / 4 + 1 / 2 + 2 * (-10) / 4 - 2 * (-1 / 4) / 2) < 2)
      fn₀
  refine (Lp.memLp gn).ae_eq (ae_eq_powerWeightMeasure_iff.2 ?_)
  filter_upwards [coeFn_secondPowerKernelCLM (p₁ := 2) (p₂ := 4) (q₁ := 2)
    (s₁ := -1 / 4) (s₂ := -10) (κ := 2)
    (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
    (isPowerBoundedKernel_modelPowerKernel ℝ 2)
    (by norm_num : (-1 / 4 : ℝ) < 0)
    (by norm_num : max ((1 : ℝ) / 2 - 2 * (-1 / 4) / 2)
      (1 / 4 + 1 / 2 + 2 * (-10) / 4 - 2 * (-1 / 4) / 2) < 2)
    fn₀] with x hx
  rw [hx]
  refine integral_congr_ae ?_
  filter_upwards [ae_eq_powerWeightMeasure_iff.1 (MemLp.coeFn_toLp hf_aux)] with y hy
  rw [hy]

/-- Dyadic lower bound on `[0, 1]`: for every `m : ℕ` and every `x ∈ Set.Icc (0 : ℝ) 1`,
`(m : ℝ) / 8 ≤ ∫ y : ℝ, modelPowerKernel ℝ 2 x y * secondCounterexampleSeq (2 ^ m) y`. -/
theorem le_integral_modelPowerKernel_two_secondCounterexampleSeq_two_pow
    (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (m : ℝ) / 8 ≤
      ∫ y : ℝ, modelPowerKernel ℝ 2 x y * secondCounterexampleSeq (2 ^ m) y := by
  let F : ℝ → ℝ := fun y ↦ modelPowerKernel ℝ 2 x y * secondCounterexampleSeq (2 ^ m) y
  have hF_int : Integrable F volume :=
    integrable_modelPowerKernel_two_mul_secondCounterexampleSeq (2 ^ m) x
  have hF_nn : ∀ y : ℝ, 0 ≤ F y := fun y ↦ by
    dsimp only [F]
    rw [modelPowerKernel_apply, RCLike.ofReal_real_eq_id, id_eq, secondCounterexampleSeq_apply]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Set.indicator_nonneg (fun t _ ↦ (one_add_abs_pos t).le) y)
  let I : ℕ → Set ℝ := fun k ↦ Set.Ioc ((2 : ℝ) ^ k - 1) ((2 : ℝ) ^ (k + 1) - 1)
  have hI_meas : ∀ k ∈ Finset.range m, MeasurableSet (I k) := fun _ _ ↦ measurableSet_Ioc
  have hI_disj : Set.PairwiseDisjoint (↑(Finset.range m) : Set ℕ) I := by
    intro j _ k _ hjk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · refine Set.disjoint_left.2 fun y hyj hyk ↦ ?_
      have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
      linarith [hyj.2, hyk.1]
    · refine Set.disjoint_left.2 fun y hyj hyk ↦ ?_
      have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ j :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
      linarith [hyk.2, hyj.1]
  have hpiece : ∀ k ∈ Finset.range m, (1 / 8 : ℝ) ≤ ∫ y in I k, F y := by
    intro k hk
    have hk_lt : k < m := Finset.mem_range.1 hk
    have hpow_le : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ m :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hk_lt)
    let c : ℝ := (1 / 4) * ((2 : ℝ) ^ (k + 1))⁻¹
    have hIk_fin : volume (I k) < ∞ := by
      dsimp only [I]
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    have hlow : ∀ y ∈ I k, c ≤ F y := by
      intro y hy
      have hk1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hy0 : 0 ≤ y := by linarith [hy.1]
      have hy_mem : y ∈ Set.Icc (0 : ℝ) ((2 ^ m : ℕ) : ℝ) := by
        refine ⟨hy0, ?_⟩
        rw [Nat.cast_pow, Nat.cast_ofNat]
        linarith [hy.2]
      have hx_abs : |x| = x := abs_of_nonneg hx.1
      have hy_abs : |y| = y := abs_of_nonneg hy0
      have hxy_le : 1 + |x| + |y| ≤ 2 * (1 + y) := by linarith [hx.2]
      have h1y_pos : 0 < 1 + y := by linarith
      have hxy_pos : 0 < 1 + |x| + |y| := by positivity
      have hrpow1 : (2 * (1 + y)) ^ (-2 : ℝ) ≤ (1 + |x| + |y|) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hxy_pos hxy_le (by norm_num)
      have hy_upper : 1 + y ≤ (2 : ℝ) ^ (k + 1) := by linarith [hy.2]
      have hrpow2 : ((2 : ℝ) ^ (k + 1))⁻¹ ≤ (1 + y) ^ (-1 : ℝ) := by
        rw [← Real.rpow_neg_one ((2 : ℝ) ^ (k + 1))]
        exact Real.rpow_le_rpow_of_nonpos h1y_pos hy_upper (by norm_num)
      dsimp only [F, c]
      rw [modelPowerKernel_apply, RCLike.ofReal_real_eq_id, id_eq, secondCounterexampleSeq_apply,
        Set.indicator_of_mem hy_mem, hy_abs]
      calc (1 / 4 : ℝ) * ((2 : ℝ) ^ (k + 1))⁻¹
          ≤ (1 / 4) * (1 + y) ^ (-1 : ℝ) := by gcongr
        _ = ((2 : ℝ) ^ (-2 : ℝ)) * ((1 + y) ^ (-2 : ℝ) * (1 + y) ^ (1 : ℝ)) := by
            rw [← Real.rpow_add h1y_pos]
            norm_num
        _ = (2 * (1 + y)) ^ (-2 : ℝ) * (1 + y) := by
            rw [Real.mul_rpow zero_le_two h1y_pos.le, Real.rpow_one, mul_assoc]
        _ ≤ (1 + |x| + |y|) ^ (-2 : ℝ) * (1 + y) :=
            mul_le_mul_of_nonneg_right hrpow1 h1y_pos.le
        _ = (1 + |x| + y) ^ (-2 : ℝ) * (1 + y) := by rw [hy_abs]
    have hconst_int : ∫ _y in I k, c = 1 / 8 := by
      dsimp only [I, c]
      have h2k_nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
      have hlen : ((2 : ℝ) ^ (k + 1) - 1) - ((2 : ℝ) ^ k - 1) = (2 : ℝ) ^ k := by ring
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, hlen, ENNReal.toReal_ofReal h2k_nn,
        smul_eq_mul, pow_succ]
      have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp
      ring
    calc (1 / 8 : ℝ)
        = ∫ _y in I k, c := hconst_int.symm
      _ ≤ ∫ y in I k, F y :=
          setIntegral_mono_on (integrableOn_const hIk_fin.ne) hF_int.integrableOn
            measurableSet_Ioc hlow
  calc (m : ℝ) / 8
      = ∑ _k ∈ Finset.range m, (1 / 8 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
    _ ≤ ∑ k ∈ Finset.range m, ∫ y in I k, F y := Finset.sum_le_sum hpiece
    _ = ∫ y in ⋃ k ∈ Finset.range m, I k, F y :=
          (integral_biUnion_finset (Finset.range m) hI_meas hI_disj
            fun _ _ ↦ hF_int.integrableOn).symm
    _ ≤ ∫ y : ℝ, F y := setIntegral_le_integral hF_int (Filter.Eventually.of_forall hF_nn)

/-- Dyadic target-norm lower bound: for every `m : ℕ`, the `WeightedSobolevSecond ℝ 4 (-10)` norm
of `x ↦ ∫ y : ℝ, modelPowerKernel ℝ 2 x y * secondCounterexampleSeq (2 ^ m) y` is at least
`(m : ℝ) / 256`. -/
theorem le_norm_integral_secondCounterexampleSeq_two_pow (m : ℕ) :
    (m : ℝ) / 256 ≤
      ‖(memLp_integral_modelPowerKernel_two_secondCounterexampleSeq (2 ^ m)).toLp
        (fun x : ℝ ↦ ∫ y : ℝ, modelPowerKernel ℝ 2 x y * secondCounterexampleSeq (2 ^ m) y)‖ := by
  let gm : WeightedSobolevSecond ℝ 4 (-10) :=
    (memLp_integral_modelPowerKernel_two_secondCounterexampleSeq (2 ^ m)).toLp
      (fun x : ℝ ↦ ∫ y : ℝ, modelPowerKernel ℝ 2 x y * secondCounterexampleSeq (2 ^ m) y)
  let G : ℝ → ℝ := fun x ↦
    ‖∫ y : ℝ, modelPowerKernel ℝ 2 x y * secondCounterexampleSeq (2 ^ m) y‖ ^ (4 : ℝ) *
      (1 + |x|) ^ (2 * (-10 : ℝ))
  have hG_int : Integrable G volume :=
    ((memLp_powerWeightMeasure_iff (by norm_num : (0 : ℝ) < 4)).1
      (memLp_integral_modelPowerKernel_two_secondCounterexampleSeq (2 ^ m))).2
  have hG_nn : ∀ x : ℝ, 0 ≤ G x := fun x ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (one_add_abs_rpow_nonneg _ x)
  have hgm_rpow : ‖gm‖ ^ (4 : ℝ) = ∫ x : ℝ, G x := by
    rw [norm_rpow_weightedSobolevSecond_eq gm]
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_powerWeightMeasure_iff.1
      (MemLp.coeFn_toLp (memLp_integral_modelPowerKernel_two_secondCounterexampleSeq
        (2 ^ m)))] with x hx
    dsimp only [G]
    rw [hx]
  have hIcc_fin : volume (Set.Icc (0 : ℝ) 1) < ∞ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hlow : ∀ x ∈ Set.Icc (0 : ℝ) 1, ((m : ℝ) / 256) ^ (4 : ℝ) ≤ G x := by
    intro x hx
    have hdyad := le_integral_modelPowerKernel_two_secondCounterexampleSeq_two_pow m hx
    have hm8_nn : 0 ≤ (m : ℝ) / 8 := by positivity
    have hint_nn : 0 ≤ ∫ y : ℝ, modelPowerKernel ℝ 2 x y * secondCounterexampleSeq (2 ^ m) y :=
      hm8_nn.trans hdyad
    have hx_le : 1 + |x| ≤ 2 := by
      rw [abs_of_nonneg hx.1]
      linarith [hx.2]
    have hw_le : (2 : ℝ) ^ (2 * (-10 : ℝ)) ≤ (1 + |x|) ^ (2 * (-10 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (one_add_abs_pos x) hx_le (by norm_num)
    have hpow4 : ((m : ℝ) / 8) ^ (4 : ℝ) ≤
        ‖∫ y : ℝ, modelPowerKernel ℝ 2 x y * secondCounterexampleSeq (2 ^ m) y‖ ^ (4 : ℝ) := by
      rw [Real.norm_of_nonneg hint_nn]
      exact Real.rpow_le_rpow hm8_nn hdyad (by norm_num)
    dsimp only [G]
    calc ((m : ℝ) / 256) ^ (4 : ℝ)
        = (((m : ℝ) / 8) * (1 / 32)) ^ (4 : ℝ) := by ring_nf
      _ = ((m : ℝ) / 8) ^ (4 : ℝ) * (1 / 32 : ℝ) ^ (4 : ℝ) :=
          Real.mul_rpow hm8_nn (by norm_num)
      _ = ((m : ℝ) / 8) ^ (4 : ℝ) * (2 : ℝ) ^ (2 * (-10 : ℝ)) := by norm_num
      _ ≤ ‖∫ y : ℝ, modelPowerKernel ℝ 2 x y * secondCounterexampleSeq (2 ^ m) y‖ ^ (4 : ℝ) *
            (1 + |x|) ^ (2 * (-10 : ℝ)) :=
          mul_le_mul hpow4 hw_le (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
  have hpow_le : ((m : ℝ) / 256) ^ (4 : ℝ) ≤ ‖gm‖ ^ (4 : ℝ) := by
    rw [hgm_rpow]
    calc ((m : ℝ) / 256) ^ (4 : ℝ)
        = ∫ _x in Set.Icc (0 : ℝ) 1, ((m : ℝ) / 256) ^ (4 : ℝ) := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
            ENNReal.toReal_one, one_smul]
      _ ≤ ∫ x in Set.Icc (0 : ℝ) 1, G x :=
          setIntegral_mono_on (integrableOn_const hIcc_fin.ne) hG_int.integrableOn
            measurableSet_Icc hlow
      _ ≤ ∫ x : ℝ, G x := setIntegral_le_integral hG_int (Filter.Eventually.of_forall hG_nn)
  have hm256_nn : 0 ≤ (m : ℝ) / 256 := by positivity
  calc (m : ℝ) / 256
      = (((m : ℝ) / 256) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_mul hm256_nn]
        norm_num
    _ ≤ (‖gm‖ ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hm256_nn _) hpow_le (by norm_num)
    _ = ‖gm‖ := by
        rw [← Real.rpow_mul (norm_nonneg gm)]
        norm_num

/-- Norm-unboundedness counterexample to the unedited `2 * s₁ / p₂` threshold on compactly
supported integrable inputs: there is no `M ≥ 0` bounding the `WeightedSobolevSecond ℝ 4 (-10)`
norm of `x ↦ ∫ y : ℝ, modelPowerKernel ℝ 2 x y * secondCounterexampleSeq n y` by `M` times the
`WeightedSobolevSecond ℝ 2 (-2)` norm of `secondCounterexampleSeq n` uniformly in `n : ℕ`. -/
theorem not_exists_norm_bound_secondCounterexampleSeq :
    ¬ ∃ M ≥ (0 : ℝ), ∀ n : ℕ,
      ‖(memLp_integral_modelPowerKernel_two_secondCounterexampleSeq n).toLp
          (fun x : ℝ ↦ ∫ y : ℝ, modelPowerKernel ℝ 2 x y * secondCounterexampleSeq n y)‖ ≤
        M * ‖(memLp_secondCounterexampleSeq n).toLp (secondCounterexampleSeq n)‖ := by
  rintro ⟨M, hM, hbound⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (256 * (M * Real.sqrt 2))
  have hlo := le_norm_integral_secondCounterexampleSeq_two_pow m
  have hhi := (hbound (2 ^ m)).trans
    (mul_le_mul_of_nonneg_left (norm_secondCounterexampleSeq_toLp_le (2 ^ m)) hM)
  linarith

/-- Non-existence of a continuous linear extension: there is no continuous linear map
`T : WeightedSobolevSecond ℝ 2 (-2) →L[ℝ] WeightedSobolevSecond ℝ 4 (-10)` agreeing almost
everywhere with `x ↦ ∫ y : ℝ, modelPowerKernel ℝ 2 x y * secondCounterexampleSeq n y` on every
compactly supported truncation `secondCounterexampleSeq n`. -/
theorem not_exists_clm_agreeing_on_secondCounterexampleSeq :
    ¬ ∃ T : WeightedSobolevSecond ℝ 2 (-2) →L[ℝ] WeightedSobolevSecond ℝ 4 (-10),
      ∀ n : ℕ, ∀ᵐ x : ℝ,
        T ((memLp_secondCounterexampleSeq n).toLp (secondCounterexampleSeq n)) x =
          ∫ y : ℝ, modelPowerKernel ℝ 2 x y * secondCounterexampleSeq n y := by
  rintro ⟨T, hT⟩
  refine not_exists_norm_bound_secondCounterexampleSeq ⟨‖T‖, norm_nonneg T, fun n ↦ ?_⟩
  have heq :
      (memLp_integral_modelPowerKernel_two_secondCounterexampleSeq n).toLp
          (fun x : ℝ ↦ ∫ y : ℝ, modelPowerKernel ℝ 2 x y * secondCounterexampleSeq n y) =
        T ((memLp_secondCounterexampleSeq n).toLp (secondCounterexampleSeq n)) := by
    refine Lp.ext (ae_eq_powerWeightMeasure_iff.2 ?_)
    filter_upwards [ae_eq_powerWeightMeasure_iff.1
      (MemLp.coeFn_toLp (memLp_integral_modelPowerKernel_two_secondCounterexampleSeq n)),
      hT n] with x hx hTx
    exact hx.trans hTx.symm
  rw [heq]
  exact T.le_opNorm _

/-- Direct disproof of the printed Theorem 3 boundedness statement (`arXiv:2305.08214v1`,
Section 3.2, `main.tex` lines 248 and 287) with denominator `2 * s₁ / p₂` in the first branch of
the lower bound on `κ`. -/
theorem not_unedited_secondPowerKernel_bounded :
    ¬ (∀ (p₁ p₂ q₁ s₁ s₂ κ : ℝ) [Fact (1 < p₁)] [Fact (1 < p₂)],
        1 / p₁ + 1 / q₁ = 1 → s₁ < 0 →
        max (1 / q₁ - 2 * s₁ / p₂) (1 / p₂ + 1 / q₁ + 2 * s₂ / p₂ - 2 * s₁ / p₁) < κ →
        ∀ (K : ℝ → ℝ → ℝ), IsPowerEquivKernel K κ →
          ∃ T : WeightedSobolevSecond ℝ p₁ s₁ →L[ℝ] WeightedSobolevSecond ℝ p₂ s₂,
            ∀ f : WeightedSobolevSecond ℝ p₁ s₁,
              ∀ᵐ x : ℝ, T f x = ∫ y : ℝ, K x y * f y) := by
  intro h
  obtain ⟨hp₁, hp₂, hq₁, hs₁, hκ, hK⟩ := unedited_secondPowerKernel_hypotheses_witness
  obtain ⟨T, hT⟩ :=
    @h 2 4 2 (-2) (-10) 2 ⟨hp₁⟩ ⟨hp₂⟩ hq₁ hs₁ hκ (modelPowerKernel ℝ 2) hK
  refine not_exists_clm_agreeing_on_secondCounterexampleSeq ⟨T, fun n ↦ ?_⟩
  let f : WeightedSobolevSecond ℝ 2 (-2) :=
    (memLp_secondCounterexampleSeq n).toLp (secondCounterexampleSeq n)
  filter_upwards [hT f] with x hx
  rw [hx]
  refine integral_congr_ae ?_
  filter_upwards [ae_eq_powerWeightMeasure_iff.1
    (MemLp.coeFn_toLp (memLp_secondCounterexampleSeq n))] with y hy
  rw [hy]

end Papers.arxiv_2305_08214
