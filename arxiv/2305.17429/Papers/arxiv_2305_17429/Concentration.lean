/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richeek Das, Aaron Jerry Ninan, Adithya Bhaskar, Ajit Rajwade (source paper);
  The Formal Papers contributors (Lean 4 formalization)
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richeek Das, Aaron Jerry Ninan, Adithya
   Bhaskar, Ajit Rajwade, "Performance Bounds for LASSO under Multiplicative Noise: Applications
   to Pooled RT-PCR Testing", arXiv:2305.17429v2 (staged May 27, 2023 source),
   https://arxiv.org/abs/2305.17429v2, DOI: https://doi.org/10.1016/j.sigpro.2023.109233. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Papers.arxiv_2305_17429.GaussianConcentration

import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.Bernstein

/-!
# Concentration Inequalities for Multiplicative Log-Normal RT-PCR Lasso

High-probability concentration lemmas from Das–Ninan–Bhaskar–Rajwade (`arXiv:2305.17429v2`),
*Performance Bounds for LASSO under Multiplicative LogNormal Noise: Applications to Pooled RT-PCR
Testing*, `supplemental.tex` Sec. 3:

1. **Measurability helpers**: measurability of `Papers.arxiv_2305_17429.surrogateNoiseMatrix`,
   `Matrix.surrogateBernoulliGramError`, `Papers.arxiv_2305_17429.surrogateWeightMax`, and
   `Papers.arxiv_2305_17429.rtPcrSignalL1Est`.
2. **Repaired Bernstein inequalities**: two-sided tail conjunction for bounded zero-mean
   independent sums (`Papers.arxiv_2305_17429.measureReal_sum_ge_and_le_neg_of_abs_le`) and the
   Bernoulli lower-tail quantile bound
   (`Papers.arxiv_2305_17429.measureReal_sum_bernoulli_sub_quantile_le`).
3. **Intermediate cross-Gram `t_2` tail**: uniform `ℓ_∞` concentration of
   `Matrix.surrogateBernoulliGramError A q *ᵥ xStar`
   (`Papers.arxiv_2305_17429.surrogateGramError_mulVec_tail` and
   `Papers.arxiv_2305_17429.exists_surrogateGramError_mulVec_tail`).
4. **Bounds on `t_1`, `‖x^*‖_1` estimator, and `t_2`**: coordinatewise and uniform `t_1` bounds
   (`Papers.arxiv_2305_17429.rtPcrSurrogate_t1_coord_tail`,
   `Papers.arxiv_2305_17429.rtPcrSurrogate_t1_sup_xStar_tail`), Bernoulli signal-sum lower
   tail (`Papers.arxiv_2305_17429.bernoulli_sum_mul_xStar_lower_tail`), positive-response sum
   upper tail (`Papers.arxiv_2305_17429.rtPcrLinearized_sum_Ax_upper_tail`), `ℓ_1`-norm estimator
   tail (`Papers.arxiv_2305_17429.vecL1Norm_le_rtPcrSignalL1Est_tail`), and data-dependent
   `t_1` / `t_2` bounds (`Papers.arxiv_2305_17429.rtPcrSurrogate_t1_sup_est_tail`,
   `Papers.arxiv_2305_17429.rtPcrSurrogate_t2_sup_est_tail`,
   `Papers.arxiv_2305_17429.exists_rtPcrSurrogate_t2_sup_est_tail`).

## Main declarations

* `Papers.arxiv_2305_17429.measurable_surrogateNoiseMatrix`,
  `Papers.arxiv_2305_17429.measurable_surrogateBernoulliGramError`,
  `Papers.arxiv_2305_17429.measurable_surrogateWeightMax`,
  `Papers.arxiv_2305_17429.measurable_rtPcrSignalL1Est`.
* `Papers.arxiv_2305_17429.measureReal_sum_ge_and_le_neg_of_abs_le`,
  `Papers.arxiv_2305_17429.measureReal_sum_bernoulli_sub_quantile_le`.
* `Papers.arxiv_2305_17429.surrogateGramError_mulVec_tail`,
  `Papers.arxiv_2305_17429.exists_surrogateGramError_mulVec_tail`.
* `Papers.arxiv_2305_17429.rtPcrSurrogate_t1_coord_tail`,
  `Papers.arxiv_2305_17429.rtPcrSurrogate_t1_sup_xStar_tail`,
  `Papers.arxiv_2305_17429.bernoulli_sum_mul_xStar_lower_tail`,
  `Papers.arxiv_2305_17429.rtPcrLinearized_sum_Ax_upper_tail`,
  `Papers.arxiv_2305_17429.vecL1Norm_le_rtPcrSignalL1Est_tail`,
  `Papers.arxiv_2305_17429.rtPcrSurrogate_t1_sup_est_tail`,
  `Papers.arxiv_2305_17429.rtPcrSurrogate_t2_sup_est_tail`,
  `Papers.arxiv_2305_17429.exists_rtPcrSurrogate_t2_sup_est_tail`.

## Source correspondence

Corresponds to `supplemental.tex` (Sec. 3):

* `Supplemental Lemma 4`, `Supplemental Eq. (42)`:
  `Papers.arxiv_2305_17429.measureReal_sum_ge_and_le_neg_of_abs_le`,
  `Papers.arxiv_2305_17429.measureReal_sum_bernoulli_sub_quantile_le`.
* `Supplemental Lemma 1`: `Papers.arxiv_2305_17429.surrogateGramError_mulVec_tail`,
  `Papers.arxiv_2305_17429.exists_surrogateGramError_mulVec_tail`.
* `Supplemental Eq. (36)`, `Supplemental Eq. (40)`:
  `Papers.arxiv_2305_17429.rtPcrSurrogate_t1_coord_tail`,
  `Papers.arxiv_2305_17429.rtPcrSurrogate_t1_sup_xStar_tail`.
* `Supplemental Eq. (45)`, `Supplemental Eq. (49)`:
  `Papers.arxiv_2305_17429.bernoulli_sum_mul_xStar_lower_tail`,
  `Papers.arxiv_2305_17429.rtPcrLinearized_sum_Ax_upper_tail`,
  `Papers.arxiv_2305_17429.vecL1Norm_le_rtPcrSignalL1Est_tail`,
  `Papers.arxiv_2305_17429.rtPcrSurrogate_t1_sup_est_tail`.
* `Supplemental Lemma 5`, `Supplemental Eq. (50)`:
  `Papers.arxiv_2305_17429.rtPcrSurrogate_t2_sup_est_tail`,
  `Papers.arxiv_2305_17429.exists_rtPcrSurrogate_t2_sup_est_tail`.

## Formalization notes

* `Supplemental Eq. (41)` (`supplemental.tex:582`): general zero-mean bounded independent
  variables need not have equal upper and lower tail probabilities (`P(S ≥ t) = P(S ≤ -t)` fails
  for asymmetric variables such as centered `Ber(q)` with `q ≠ 1/2`); both tails satisfy the
  Bernstein upper bound separately
  (`Papers.arxiv_2305_17429.measureReal_sum_ge_and_le_neg_of_abs_le`).
* `Supplemental Eq. (38)` (`supplemental.tex:528`): non-strict `≥` on the failure event fails when
  the conditional variance vanishes; strict `<` holds unconditionally (giving `≤` on the good
  complement, used in `Papers.arxiv_2305_17429.rtPcrSurrogate_t1_sup_xStar_tail`, while
  `Papers.arxiv_2305_17429.rtPcrSurrogate_t1_coord_tail` proves `Supplemental Eq. (36)` verbatim
  from the repaired `Supplemental Eq. (35)`).
* `Supplemental Eq. (47)` (`supplemental.tex:636`): under `Supplemental Eq. (46)`
  (`nq ≥ 4 max(q, 1 - q) θ`), strict `<` holds for `xStar ≠ 0`, `σ > 0` and fails only at
  the degenerate boundary `xStar = 0` or `σ = 0`; `rtPcrLinearized_sum_Ax_upper_tail` proves the
  unconditional `≤` form without `Supplemental Eq. (46)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_17429

open MeasureTheory PaperLib ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory

universe u₁ u₂ u₃

/-! ### 1. Measurability of Surrogate Operators and Signal Estimator -/

/-- Measurability of `M ↦ surrogateNoiseMatrix M q` on `Matrix m J ℝ`. -/
theorem measurable_surrogateNoiseMatrix {m J : Type*} [Fintype m] (q : ℝ) :
    Measurable (fun M : Matrix m J ℝ ↦ surrogateNoiseMatrix M q) := by
  refine Measurable.of_eval_matrix _ fun l k ↦ ?_
  simp only [surrogateNoiseMatrix_apply]
  exact ((measurable_const.mul Matrix.measurable_apply).sub
    (Finset.measurable_sum Finset.univ fun _ _ ↦ Matrix.measurable_apply)).div_const _

/-- Measurability of `M ↦ surrogateBernoulliGramError M q` on `Matrix m J ℝ`. -/
theorem measurable_surrogateBernoulliGramError {m J : Type*} [Fintype m] (q : ℝ) :
    Measurable (fun M : Matrix m J ℝ ↦ Matrix.surrogateBernoulliGramError M q) := by
  refine Measurable.of_eval_matrix _ fun k j ↦ ?_
  simp only [Matrix.surrogateBernoulliGramError_apply]
  have hs1 : Measurable (fun M : Matrix m J ℝ ↦ ∑ i : m, (M i k - q)) :=
    Finset.measurable_sum Finset.univ fun _ _ ↦ Matrix.measurable_apply.sub measurable_const
  have hs2 : Measurable (fun M : Matrix m J ℝ ↦ ∑ l : m, (M l j - q)) :=
    Finset.measurable_sum Finset.univ fun _ _ ↦ Matrix.measurable_apply.sub measurable_const
  have hs3 : Measurable (fun M : Matrix m J ℝ ↦ ∑ i : m, (M i k - q) * (M i j - q)) :=
    Finset.measurable_sum Finset.univ fun _ _ ↦
      (Matrix.measurable_apply.sub measurable_const).mul
        (Matrix.measurable_apply.sub measurable_const)
  exact ((hs1.mul hs2).sub hs3).neg.div_const _

/-- Measurability of `M ↦ surrogateWeightMax M q` on `Matrix m J ℝ`. -/
theorem measurable_surrogateWeightMax {m J : Type*} [Fintype m] [Fintype J] [Nonempty J]
    (q : ℝ) : Measurable (fun M : Matrix m J ℝ ↦ surrogateWeightMax M q) := by
  have h_entry : ∀ ij : J × J,
      Measurable (fun M : Matrix m J ℝ ↦ ((surrogateNoiseSqMatrix M q)ᵀ * M) ij.1 ij.2) :=
    fun ij ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, surrogateNoiseSqMatrix_apply]
      refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
      exact (((Matrix.measurable_apply.comp (measurable_surrogateNoiseMatrix q)).pow_const 2).mul
        Matrix.measurable_apply)
  have h_eq : (fun M : Matrix m J ℝ ↦ surrogateWeightMax M q) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun ij : J × J ↦ fun M : Matrix m J ℝ ↦
          ((surrogateNoiseSqMatrix M q)ᵀ * M) ij.1 ij.2) := by
    ext M; simp [surrogateWeightMax_def]
  rw [h_eq]
  exact Finset.measurable_sup' Finset.univ_nonempty fun ij _ ↦ h_entry ij

/-- Measurability of `y ↦ rtPcrSignalL1Est y q κ θ` on `m → ℝ`. -/
theorem measurable_rtPcrSignalL1Est {m : Type*} [Fintype m] (q κ θ : ℝ) :
    Measurable (fun y : m → ℝ ↦ rtPcrSignalL1Est y q κ θ) := by
  have h_eq : (fun y : m → ℝ ↦ rtPcrSignalL1Est y q κ θ) =
      fun y ↦ (∑ i : m, y i + Real.sqrt (∑ i : m, y i ^ 2) *
        (κ * Real.sqrt (2 * θ) /
          (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ)))) /
        ((Fintype.card m : ℝ) * q - bernoulliQuantileSlack (Fintype.card m) q θ) := by
    ext y; exact rtPcrSignalL1Est_def y q κ θ
  rw [h_eq]
  exact ((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).add
    (((Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).pow_const 2).sqrt).mul measurable_const)).div_const _

/-! ### 2. Repaired Bernstein Inequalities -/

section BernsteinInequalities

/-- Repaired two-sided Bernstein tail bounds for independent zero-mean bounded random variables:
both `P(t ≤ ∑ i, X i)` and `P(∑ i, X i ≤ -t)` are bounded by
`exp (-t ^ 2 / (2 * (∑ i, E[X i ^ 2] + M * t / 3)))` for `0 ≤ t`. -/
theorem measureReal_sum_ge_and_le_neg_of_abs_le {Ω m : Type*} [MeasurableSpace Ω] [Fintype m]
    {μ : Measure Ω} {X : m → Ω → ℝ} (h_indep : iIndepFun X μ)
    (hX : ∀ i : m, AEMeasurable (X i) μ) (hmean : ∀ i : m, ∫ ω, X i ω ∂μ = 0) {M t : ℝ}
    (hb : ∀ i : m, ∀ᵐ ω ∂μ, |X i ω| ≤ M) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i : m, X i ω} ≤
        Real.exp (-t ^ 2 / (2 * ((∑ i : m, ∫ ω, X i ω ^ 2 ∂μ) + M * t / 3))) ∧
      μ.real {ω | ∑ i : m, X i ω ≤ -t} ≤
        Real.exp (-t ^ 2 / (2 * ((∑ i : m, ∫ ω, X i ω ^ 2 ∂μ) + M * t / 3))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hL2 : ∀ i ∈ (Finset.univ : Finset m), MemLp (X i) 2 μ := fun i _ ↦
    MemLp.of_bound (hX i).aestronglyMeasurable M (by simpa using hb i)
  have hup : ∀ i ∈ (Finset.univ : Finset m), ∀ᵐ ω ∂μ, X i ω ≤ M := fun i _ ↦
    (hb i).mono fun _ hω ↦ (le_abs_self _).trans hω
  have hupper := h_indep.measureReal_sum_ge_le_of_ae_le hL2 (fun i _ ↦ hmean i) hup ht
  have hneg_indep : iIndepFun (fun i ω ↦ -X i ω) μ :=
    h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
  have hlow := hneg_indep.measureReal_sum_ge_le_of_ae_le (s := Finset.univ) (b := M)
    (fun i _ ↦ (hL2 i (Finset.mem_univ i)).neg)
    (fun i _ ↦ by simpa [integral_neg] using hmean i)
    (fun i _ ↦ (hb i).mono fun _ hω ↦ (neg_le_abs _).trans hω) ht
  have hset : {ω | ∑ i : m, X i ω ≤ -t} = {ω | t ≤ ∑ i : m, -X i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib]
    constructor <;> intro h <;> linarith
  simp only [neg_sq] at hlow
  exact ⟨hupper, hset ▸ hlow⟩

/-- Bernoulli lower-tail quantile bound using `bernoulliQuantileSlack`:
`P(∑ i, X i ≤ |m| * q - bernoulliQuantileSlack |m| q θ) ≤ exp (-θ)` for `0 < q < 1` and `0 ≤ θ`.
-/
theorem measureReal_sum_bernoulli_sub_quantile_le {Ω m : Type*} [MeasurableSpace Ω] [Fintype m]
    {μ : Measure Ω} {X : m → Ω → ℝ} {q : unitInterval} (hq0 : (0 : ℝ) < q) (hq1 : (q : ℝ) < 1)
    (h_indep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, q) μ) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    μ.real {ω | ∑ i : m, X i ω ≤ (Fintype.card m : ℝ) * (q : ℝ) -
        bernoulliQuantileSlack (Fintype.card m) (q : ℝ) θ} ≤
      Real.exp (-θ) := by
  rcases isEmpty_or_nonempty m with hm_empty | hm_ne
  · rcases hθ.eq_or_lt with rfl | hθ_pos
    · have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
      exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)
    · have hm_pos : (0 : ℝ) < max (q : ℝ) (1 - (q : ℝ)) := by
        linarith [le_max_left (q : ℝ) (1 - (q : ℝ)), le_max_right (q : ℝ) (1 - (q : ℝ))]
      have hset : {ω | ∑ i : m, X i ω ≤ (Fintype.card m : ℝ) * (q : ℝ) -
            bernoulliQuantileSlack (Fintype.card m) (q : ℝ) θ} = ∅ := by
        ext ω
        simp only [Finset.univ_eq_empty, Finset.sum_empty, Fintype.card_eq_zero, Nat.cast_zero,
          zero_mul, zero_sub, bernoulliQuantileSlack_def, mul_zero, Real.sqrt_zero, zero_add,
          Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact neg_lt_zero.mpr (div_pos (mul_pos hm_pos hθ_pos) (by norm_num))
      rw [hset, measureReal_empty]
      exact (Real.exp_pos _).le
  · rw [bernoulliQuantileSlack_def]
    exact measureReal_sum_bernoulli_le_of_quantile hq0 hq1 h_indep hX hθ

end BernsteinInequalities

/-! ### 3. Intermediate Cross-Gram `t_2` Tail -/

section CrossGramUpperTail

private lemma aemeasurable_matrix_of {Ω m J : Type*} [MeasurableSpace Ω] [Finite m] [Finite J]
    {μ : Measure Ω} {A : m → J → Ω → ℝ} (hA : ∀ i j, AEMeasurable (A i j) μ) :
    AEMeasurable (fun ω ↦ Matrix.of fun i j ↦ A i j ω) μ := by
  classical
  let A' : m → J → Ω → ℝ := fun i j ↦ (hA i j).mk (A i j)
  have hmeas : Measurable (fun ω ↦ Matrix.of fun i j ↦ A' i j ω) :=
    Measurable.of_eval_matrix _ fun i j ↦ (hA i j).measurable_mk
  have hae : (fun ω ↦ Matrix.of fun i j ↦ A' i j ω) =ᵐ[μ] (fun ω ↦ Matrix.of fun i j ↦ A i j ω) :=
    (ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ (hA i j).ae_eq_mk.symm).mono fun ω hω ↦ by
      ext i j; exact hω i j
  exact hmeas.aemeasurable.congr hae

/-- Intermediate cross-Gram `t_2` tail bound: for `2 ≤ |m|`, `1 < θ`, `0 < q < 1`,
`[Nonempty J]`, and `12 ≤ c₂`, `1 - 5 * |J|^2 * exp (-θ) <`
`P(∀ k, |(surrogateBernoulliGramError A q *ᵥ xStar) k| ≤ c₂ (...) ‖xStar‖₁)`. -/
theorem surrogateGramError_mulVec_tail {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m] [Fintype J]
    [Nonempty J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {q : unitInterval} (hq0 : (0 : ℝ) < q)
    (hq1 : (q : ℝ) < 1) (hm : 2 ≤ Fintype.card m) {θ : ℝ} (hθ : 1 < θ)
    (hA_indep : iIndepFun (Function.uncurry A) μ)
    (hA_law : ∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ) (xStar : J → ℝ) {c₂ : ℝ}
    (hc₂ : 12 ≤ c₂) :
    let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i l ↦ A i l ω
    1 - 5 * (Fintype.card J : ℝ) ^ 2 * Real.exp (-θ) <
      μ.real {ω | ∀ k : J,
        |(Matrix.surrogateBernoulliGramError (Aω ω) (q : ℝ) *ᵥ xStar) k| ≤
          c₂ * (θ / (Fintype.card m : ℝ) +
            max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) * θ ^ 2 /
              ((Fintype.card m : ℝ) ^ 2 * (q : ℝ) * (1 - (q : ℝ)))) *
            Matrix.vecL1Norm xStar} := by
  classical
  intro Aω
  have : IsProbabilityMeasure μ := hA_indep.isProbabilityMeasure
  let n : ℝ := (Fintype.card m : ℝ)
  let Mq2 : ℝ := max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2)
  let coef : ℝ := θ / n + Mq2 * θ ^ 2 / (n ^ 2 * (q : ℝ) * (1 - (q : ℝ)))
  have hcoef_nn : 0 ≤ coef := by
    have hq1' : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
    have hθ0 : 0 ≤ θ := zero_le_one.trans hθ.le
    have hMq2_nn : 0 ≤ Mq2 := le_max_of_le_left (sq_nonneg _)
    positivity
  let Fail : Set Ω := {ω | ∃ k : J,
    c₂ * coef * Matrix.vecL1Norm xStar <
      |(Matrix.surrogateBernoulliGramError (Aω ω) (q : ℝ) *ᵥ xStar) k|}
  let Bad : Set Ω := {ω | ∃ k j : J,
    12 * coef < |Matrix.surrogateBernoulliGramError (Aω ω) (q : ℝ) k j|}
  have hsub : Fail ⊆ Bad := by
    rintro ω ⟨k, hk⟩
    by_contra hnot
    simp only [Bad, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    have hbound := Matrix.abs_surrogateBernoulliGramError_mulVec_le (Aω ω) (q : ℝ) xStar hnot k
    have hle : 12 * coef * Matrix.vecL1Norm xStar ≤ c₂ * coef * Matrix.vecL1Norm xStar :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₂ hcoef_nn)
        (Matrix.vecL1Norm_nonneg xStar)
    linarith
  have hA_ae : AEMeasurable Aω μ := aemeasurable_matrix_of fun i j ↦ (hA_law i j).aemeasurable
  have hFail_meas : NullMeasurableSet Fail μ := by
    have hset : Fail = ⋃ k : J, {ω | c₂ * coef * Matrix.vecL1Norm xStar <
        |(Matrix.surrogateBernoulliGramError (Aω ω) (q : ℝ) *ᵥ xStar) k|} := by
      ext ω; simp [Fail]
    rw [hset]
    refine NullMeasurableSet.iUnion fun k ↦ ?_
    have hmeas_k : Measurable (fun M : Matrix m J ℝ ↦
        |(Matrix.surrogateBernoulliGramError M (q : ℝ) *ᵥ xStar) k|) := by
      refine continuous_abs.measurable.comp ?_
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        (Matrix.measurable_apply.comp (measurable_surrogateBernoulliGramError (q : ℝ))).mul
          measurable_const
    exact (hmeas_k.comp_aemeasurable hA_ae).nullMeasurable measurableSet_Ioi
  have hFail_le : μ.real Fail ≤ 4 * (Fintype.card J : ℝ) ^ 2 * Real.exp (-θ) :=
    (measureReal_mono hsub).trans (bernoulli_surrogateGramError_tail hq0 hq1 hm hθ hA_indep hA_law)
  have hJ_pos : (0 : ℝ) < (Fintype.card J : ℝ) ^ 2 := by
    have : 0 < Fintype.card J := Fintype.card_pos
    positivity
  have hstrict : 4 * (Fintype.card J : ℝ) ^ 2 * Real.exp (-θ) <
      5 * (Fintype.card J : ℝ) ^ 2 * Real.exp (-θ) := by
    have hexp : 0 < Real.exp (-θ) := Real.exp_pos _
    nlinarith
  have hcompl : {ω | ∀ k : J, |(Matrix.surrogateBernoulliGramError (Aω ω) (q : ℝ) *ᵥ xStar) k| ≤
      c₂ * coef * Matrix.vecL1Norm xStar} = Failᶜ := by
    ext ω; simp [Fail]
  rw [hcompl, probReal_compl_eq_one_sub₀ hFail_meas]
  linarith

/-- Existential form of the intermediate cross-Gram `t₂` tail bound: there exist universal positive
constants `c₁, c₂` (with `c₂ = 126`) working for all `n ≥ 2` (and hence `n ≥ 20`), `1 < θ`,
`0 < q < 1`, `[Nonempty J]`. -/
theorem exists_surrogateGramError_mulVec_tail :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), c₂ = 126 ∧
      ∀ {Ω : Type u₁} {m : Type u₂} {J : Type u₃} [MeasurableSpace Ω] [Fintype m] [Fintype J]
        [Nonempty J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {q : unitInterval},
        (0 : ℝ) < q → (q : ℝ) < 1 → 2 ≤ Fintype.card m → ∀ {θ : ℝ}, 1 < θ →
        iIndepFun (Function.uncurry A) μ →
        (∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ) →
        ∀ xStar : J → ℝ,
        1 - c₁ * (Fintype.card J : ℝ) ^ 2 * Real.exp (-θ) <
          μ.real {ω | ∀ k : J,
            |(Matrix.surrogateBernoulliGramError (Matrix.of fun i l ↦ A i l ω) (q : ℝ) *ᵥ
              xStar) k| ≤
              c₂ * (θ / (Fintype.card m : ℝ) +
                max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) * θ ^ 2 /
                  ((Fintype.card m : ℝ) ^ 2 * (q : ℝ) * (1 - (q : ℝ)))) *
                Matrix.vecL1Norm xStar} :=
  ⟨5, by norm_num, 126, by norm_num, rfl,
    fun {_ _ _} _ _ _ _ {_ _ _} hq0 hq1 hm {θ} hθ hA_indep hA_law xStar ↦
      surrogateGramError_mulVec_tail hq0 hq1 hm hθ hA_indep hA_law xStar (by norm_num)⟩

end CrossGramUpperTail

/-! ### 4. Bounds on `t₁`, `‖x^*‖₁` Estimator, and `t₂` -/

section SurrogateTailBounds

private lemma nullMeasurableSet_rtPcrSignalL1Est_good {Ω m J : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype J] {μ : Measure Ω} {yω : Ω → m → ℝ}
    (hy_ae : AEMeasurable yω μ) (xStar : J → ℝ) (q κ θ : ℝ) :
    NullMeasurableSet {ω | Matrix.vecL1Norm xStar ≤ rtPcrSignalL1Est (yω ω) q κ θ ∧
      (∀ i : m, 0 ≤ yω ω i) ∧ (xStar ≠ 0 → 0 < rtPcrSignalL1Est (yω ω) q κ θ)} μ := by
  have hL1_meas : AEMeasurable (fun ω ↦ rtPcrSignalL1Est (yω ω) q κ θ) μ :=
    (measurable_rtPcrSignalL1Est q κ θ).comp_aemeasurable hy_ae
  have h1 : NullMeasurableSet {ω | Matrix.vecL1Norm xStar ≤ rtPcrSignalL1Est (yω ω) q κ θ} μ :=
    nullMeasurableSet_le aemeasurable_const hL1_meas
  have h2 : NullMeasurableSet {ω | ∀ i : m, 0 ≤ yω ω i} μ := by
    have hset : {ω | ∀ i : m, 0 ≤ yω ω i} = ⋂ i : m, {ω | 0 ≤ yω ω i} := by ext ω; simp
    rw [hset]
    exact NullMeasurableSet.iInter fun i ↦ nullMeasurableSet_le aemeasurable_const
      ((measurable_pi_apply i).comp_aemeasurable hy_ae)
  have h3 : NullMeasurableSet {ω | xStar ≠ 0 → 0 < rtPcrSignalL1Est (yω ω) q κ θ} μ := by
    by_cases hx0 : xStar = 0
    · simp [hx0]
    · simp only [ne_eq, hx0, not_false_eq_true, forall_true_left]
      exact nullMeasurableSet_lt aemeasurable_const hL1_meas
  have heq : {ω | Matrix.vecL1Norm xStar ≤ rtPcrSignalL1Est (yω ω) q κ θ ∧
      (∀ i : m, 0 ≤ yω ω i) ∧ (xStar ≠ 0 → 0 < rtPcrSignalL1Est (yω ω) q κ θ)} =
      {ω | Matrix.vecL1Norm xStar ≤ rtPcrSignalL1Est (yω ω) q κ θ} ∩
        ({ω | ∀ i : m, 0 ≤ yω ω i} ∩
          {ω | xStar ≠ 0 → 0 < rtPcrSignalL1Est (yω ω) q κ θ}) := by
    ext ω; simp
  rw [heq]
  exact h1.inter (h2.inter h3)

private lemma aemeasurable_abs_surrogateNoiseMatrix_mulVec {Ω m J : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype J] {μ : Measure Ω} {Aω : Ω → Matrix m J ℝ} {yω : Ω → m → ℝ}
    (hA_ae : AEMeasurable Aω μ) (hy_ae : AEMeasurable yω μ) (xStar : J → ℝ) (q : ℝ) (k : J) :
    AEMeasurable (fun ω ↦
      |((surrogateNoiseMatrix (Aω ω) q)ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k|) μ := by
  refine continuous_abs.measurable.comp_aemeasurable ?_
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.sub_apply]
  refine Finset.aemeasurable_fun_sum (Finset.univ : Finset m) fun l _ ↦ ?_
  have hR : AEMeasurable (fun ω ↦ surrogateNoiseMatrix (Aω ω) q l k) μ :=
    ((Matrix.measurable_apply (i := l) (j := k)).comp
      (measurable_surrogateNoiseMatrix q)).comp_aemeasurable hA_ae
  have hAx : AEMeasurable (fun ω ↦ (Aω ω *ᵥ xStar) l) μ := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.aemeasurable_fun_sum (Finset.univ : Finset J) fun j _ ↦
      (Matrix.measurable_apply.comp_aemeasurable hA_ae).mul_const _
  exact hR.mul (((measurable_pi_apply l).comp_aemeasurable hy_ae).sub hAx)

private lemma aemeasurable_rtPcrLinearizedObs {Ω m J : Type*} [MeasurableSpace Ω] [Finite m]
    [Fintype J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ} {σ : ℝ} (xStar : J → ℝ)
    (qA : ℝ) (hA_ae : AEMeasurable (fun ω ↦ Matrix.of fun i j ↦ A i j ω) μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    AEMeasurable (fun ω ↦
      rtPcrLinearizedObs (Matrix.of fun i j ↦ A i j ω) xStar qA (fun i ↦ w i ω)) μ :=
  (measurable_rtPcrLinearizedObs_prod xStar qA).comp_aemeasurable
    (hA_ae.prodMk (aemeasurable_pi_iff.mpr fun i ↦ (hw_law i).aemeasurable))

/-- Coordinatewise and uniform high-probability bounds for
`t_{1,k} = (surrogateNoiseMatrix A q)ᵀ *ᵥ (y - A *ᵥ xStar)`: each coordinate holds with
probability `≥ 1 - 3 * exp (-θ)`, and all coordinates simultaneously hold with probability
`≥ 1 - 3 * |J| * exp (-θ)`. -/
theorem rtPcrSurrogate_t1_coord_tail {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m] [Fintype J]
    {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ} (xStar : J → ℝ) {q : unitInterval}
    {qA σ θ : ℝ} (hqA : 0 < qA) (hσ : 0 ≤ σ) (hθ : 0 ≤ θ)
    (hA3 : σ * Real.log (1 + qA) * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ) < 1)
    (h_indep : iIndepFun (Sum.elim (Function.uncurry A) w) μ)
    (hA_meas : ∀ i j, AEMeasurable (A i j) μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let yω : Ω → m → ℝ := fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)
    let κ : ℝ := σ * Real.log (1 + qA)
    (∀ k : J, 1 - 3 * Real.exp (-θ) ≤
      μ.real {ω | |((surrogateNoiseMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k| ≤
        Real.sqrt (∑ l : m, surrogateNoiseSqMatrix (Aω ω) (q : ℝ) l k * yω ω l ^ 2) *
          (κ * Real.sqrt (2 * θ) /
            (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ)))}) ∧
    1 - 3 * (Fintype.card J : ℝ) * Real.exp (-θ) ≤
      μ.real {ω | ∀ k : J,
        |((surrogateNoiseMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k| ≤
          Real.sqrt (∑ l : m, surrogateNoiseSqMatrix (Aω ω) (q : ℝ) l k * yω ω l ^ 2) *
            (κ * Real.sqrt (2 * θ) /
              (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ)))} := by
  intro Aω yω κ
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let cτ : ℝ := κ * Real.sqrt (2 * θ) /
    (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ))
  let r : J → Matrix m J ℝ → m → ℝ := fun k M l ↦ surrogateNoiseMatrix M (q : ℝ) l k
  have hr_meas : ∀ k : J, Measurable (r k) := fun k ↦ by
    refine measurable_pi_iff.mpr fun l ↦ ?_
    exact (Matrix.measurable_apply (i := l) (j := k)).comp
      (measurable_surrogateNoiseMatrix (q : ℝ))
  let Fail : J → Set Ω := fun k ↦
    {ω | Real.sqrt (∑ l : m, surrogateNoiseSqMatrix (Aω ω) (q : ℝ) l k * yω ω l ^ 2) *
        cτ <
      |((surrogateNoiseMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k|}
  have hA_ae : AEMeasurable Aω μ := aemeasurable_matrix_of hA_meas
  have hy_ae : AEMeasurable yω μ := aemeasurable_rtPcrLinearizedObs xStar qA hA_ae hw_law
  have hFail_meas : ∀ k : J, NullMeasurableSet (Fail k) μ := fun k ↦ by
    have hm1 : AEMeasurable (fun ω ↦
        Real.sqrt (∑ l : m, surrogateNoiseSqMatrix (Aω ω) (q : ℝ) l k * yω ω l ^ 2) *
          cτ) μ := by
      refine AEMeasurable.mul (AEMeasurable.sqrt ?_) aemeasurable_const
      refine Finset.aemeasurable_fun_sum (Finset.univ : Finset m) fun l _ ↦ ?_
      simp only [surrogateNoiseSqMatrix_apply]
      have hR : AEMeasurable (fun ω ↦ surrogateNoiseMatrix (Aω ω) (q : ℝ) l k) μ :=
        ((measurable_pi_apply l).comp (hr_meas k)).comp_aemeasurable hA_ae
      exact (hR.pow_const 2).mul (((measurable_pi_apply l).comp_aemeasurable hy_ae).pow_const 2)
    have hm2 : AEMeasurable (fun ω ↦
        |((surrogateNoiseMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k|) μ :=
      aemeasurable_abs_surrogateNoiseMatrix_mulVec hA_ae hy_ae xStar (q : ℝ) k
    exact nullMeasurableSet_lt hm1 hm2
  have hFail_le : ∀ k : J, μ.real (Fail k) ≤ 3 * Real.exp (-θ) := fun k ↦ by
    have htail := rtPcrLinearized_ryax_abs_tail (r k) (hr_meas k) xStar hqA hσ hθ hA3
      h_indep hA_meas hw_law
    have hFeq : Fail k = {ω | Real.sqrt (∑ i : m, r k (Aω ω) i ^ 2 * yω ω i ^ 2) *
        (κ * Real.sqrt (2 * θ) /
          (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ))) <
        |dotProduct (r k (Aω ω)) (yω ω - Aω ω *ᵥ xStar)|} := by
      ext ω
      simp only [Fail, r, cτ, surrogateNoiseSqMatrix_apply, Matrix.mulVec,
        Matrix.transpose_apply, dotProduct, Pi.sub_apply]
    rwa [hFeq]
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hcompl : {ω | |((surrogateNoiseMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ
        (yω ω - Aω ω *ᵥ xStar)) k| ≤
        Real.sqrt (∑ l : m, surrogateNoiseSqMatrix (Aω ω) (q : ℝ) l k * yω ω l ^ 2) *
          cτ} = (Fail k)ᶜ := by
      ext ω; simp [Fail]
    rw [hcompl, probReal_compl_eq_one_sub₀ (hFail_meas k)]
    linarith [hFail_le k]
  · have hcompl : {ω | ∀ k : J, |((surrogateNoiseMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ
        (yω ω - Aω ω *ᵥ xStar)) k| ≤
        Real.sqrt (∑ l : m, surrogateNoiseSqMatrix (Aω ω) (q : ℝ) l k * yω ω l ^ 2) *
          cτ} = (⋃ k : J, Fail k)ᶜ := by
      ext ω; simp [Fail]
    rw [hcompl, probReal_compl_eq_one_sub₀ (NullMeasurableSet.iUnion hFail_meas)]
    have hunion : μ.real (⋃ k : J, Fail k) ≤ 3 * (Fintype.card J : ℝ) * Real.exp (-θ) :=
      calc μ.real (⋃ k : J, Fail k)
          ≤ ∑ k : J, μ.real (Fail k) := measureReal_iUnion_fintype_le Fail
        _ ≤ ∑ _k : J, 3 * Real.exp (-θ) := Finset.sum_le_sum fun k _ ↦ hFail_le k
        _ = 3 * (Fintype.card J : ℝ) * Real.exp (-θ) := by simp; ring
    linarith

/-- Uniform `t₁` bound in terms of `‖x^*‖₁` and `W`: with probability `≥ 1 - 2 * |J| * exp (-θ)`,
every coordinate `k : J` satisfies `|t_{1,k}| ≤ κ * √(2 * θ * ‖x^*‖₁^2 * W)`. -/
theorem rtPcrSurrogate_t1_sup_xStar_tail {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] [Nonempty J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ}
    (xStar : J → ℝ) {q : unitInterval} {qA σ θ : ℝ} (hqA : 0 < qA) (hσ : 0 ≤ σ) (hθ : 0 ≤ θ)
    (h_indep : iIndepFun (Sum.elim (Function.uncurry A) w) μ)
    (hA_law : ∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let yω : Ω → m → ℝ := fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)
    let κ : ℝ := σ * Real.log (1 + qA)
    1 - 2 * (Fintype.card J : ℝ) * Real.exp (-θ) ≤
      μ.real {ω | ∀ k : J,
        |((surrogateNoiseMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k| ≤
          κ * Real.sqrt (2 * θ * Matrix.vecL1Norm xStar ^ 2 *
            surrogateWeightMax (Aω ω) (q : ℝ))} := by
  intro Aω yω κ
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hκ : 0 ≤ κ := mul_nonneg hσ (Real.log_nonneg (by linarith))
  have hA_meas : ∀ i j, AEMeasurable (A i j) μ := fun i j ↦ (hA_law i j).aemeasurable
  have hA_ae : AEMeasurable Aω μ := aemeasurable_matrix_of hA_meas
  have hy_ae : AEMeasurable yω μ := aemeasurable_rtPcrLinearizedObs xStar qA hA_ae hw_law
  have hA01 : ∀ᵐ ω ∂μ, ∀ i j, Aω ω i j = 0 ∨ Aω ω i j = 1 :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      ae_eq_zero_or_one_of_hasLaw_bernoulliMeasure (hA_law i j)
  let r : J → Matrix m J ℝ → m → ℝ := fun k M l ↦ surrogateNoiseMatrix M (q : ℝ) l k
  have hr_meas : ∀ k : J, Measurable (r k) := fun k ↦ by
    refine measurable_pi_iff.mpr fun l ↦ ?_
    exact (Matrix.measurable_apply (i := l) (j := k)).comp
      (measurable_surrogateNoiseMatrix (q : ℝ))
  let Fail : J → Set Ω := fun k ↦
    {ω | κ * Real.sqrt (2 * θ * Matrix.vecL1Norm xStar ^ 2 *
        surrogateWeightMax (Aω ω) (q : ℝ)) <
      |((surrogateNoiseMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k|}
  let RawFail : J → Set Ω := fun k ↦
    {ω | κ * Real.sqrt (2 * θ * ∑ l : m,
        r k (Aω ω) l ^ 2 * (Aω ω *ᵥ xStar) l ^ 2) <
      |dotProduct (r k (Aω ω)) (yω ω - Aω ω *ᵥ xStar)|}
  have hFail_meas : ∀ k : J, NullMeasurableSet (Fail k) μ := fun k ↦ by
    have hm1 : AEMeasurable (fun ω ↦ κ * Real.sqrt (2 * θ * Matrix.vecL1Norm xStar ^ 2 *
        surrogateWeightMax (Aω ω) (q : ℝ))) μ :=
      aemeasurable_const.mul (AEMeasurable.sqrt (aemeasurable_const.mul
        ((measurable_surrogateWeightMax (q : ℝ)).comp_aemeasurable hA_ae)))
    have hm2 : AEMeasurable (fun ω ↦
        |((surrogateNoiseMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k|) μ :=
      aemeasurable_abs_surrogateNoiseMatrix_mulVec hA_ae hy_ae xStar (q : ℝ) k
    exact nullMeasurableSet_lt hm1 hm2
  have hFail_le : ∀ k : J, μ.real (Fail k) ≤ 2 * Real.exp (-θ) := fun k ↦ by
    have hae_sub : Fail k ≤ᵐ[μ] RawFail k := by
      filter_upwards [hA01] with ω hω hfail
      have hquad := dotProduct_surrogateNoiseSqMatrix_col_mulVec_sq_le hω (q : ℝ) xStar k
      have hquad' : ∑ l : m, r k (Aω ω) l ^ 2 * (Aω ω *ᵥ xStar) l ^ 2 ≤
          Matrix.vecL1Norm xStar ^ 2 * surrogateWeightMax (Aω ω) (q : ℝ) := by
        simpa only [r, surrogateNoiseSqMatrix_apply, mul_comm (Matrix.vecL1Norm xStar ^ 2)]
          using hquad
      have hrad : 2 * θ * ∑ l : m, r k (Aω ω) l ^ 2 * (Aω ω *ᵥ xStar) l ^ 2 ≤
          2 * θ * Matrix.vecL1Norm xStar ^ 2 * surrogateWeightMax (Aω ω) (q : ℝ) := by
        rw [mul_assoc (2 * θ)]
        exact mul_le_mul_of_nonneg_left hquad' (by positivity)
      have hle : κ * Real.sqrt (2 * θ * ∑ l : m, r k (Aω ω) l ^ 2 * (Aω ω *ᵥ xStar) l ^ 2) ≤
          κ * Real.sqrt (2 * θ * Matrix.vecL1Norm xStar ^ 2 *
            surrogateWeightMax (Aω ω) (q : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) hκ
      have hdot_eq : dotProduct (r k (Aω ω)) (yω ω - Aω ω *ᵥ xStar) =
          ((surrogateNoiseMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k := rfl
      simp only [RawFail, Set.mem_ofPred_eq, hdot_eq]
      exact hle.trans_lt hfail
    have hmono : μ (Fail k) ≤ μ (RawFail k) := measure_mono_ae hae_sub
    have hreal_mono : μ.real (Fail k) ≤ μ.real (RawFail k) :=
      ENNReal.toReal_mono (measure_ne_top μ _) hmono
    exact hreal_mono.trans
      (rtPcrLinearized_dotProduct_abs_tail (r k) (hr_meas k) xStar hqA hσ hθ h_indep hA_meas hw_law)
  have hcompl : {ω | ∀ k : J, |((surrogateNoiseMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ
      (yω ω - Aω ω *ᵥ xStar)) k| ≤
      κ * Real.sqrt (2 * θ * Matrix.vecL1Norm xStar ^ 2 *
        surrogateWeightMax (Aω ω) (q : ℝ))} = (⋃ k : J, Fail k)ᶜ := by
    ext ω; simp [Fail]
  rw [hcompl, probReal_compl_eq_one_sub₀ (NullMeasurableSet.iUnion hFail_meas)]
  have hunion : μ.real (⋃ k : J, Fail k) ≤ 2 * (Fintype.card J : ℝ) * Real.exp (-θ) :=
    calc μ.real (⋃ k : J, Fail k)
        ≤ ∑ k : J, μ.real (Fail k) := measureReal_iUnion_fintype_le Fail
      _ ≤ ∑ _k : J, 2 * Real.exp (-θ) := Finset.sum_le_sum fun k _ ↦ hFail_le k
      _ = 2 * (Fintype.card J : ℝ) * Real.exp (-θ) := by simp; ring
  linarith

/-- Lower tail for the unweighted signal projection sum `∑ i, (A *ᵥ xStar) i`: when
`∀ k, 0 ≤ xStar k`, `0 < q < 1`, and `0 ≤ θ`, `1 - |J| * exp (-θ) ≤`
`P((|m| * q - bernoulliQuantileSlack |m| q θ) * ‖xStar‖₁ ≤ ∑ i, (A *ᵥ xStar) i)`. -/
theorem bernoulli_sum_mul_xStar_lower_tail {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {xStar : J → ℝ} (hxStar : ∀ k : J, 0 ≤ xStar k)
    {q : unitInterval} (hq0 : (0 : ℝ) < q) (hq1 : (q : ℝ) < 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (hA_indep : iIndepFun (Function.uncurry A) μ)
    (hA_law : ∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ) :
    let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    1 - (Fintype.card J : ℝ) * Real.exp (-θ) ≤
      μ.real {ω | ((Fintype.card m : ℝ) * (q : ℝ) -
          bernoulliQuantileSlack (Fintype.card m) (q : ℝ) θ) * Matrix.vecL1Norm xStar ≤
        ∑ i : m, (Aω ω *ᵥ xStar) i} := by
  intro Aω
  have : IsProbabilityMeasure μ := hA_indep.isProbabilityMeasure
  let C : ℝ := bernoulliQuantileSlack (Fintype.card m) (q : ℝ) θ
  let B : J → Set Ω := fun k ↦ {ω | ∑ i : m, A i k ω < (Fintype.card m : ℝ) * (q : ℝ) - C}
  have hB_meas : ∀ k : J, NullMeasurableSet (B k) μ := fun k ↦
    nullMeasurableSet_lt
      (Finset.aemeasurable_fun_sum (Finset.univ : Finset m) fun i _ ↦ (hA_law i k).aemeasurable)
      aemeasurable_const
  have hB_le : ∀ k : J, μ.real (B k) ≤ Real.exp (-θ) := fun k ↦ by
    have hsub : B k ⊆ {ω | ∑ i : m, A i k ω ≤ (Fintype.card m : ℝ) * (q : ℝ) - C} :=
      fun _ (hω : _ < _) ↦ hω.le
    exact (measureReal_mono hsub).trans (measureReal_sum_bernoulli_sub_quantile_le hq0 hq1
      (iIndepFun_col_of_entrywise hA_indep k) (fun i ↦ hA_law i k) hθ)
  have hsub : (⋃ k : J, B k)ᶜ ⊆ {ω | ((Fintype.card m : ℝ) * (q : ℝ) - C) *
      Matrix.vecL1Norm xStar ≤ ∑ i : m, (Aω ω *ᵥ xStar) i} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, B, Set.mem_ofPred_eq, not_lt] at hω
    calc ((Fintype.card m : ℝ) * (q : ℝ) - C) * Matrix.vecL1Norm xStar
        = ∑ k : J, ((Fintype.card m : ℝ) * (q : ℝ) - C) * xStar k := by
          rw [Matrix.vecL1Norm_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [abs_of_nonneg (hxStar k)]
      _ ≤ ∑ k : J, (∑ i : m, A i k ω) * xStar k :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hω k) (hxStar k)
      _ = ∑ i : m, (Aω ω *ᵥ xStar) i := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          simp only [Matrix.mulVec, dotProduct, Aω, Matrix.of_apply]
  have hcompl : 1 - (Fintype.card J : ℝ) * Real.exp (-θ) ≤ μ.real (⋃ k : J, B k)ᶜ := by
    rw [probReal_compl_eq_one_sub₀ (NullMeasurableSet.iUnion hB_meas)]
    have hunion : μ.real (⋃ k : J, B k) ≤ (Fintype.card J : ℝ) * Real.exp (-θ) :=
      calc μ.real (⋃ k : J, B k)
          ≤ ∑ k : J, μ.real (B k) := measureReal_iUnion_fintype_le B
        _ ≤ ∑ _k : J, Real.exp (-θ) := Finset.sum_le_sum fun k _ ↦ hB_le k
        _ = (Fintype.card J : ℝ) * Real.exp (-θ) := by simp
    linarith
  exact hcompl.trans (measureReal_mono hsub)

/-- Upper tail bound on `∑ i, (A *ᵥ xStar) i` in terms of the linearized observations `y`:
with probability `≥ 1 - 2 * exp (-θ)`,
`∑ i, (A *ᵥ xStar) i ≤ ∑ i, y i + √(∑ i, y i ^ 2) * (κ √(2θ) / (1 - κ √(2 g(θ))))`. -/
theorem rtPcrLinearized_sum_Ax_upper_tail {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ} (xStar : J → ℝ)
    {qA σ θ : ℝ} (hqA : 0 < qA) (hσ : 0 ≤ σ) (hθ : 0 ≤ θ)
    (hA3 : σ * Real.log (1 + qA) * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ) < 1)
    (h_indep : iIndepFun (Sum.elim (Function.uncurry A) w) μ)
    (hA_meas : ∀ i j, AEMeasurable (A i j) μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let yω : Ω → m → ℝ := fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)
    let κ : ℝ := σ * Real.log (1 + qA)
    1 - 2 * Real.exp (-θ) ≤
      μ.real {ω | ∑ i : m, (Aω ω *ᵥ xStar) i ≤
        ∑ i : m, yω ω i + Real.sqrt (∑ i : m, yω ω i ^ 2) *
          (κ * Real.sqrt (2 * θ) /
            (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ)))} := by
  intro Aω yω κ
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let cτ : ℝ := κ * Real.sqrt (2 * θ) /
    (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ))
  let Fail : Set Ω := {ω | ∑ i : m, yω ω i + Real.sqrt (∑ i : m, yω ω i ^ 2) * cτ <
      ∑ i : m, (Aω ω *ᵥ xStar) i}
  have hA_ae : AEMeasurable Aω μ := aemeasurable_matrix_of hA_meas
  have hy_ae : AEMeasurable yω μ := aemeasurable_rtPcrLinearizedObs xStar qA hA_ae hw_law
  have hFail_meas : NullMeasurableSet Fail μ := by
    have hm1 : AEMeasurable (fun ω ↦
        ∑ i : m, yω ω i + Real.sqrt (∑ i : m, yω ω i ^ 2) * cτ) μ :=
      (Finset.aemeasurable_fun_sum (Finset.univ : Finset m) fun i _ ↦
          (measurable_pi_apply i).comp_aemeasurable hy_ae).add
        ((AEMeasurable.sqrt (Finset.aemeasurable_fun_sum (Finset.univ : Finset m) fun i _ ↦
          ((measurable_pi_apply i).comp_aemeasurable hy_ae).pow_const 2)).mul_const _)
    have hm2 : AEMeasurable (fun ω ↦ ∑ i : m, (Aω ω *ᵥ xStar) i) μ := by
      refine Finset.aemeasurable_fun_sum (Finset.univ : Finset m) fun i _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.aemeasurable_fun_sum (Finset.univ : Finset J) fun j _ ↦
        (Matrix.measurable_apply.comp_aemeasurable hA_ae).mul_const _
    exact nullMeasurableSet_lt hm1 hm2
  have htail := rtPcrLinearized_ryax_upper_tail (fun _ _ ↦ (-1 : ℝ)) measurable_const xStar
    hqA hσ hθ hA3 h_indep hA_meas hw_law
  have hFail_eq : Fail = {ω | Real.sqrt (∑ i : m, (-1 : ℝ) ^ 2 * yω ω i ^ 2) * cτ <
      dotProduct (fun _ ↦ (-1 : ℝ)) (yω ω - Aω ω *ᵥ xStar)} := by
    ext ω
    simp only [Fail, Set.mem_ofPred_eq, dotProduct, Pi.sub_apply, neg_one_sq, one_mul,
      neg_one_mul, neg_sub, Finset.sum_sub_distrib]
    constructor <;> intro h <;> linarith
  have hcompl : {ω | ∑ i : m, (Aω ω *ᵥ xStar) i ≤
      ∑ i : m, yω ω i + Real.sqrt (∑ i : m, yω ω i ^ 2) * cτ} = Failᶜ := by
    ext ω; simp [Fail]
  rw [hcompl, probReal_compl_eq_one_sub₀ hFail_meas]
  dsimp only [cτ] at hFail_eq
  rw [hFail_eq]
  linarith

/-- High-probability upper bound on `‖x^*‖₁` via `rtPcrSignalL1Est`, simultaneously guaranteeing
`0 ≤ yω ω i` for all `i : m` and strict positivity `0 < rtPcrSignalL1Est` whenever `xStar ≠ 0`,
with probability `≥ 1 - (|J| + 2) * exp (-θ)`. -/
theorem vecL1Norm_le_rtPcrSignalL1Est_tail {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ} {xStar : J → ℝ}
    (hxStar : ∀ k : J, 0 ≤ xStar k) {q : unitInterval} (hq0 : (0 : ℝ) < q) (hq1 : (q : ℝ) < 1)
    {qA σ θ : ℝ} (hqA : 0 < qA) (hσ : 0 ≤ σ) (hθ : 0 < θ)
    (hqθ : 4 * max (q : ℝ) (1 - (q : ℝ)) * θ ≤ (Fintype.card m : ℝ) * (q : ℝ))
    (hA3 : σ * Real.log (1 + qA) * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ) < 1)
    (h_indep : iIndepFun (Sum.elim (Function.uncurry A) w) μ)
    (hA_law : ∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let yω : Ω → m → ℝ := fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)
    let κ : ℝ := σ * Real.log (1 + qA)
    1 - ((Fintype.card J : ℝ) + 2) * Real.exp (-θ) ≤
      μ.real {ω | Matrix.vecL1Norm xStar ≤ rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ ∧
        (∀ i : m, 0 ≤ yω ω i) ∧
        (xStar ≠ 0 → 0 < rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ)} := by
  intro Aω yω κ
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hκ : 0 ≤ κ := mul_nonneg hσ (Real.log_nonneg (by linarith))
  have hdenom : 0 < (Fintype.card m : ℝ) * (q : ℝ) -
      bernoulliQuantileSlack (Fintype.card m) (q : ℝ) θ :=
    mul_sub_bernoulliQuantileSlack_pos_of_four_le (Fintype.card m) hθ hqθ
  have hA_indep : iIndepFun (Function.uncurry A) μ :=
    h_indep.precomp (g := Sum.inl) Sum.inl_injective
  have hA_meas : ∀ i j, AEMeasurable (A i j) μ := fun i j ↦ (hA_law i j).aemeasurable
  have hw_indep : iIndepFun w μ := h_indep.precomp (g := Sum.inr) Sum.inr_injective
  have hA_ae : AEMeasurable Aω μ := aemeasurable_matrix_of hA_meas
  have hy_ae : AEMeasurable yω μ := aemeasurable_rtPcrLinearizedObs xStar qA hA_ae hw_law
  let Good : Set Ω := {ω | Matrix.vecL1Norm xStar ≤ rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ ∧
    (∀ i : m, 0 ≤ yω ω i) ∧ (xStar ≠ 0 → 0 < rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ)}
  have hGood_meas : NullMeasurableSet Good μ :=
    nullMeasurableSet_rtPcrSignalL1Est_good hy_ae xStar (q : ℝ) κ θ
  let B_col : Set Ω := {ω | ∑ i : m, (Aω ω *ᵥ xStar) i <
    ((Fintype.card m : ℝ) * (q : ℝ) -
      bernoulliQuantileSlack (Fintype.card m) (q : ℝ) θ) * Matrix.vecL1Norm xStar}
  let B_1ax : Set Ω := {ω | κ * Real.sqrt (2 * θ * ∑ i : m, (-1 : ℝ) ^ 2 * (Aω ω *ᵥ xStar) i ^ 2) <
    dotProduct (fun _ ↦ (-1 : ℝ)) (yω ω - Aω ω *ᵥ xStar)}
  let B_noise : Set Ω := {ω | ∀ i : m,
    1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ) ≤
      1 + Real.log (1 + qA) * w i ω}ᶜ
  let N_A : Set Ω := {ω | ¬ ∀ i j, Aω ω i j = 0 ∨ Aω ω i j = 1}
  have hN_A : μ N_A = 0 := by
    have hae : ∀ᵐ ω ∂μ, ∀ i j, Aω ω i j = 0 ∨ Aω ω i j = 1 :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
        ae_eq_zero_or_one_of_hasLaw_bernoulliMeasure (hA_law i j)
    exact ae_iff.mp hae
  have hB_col_le : μ.real B_col ≤ (Fintype.card J : ℝ) * Real.exp (-θ) := by
    have h_col := bernoulli_sum_mul_xStar_lower_tail hxStar hq0 hq1 hθ.le hA_indep hA_law
    dsimp only [Aω] at h_col
    have h_col_meas : NullMeasurableSet B_col μ := by
      refine nullMeasurableSet_lt ?_ aemeasurable_const
      refine Finset.aemeasurable_fun_sum (Finset.univ : Finset m) fun i _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.aemeasurable_fun_sum (Finset.univ : Finset J) fun j _ ↦
        (Matrix.measurable_apply.comp_aemeasurable hA_ae).mul_const _
    have h_compl : {ω | ((Fintype.card m : ℝ) * (q : ℝ) -
        bernoulliQuantileSlack (Fintype.card m) (q : ℝ) θ) * Matrix.vecL1Norm xStar ≤
        ∑ i : m, (Aω ω *ᵥ xStar) i} = B_colᶜ := by
      ext ω; simp [B_col]
    rw [h_compl, probReal_compl_eq_one_sub₀ h_col_meas] at h_col
    linarith
  have hB_1ax_le : μ.real B_1ax ≤ Real.exp (-θ) :=
    rtPcrLinearized_dotProduct_upper_tail (fun _ _ ↦ (-1 : ℝ)) measurable_const xStar
      hqA hσ hθ.le h_indep hA_meas hw_law
  have hB_noise_le : μ.real B_noise ≤ Real.exp (-θ) := by
    have hgood := rtPcrLinearized_goodNoise_prob_ge hqA hσ hθ.le hw_indep hw_law
    have hgood' : 1 - Real.exp (-θ) ≤ μ.real B_noiseᶜ := by
      simpa [B_noise, κ] using hgood
    have hnoise_meas : NullMeasurableSet B_noiseᶜ μ := by
      have hset : B_noiseᶜ = ⋂ i : m, {ω | 1 - κ * Real.sqrt
          (2 * surrogateLogThreshold (Fintype.card m) θ) ≤ 1 + Real.log (1 + qA) * w i ω} := by
        ext ω; simp [B_noise]
      rw [hset]
      exact NullMeasurableSet.iInter fun i ↦
        ((measurable_const.add (measurable_const.mul measurable_id)).comp_aemeasurable
          (hw_law i).aemeasurable).nullMeasurable measurableSet_Ici
    have hc : B_noise = (B_noiseᶜ)ᶜ := (compl_compl B_noise).symm
    rw [hc, probReal_compl_eq_one_sub₀ hnoise_meas]
    linarith [hgood']
  have hsub : Goodᶜ ⊆ B_col ∪ B_1ax ∪ B_noise ∪ N_A := by
    intro ω hnotG
    by_contra hnot
    simp only [Set.mem_union, not_or, B_col, B_1ax, B_noise, N_A, Set.mem_compl_iff,
      Set.mem_ofPred_eq, not_lt, not_not] at hnot
    rcases hnot with ⟨⟨⟨hcol, h1ax⟩, hnoise⟩, h01⟩
    have hAx_nn : ∀ i : m, 0 ≤ (Aω ω *ᵥ xStar) i := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (by rcases h01 i j with h | h <;> simp [h])
        (hxStar j)
    have ⟨hquad, hy_nn⟩ := rtPcrLinearized_quadForm_le_of_goodNoise (Aω ω) xStar (fun _ ↦ (-1 : ℝ))
      (fun i ↦ w i ω) hA3 hnoise
    let φ : ℝ := κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ)
    have h1φ_pos : 0 < 1 - φ := sub_pos.mpr hA3
    have hsqrt_le : Real.sqrt (2 * θ * ∑ i : m, (-1 : ℝ) ^ 2 * (Aω ω *ᵥ xStar) i ^ 2) ≤
        Real.sqrt (∑ i : m, yω ω i ^ 2) * Real.sqrt (2 * θ) / (1 - φ) := by
      have hquad' : ∑ i : m, (-1 : ℝ) ^ 2 * (Aω ω *ᵥ xStar) i ^ 2 ≤
          (∑ i : m, yω ω i ^ 2) / (1 - φ) ^ 2 := by
        simpa only [neg_one_sq, one_mul] using hquad
      calc Real.sqrt (2 * θ * ∑ i : m, (-1 : ℝ) ^ 2 * (Aω ω *ᵥ xStar) i ^ 2)
          ≤ Real.sqrt ((∑ i : m, yω ω i ^ 2) * (2 * θ) / (1 - φ) ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            have := mul_le_mul_of_nonneg_left hquad' (by positivity : 0 ≤ 2 * θ)
            exact this.trans_eq (by ring)
        _ = Real.sqrt (∑ i : m, yω ω i ^ 2) * Real.sqrt (2 * θ) / (1 - φ) := by
            rw [Real.sqrt_div (by positivity),
              Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sqrt_sq h1φ_pos.le]
    have hsum_le : ∑ i : m, (Aω ω *ᵥ xStar) i ≤ ∑ i : m, yω ω i +
        Real.sqrt (∑ i : m, yω ω i ^ 2) * (κ * Real.sqrt (2 * θ) / (1 - φ)) := by
      have hdot : dotProduct (fun _ ↦ (-1 : ℝ)) (yω ω - Aω ω *ᵥ xStar) =
          ∑ i : m, (Aω ω *ᵥ xStar) i - ∑ i : m, yω ω i := by
        simp [dotProduct]
      have h1ax' : ∑ i : m, (Aω ω *ᵥ xStar) i - ∑ i : m, yω ω i ≤
          Real.sqrt (∑ i : m, yω ω i ^ 2) * (κ * Real.sqrt (2 * θ) / (1 - φ)) :=
        hdot ▸ h1ax.trans ((mul_le_mul_of_nonneg_left hsqrt_le hκ).trans_eq (by ring))
      linarith
    have hL1_le : Matrix.vecL1Norm xStar ≤ rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ := by
      rw [rtPcrSignalL1Est_def, le_div_iff₀ hdenom, mul_comm]
      exact hcol.trans hsum_le
    have hpos_of_ne : xStar ≠ 0 → 0 < rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ := fun hxne ↦ by
      have hl1_pos : 0 < Matrix.vecL1Norm xStar :=
        lt_of_le_of_ne (Matrix.vecL1Norm_nonneg xStar)
          (Ne.symm (mt Matrix.vecL1Norm_eq_zero_iff.mp hxne))
      exact hl1_pos.trans_le hL1_le
    exact hnotG ⟨hL1_le, fun i ↦ hy_nn i (hAx_nn i), hpos_of_ne⟩
  have hGood_fail : μ.real Goodᶜ ≤ ((Fintype.card J : ℝ) + 2) * Real.exp (-θ) := by
    have hN_real : μ.real N_A = 0 := by simp [Measure.real, hN_A]
    have hmono : μ.real Goodᶜ ≤ μ.real (B_col ∪ B_1ax ∪ B_noise ∪ N_A) := measureReal_mono hsub
    linarith [hmono, measureReal_union_le (μ := μ) (B_col ∪ B_1ax ∪ B_noise) N_A,
      measureReal_union_le (μ := μ) (B_col ∪ B_1ax) B_noise,
      measureReal_union_le (μ := μ) B_col B_1ax]
  change 1 - ((Fintype.card J : ℝ) + 2) * Real.exp (-θ) ≤ μ.real Good
  rw [← compl_compl Good, probReal_compl_eq_one_sub₀ hGood_meas.compl]
  linarith

/-- Uniform data-dependent `t₁` bound: with probability `≥ 1 - (3 * |J| + 2) * exp (-θ)`, every
coordinate `k : J` satisfies `|t_{1,k}| ≤ κ * rtPcrSignalL1Est y q κ θ * √(2 * θ * W)`. -/
theorem rtPcrSurrogate_t1_sup_est_tail {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] [Nonempty J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ}
    {xStar : J → ℝ} (hxStar : ∀ k : J, 0 ≤ xStar k) {q : unitInterval} (hq0 : (0 : ℝ) < q)
    (hq1 : (q : ℝ) < 1) {qA σ θ : ℝ} (hqA : 0 < qA) (hσ : 0 ≤ σ) (hθ : 0 < θ)
    (hqθ : 4 * max (q : ℝ) (1 - (q : ℝ)) * θ ≤ (Fintype.card m : ℝ) * (q : ℝ))
    (hA3 : σ * Real.log (1 + qA) * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ) < 1)
    (h_indep : iIndepFun (Sum.elim (Function.uncurry A) w) μ)
    (hA_law : ∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let yω : Ω → m → ℝ := fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)
    let κ : ℝ := σ * Real.log (1 + qA)
    1 - (3 * (Fintype.card J : ℝ) + 2) * Real.exp (-θ) ≤
      μ.real {ω | ∀ k : J,
        |((surrogateNoiseMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k| ≤
          κ * rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ *
            Real.sqrt (2 * θ * surrogateWeightMax (Aω ω) (q : ℝ))} := by
  intro Aω yω κ
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hκ : 0 ≤ κ := mul_nonneg hσ (Real.log_nonneg (by linarith))
  have hA_meas : ∀ i j, AEMeasurable (A i j) μ := fun i j ↦ (hA_law i j).aemeasurable
  have hA_ae : AEMeasurable Aω μ := aemeasurable_matrix_of hA_meas
  have hy_ae : AEMeasurable yω μ := aemeasurable_rtPcrLinearizedObs xStar qA hA_ae hw_law
  let Target : Set Ω := {ω | ∀ k : J,
    |((surrogateNoiseMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k| ≤
      κ * rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ *
        Real.sqrt (2 * θ * surrogateWeightMax (Aω ω) (q : ℝ))}
  let E₁ : Set Ω := {ω | ∀ k : J,
    |((surrogateNoiseMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k| ≤
      κ * Real.sqrt (2 * θ * Matrix.vecL1Norm xStar ^ 2 *
        surrogateWeightMax (Aω ω) (q : ℝ))}
  let E₂ : Set Ω := {ω | Matrix.vecL1Norm xStar ≤ rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ ∧
    (∀ i : m, 0 ≤ yω ω i) ∧ (xStar ≠ 0 → 0 < rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ)}
  let N_A : Set Ω := {ω | ¬ ∀ i j, Aω ω i j = 0 ∨ Aω ω i j = 1}
  have hN_A : μ N_A = 0 := by
    have hae : ∀ᵐ ω ∂μ, ∀ i j, Aω ω i j = 0 ∨ Aω ω i j = 1 :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
        ae_eq_zero_or_one_of_hasLaw_bernoulliMeasure (hA_law i j)
    exact ae_iff.mp hae
  have hE1_meas : NullMeasurableSet E₁ μ := by
    have hset : E₁ = ⋂ k : J, {ω |
        |((surrogateNoiseMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k| ≤
          κ * Real.sqrt (2 * θ * Matrix.vecL1Norm xStar ^ 2 *
            surrogateWeightMax (Aω ω) (q : ℝ))} := by ext ω; simp [E₁]
    rw [hset]
    refine NullMeasurableSet.iInter fun k ↦ nullMeasurableSet_le ?_ ?_
    · exact aemeasurable_abs_surrogateNoiseMatrix_mulVec hA_ae hy_ae xStar (q : ℝ) k
    · exact aemeasurable_const.mul (AEMeasurable.sqrt (aemeasurable_const.mul
        ((measurable_surrogateWeightMax (q : ℝ)).comp_aemeasurable hA_ae)))
  have hE2_meas : NullMeasurableSet E₂ μ :=
    nullMeasurableSet_rtPcrSignalL1Est_good hy_ae xStar (q : ℝ) κ θ
  have hsub : Targetᶜ ⊆ E₁ᶜ ∪ E₂ᶜ ∪ N_A := by
    intro ω hnotT
    by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_compl_iff, not_not, N_A, Set.mem_ofPred_eq] at hnot
    rcases hnot with ⟨⟨hE1, hE2⟩, h01⟩
    have hW_nn : 0 ≤ surrogateWeightMax (Aω ω) (q : ℝ) :=
      surrogateWeightMax_nonneg (Aω ω) (q : ℝ) fun l j ↦ by
        rcases h01 l j with h | h <;> simp [h]
    have hT : ω ∈ Target := fun k ↦ by
      have hk := hE1 k
      have hsqrt_eq : Real.sqrt (2 * θ * Matrix.vecL1Norm xStar ^ 2 *
            surrogateWeightMax (Aω ω) (q : ℝ)) =
          Matrix.vecL1Norm xStar *
            Real.sqrt (2 * θ * surrogateWeightMax (Aω ω) (q : ℝ)) := by
        rw [show 2 * θ * Matrix.vecL1Norm xStar ^ 2 * surrogateWeightMax (Aω ω) (q : ℝ) =
            Matrix.vecL1Norm xStar ^ 2 * (2 * θ * surrogateWeightMax (Aω ω) (q : ℝ))
          by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Matrix.vecL1Norm_nonneg xStar)]
      rw [hsqrt_eq] at hk
      refine hk.trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hE2.1 hκ) (Real.sqrt_nonneg _)
    exact hnotT hT
  have hE1_fail : μ.real E₁ᶜ ≤ 2 * (Fintype.card J : ℝ) * Real.exp (-θ) := by
    rw [probReal_compl_eq_one_sub₀ hE1_meas]
    linarith [rtPcrSurrogate_t1_sup_xStar_tail xStar hqA hσ hθ.le h_indep hA_law hw_law]
  have hE2_fail : μ.real E₂ᶜ ≤ ((Fintype.card J : ℝ) + 2) * Real.exp (-θ) := by
    rw [probReal_compl_eq_one_sub₀ hE2_meas]
    linarith [vecL1Norm_le_rtPcrSignalL1Est_tail hxStar hq0 hq1 hqA hσ hθ hqθ hA3
      h_indep hA_law hw_law]
  have hN_real : μ.real N_A = 0 := by simp [Measure.real, hN_A]
  have hTarget_fail : μ.real Targetᶜ ≤ (3 * (Fintype.card J : ℝ) + 2) * Real.exp (-θ) := by
    have hmono : μ.real Targetᶜ ≤ μ.real (E₁ᶜ ∪ E₂ᶜ ∪ N_A) := measureReal_mono hsub
    linarith [hmono, measureReal_union_le (μ := μ) (E₁ᶜ ∪ E₂ᶜ) N_A,
      measureReal_union_le (μ := μ) E₁ᶜ E₂ᶜ]
  have hTarget_ge : 1 - μ.real Targetᶜ ≤ μ.real Target := by
    have huni : μ (Target ∪ Targetᶜ) ≤ μ Target + μ Targetᶜ := measure_union_le _ _
    rw [Set.union_compl_self, measure_univ] at huni
    have hreal : (1 : ℝ) ≤ μ.real Target + μ.real Targetᶜ := by
      have h1 : (1 : ℝ) = (1 : ℝ≥0∞).toReal := by simp
      rw [h1, Measure.real, Measure.real, ← ENNReal.toReal_add (measure_ne_top μ _)
        (measure_ne_top μ _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩)
        huni
    linarith
  linarith

/-- Data-dependent cross-Gram `t₂` tail bound: for `2 ≤ |m|`, `1 < θ`, `0 < q < 1`,
`[Nonempty J]`, `4 * max q (1 - q) * θ ≤ |m| * q`, `κ √(2 g(θ)) < 1`, `∀ k, 0 ≤ xStar k`, and
any `12 ≤ c₂`, with probability strictly larger than `1 - 8 * |J|^2 * exp (-θ)`, every `k : J`
satisfies `|(surrogateBernoulliGramError A q *ᵥ xStar) k| ≤ c₂ (...) * rtPcrSignalL1Est y q κ θ`.
-/
theorem rtPcrSurrogate_t2_sup_est_tail {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] [Nonempty J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ}
    {xStar : J → ℝ} (hxStar : ∀ k : J, 0 ≤ xStar k) {q : unitInterval} (hq0 : (0 : ℝ) < q)
    (hq1 : (q : ℝ) < 1) (hm : 2 ≤ Fintype.card m) {qA σ θ : ℝ} (hqA : 0 < qA) (hσ : 0 ≤ σ)
    (hθ : 1 < θ) (hqθ : 4 * max (q : ℝ) (1 - (q : ℝ)) * θ ≤ (Fintype.card m : ℝ) * (q : ℝ))
    (hA3 : σ * Real.log (1 + qA) * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ) < 1)
    (h_indep : iIndepFun (Sum.elim (Function.uncurry A) w) μ)
    (hA_law : ∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ)
    {c₂ : ℝ} (hc₂ : 12 ≤ c₂) :
    let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let yω : Ω → m → ℝ := fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)
    let κ : ℝ := σ * Real.log (1 + qA)
    1 - 8 * (Fintype.card J : ℝ) ^ 2 * Real.exp (-θ) <
      μ.real {ω | ∀ k : J,
        |(Matrix.surrogateBernoulliGramError (Aω ω) (q : ℝ) *ᵥ xStar) k| ≤
          c₂ * (θ / (Fintype.card m : ℝ) +
            max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) * θ ^ 2 /
              ((Fintype.card m : ℝ) ^ 2 * (q : ℝ) * (1 - (q : ℝ)))) *
            rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ} := by
  intro Aω yω κ
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hA_indep : iIndepFun (Function.uncurry A) μ :=
    h_indep.precomp (g := Sum.inl) Sum.inl_injective
  have hA_meas : ∀ i j, AEMeasurable (A i j) μ := fun i j ↦ (hA_law i j).aemeasurable
  have hA_ae : AEMeasurable Aω μ := aemeasurable_matrix_of hA_meas
  have hy_ae : AEMeasurable yω μ := aemeasurable_rtPcrLinearizedObs xStar qA hA_ae hw_law
  let n : ℝ := (Fintype.card m : ℝ)
  let Mq2 : ℝ := max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2)
  let coef : ℝ := θ / n + Mq2 * θ ^ 2 / (n ^ 2 * (q : ℝ) * (1 - (q : ℝ)))
  have hcoef_nn : 0 ≤ coef := by
    have hq1' : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
    have hMq2_nn : 0 ≤ Mq2 := le_max_of_le_left (sq_nonneg _)
    positivity
  have hc₂_nn : 0 ≤ c₂ := (by norm_num : (0 : ℝ) ≤ 12).trans hc₂
  let Target : Set Ω := {ω | ∀ k : J,
    |(Matrix.surrogateBernoulliGramError (Aω ω) (q : ℝ) *ᵥ xStar) k| ≤
      c₂ * coef * rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ}
  let E_gram : Set Ω := {ω | ∃ k j : J,
    12 * coef < |Matrix.surrogateBernoulliGramError (Aω ω) (q : ℝ) k j|}
  let E_est : Set Ω := {ω | Matrix.vecL1Norm xStar ≤ rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ ∧
    (∀ i : m, 0 ≤ yω ω i) ∧ (xStar ≠ 0 → 0 < rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ)}
  have hTarget_meas : NullMeasurableSet Target μ := by
    have hset : Target = ⋂ k : J, {ω |
        |(Matrix.surrogateBernoulliGramError (Aω ω) (q : ℝ) *ᵥ xStar) k| ≤
          c₂ * coef * rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ} := by ext ω; simp [Target]
    rw [hset]
    refine NullMeasurableSet.iInter fun k ↦ nullMeasurableSet_le ?_ ?_
    · refine continuous_abs.measurable.comp_aemeasurable ?_
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.aemeasurable_fun_sum (Finset.univ : Finset J) fun j _ ↦
        ((Matrix.measurable_apply.comp (measurable_surrogateBernoulliGramError
          (q : ℝ))).comp_aemeasurable hA_ae).mul_const _
    · exact aemeasurable_const.mul
        ((measurable_rtPcrSignalL1Est (q : ℝ) κ θ).comp_aemeasurable hy_ae)
  have hE_est_meas : NullMeasurableSet E_est μ :=
    nullMeasurableSet_rtPcrSignalL1Est_good hy_ae xStar (q : ℝ) κ θ
  have hsub : Targetᶜ ⊆ E_gram ∪ E_estᶜ := by
    intro ω hnotT
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, E_gram, Set.mem_ofPred_eq,
      not_exists, not_lt] at hnot
    rcases hnot with ⟨hgram, hest⟩
    have hT : ω ∈ Target := fun k ↦ by
      have hb := Matrix.abs_surrogateBernoulliGramError_mulVec_le (Aω ω) (q : ℝ) xStar hgram k
      have hle1 : 12 * coef * Matrix.vecL1Norm xStar ≤ c₂ * coef * Matrix.vecL1Norm xStar :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₂ hcoef_nn)
          (Matrix.vecL1Norm_nonneg xStar)
      have hle2 : c₂ * coef * Matrix.vecL1Norm xStar ≤
          c₂ * coef * rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ :=
        mul_le_mul_of_nonneg_left hest.1 (mul_nonneg hc₂_nn hcoef_nn)
      exact hb.trans (hle1.trans hle2)
    exact hnotT hT
  have hgram_le : μ.real E_gram ≤ 4 * (Fintype.card J : ℝ) ^ 2 * Real.exp (-θ) :=
    bernoulli_surrogateGramError_tail hq0 hq1 hm hθ hA_indep hA_law
  have hest_le : μ.real E_estᶜ ≤ ((Fintype.card J : ℝ) + 2) * Real.exp (-θ) := by
    rw [probReal_compl_eq_one_sub₀ hE_est_meas]
    linarith [vecL1Norm_le_rtPcrSignalL1Est_tail hxStar hq0 hq1 hqA hσ hθ0 hqθ hA3
      h_indep hA_law hw_law]
  have hfail_le : μ.real Targetᶜ ≤ (4 * (Fintype.card J : ℝ) ^ 2 +
      (Fintype.card J : ℝ) + 2) * Real.exp (-θ) := by
    calc μ.real Targetᶜ
        ≤ μ.real (E_gram ∪ E_estᶜ) := measureReal_mono hsub
      _ ≤ μ.real E_gram + μ.real E_estᶜ := measureReal_union_le _ _
      _ ≤ 4 * (Fintype.card J : ℝ) ^ 2 * Real.exp (-θ) +
            ((Fintype.card J : ℝ) + 2) * Real.exp (-θ) := add_le_add hgram_le hest_le
      _ = (4 * (Fintype.card J : ℝ) ^ 2 + (Fintype.card J : ℝ) + 2) * Real.exp (-θ) := by ring
  have hJ1 : (1 : ℝ) ≤ (Fintype.card J : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hJ_sq : (Fintype.card J : ℝ) ≤ (Fintype.card J : ℝ) ^ 2 := by nlinarith
  have h1_sq : (1 : ℝ) ≤ (Fintype.card J : ℝ) ^ 2 := by nlinarith
  have hcoef_strict : 4 * (Fintype.card J : ℝ) ^ 2 + (Fintype.card J : ℝ) + 2 <
      8 * (Fintype.card J : ℝ) ^ 2 := by linarith
  have hstrict : (4 * (Fintype.card J : ℝ) ^ 2 + (Fintype.card J : ℝ) + 2) * Real.exp (-θ) <
      8 * (Fintype.card J : ℝ) ^ 2 * Real.exp (-θ) :=
    mul_lt_mul_of_pos_right hcoef_strict (Real.exp_pos _)
  change 1 - 8 * (Fintype.card J : ℝ) ^ 2 * Real.exp (-θ) < μ.real Target
  rw [← compl_compl Target, probReal_compl_eq_one_sub₀ hTarget_meas.compl]
  linarith

/-- Existential form of the data-dependent cross-Gram `t₂` tail bound: there exist universal
positive constants `c₂, c₃` (with `c₂ = 126`) satisfying the uniform `t₂` bound in terms of
`rtPcrSignalL1Est`. -/
theorem exists_rtPcrSurrogate_t2_sup_est_tail :
    ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ), c₂ = 126 ∧
      ∀ {Ω : Type u₁} {m : Type u₂} {J : Type u₃} [MeasurableSpace Ω] [Fintype m] [Fintype J]
        [Nonempty J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ} {xStar : J → ℝ},
        (∀ k : J, 0 ≤ xStar k) →
        ∀ {q : unitInterval}, (0 : ℝ) < q → (q : ℝ) < 1 → 2 ≤ Fintype.card m →
        ∀ {qA σ θ : ℝ}, 0 < qA → 0 ≤ σ → 1 < θ →
        4 * max (q : ℝ) (1 - (q : ℝ)) * θ ≤ (Fintype.card m : ℝ) * (q : ℝ) →
        σ * Real.log (1 + qA) * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ) < 1 →
        iIndepFun (Sum.elim (Function.uncurry A) w) μ →
        (∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ) →
        (∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) →
        1 - c₃ * (Fintype.card J : ℝ) ^ 2 * Real.exp (-θ) <
          μ.real {ω | ∀ k : J,
            |(Matrix.surrogateBernoulliGramError (Matrix.of fun i j ↦ A i j ω) (q : ℝ) *ᵥ
              xStar) k| ≤
              c₂ * (θ / (Fintype.card m : ℝ) +
                max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) * θ ^ 2 /
                  ((Fintype.card m : ℝ) ^ 2 * (q : ℝ) * (1 - (q : ℝ)))) *
                rtPcrSignalL1Est
                  (rtPcrLinearizedObs (Matrix.of fun i j ↦ A i j ω) xStar qA (fun i ↦ w i ω))
                  (q : ℝ) (σ * Real.log (1 + qA)) θ} :=
  ⟨126, by norm_num, 8, by norm_num, rfl,
    fun {_ _ _} _ _ _ _ {_ _ _ _} hxStar {q} hq0 hq1 hm {qA σ θ} hqA hσ hθ hqθ hA3
      h_indep hA_law hw_law ↦
      rtPcrSurrogate_t2_sup_est_tail hxStar hq0 hq1 hm hqA hσ hθ hqθ hA3 h_indep hA_law hw_law
        (by norm_num)⟩

end SurrogateTailBounds

end Papers.arxiv_2305_17429

end
