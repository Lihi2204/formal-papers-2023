module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Pikhurko, "On the Limit of the
   Positive $\ell$-Degree Turán Problem", arXiv:2302.08123, https://arxiv.org/abs/2302.08123v2,
   DOI: https://doi.org/10.37236/11912. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Probability.McDiarmid.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-Difference Azuma–Hoeffding Concentration on Finite Product Spaces

This module proves exponential one-sided tail bounds (`azuma_bounded_diff_upper`,
`azuma_bounded_diff_lower`) for measurable functions on finite i.i.d. product probability spaces
with bounded coordinate oscillations, derived directly from
`TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences`, for use in Sections 2 and 4 of
Oleg Pikhurko, *On the Limit of the Positive $\ell$-Degree Turán Problem* (`arXiv:2302.08123`).

## Main declarations

* `Papers.arxiv_2302_08123.azuma_bounded_diff_upper`
* `Papers.arxiv_2302_08123.azuma_bounded_diff_lower`

## Source correspondence

* `LimitPositiveCodegreeDensity.tex` (`arXiv:2302.08123`):
  - Section 2 (Claims 3 & 4) & Section 4 (Lemma 7): `azuma_bounded_diff_lower`,
    `azuma_bounded_diff_upper`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2302_08123

/-- Upper-tail McDiarmid / Azuma–Hoeffding concentration inequality for a measurable function `f`
on a finite i.i.d. product probability space `(Measure.pi fun _ : ι ↦ ν)` with coordinate
oscillation bounds `c : ι → ℝ`. -/
theorem azuma_bounded_diff_upper
    {ι : Type*} [Fintype ι] {β : Type*} [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν]
    (f : (ι → β) → ℝ) (hf : Measurable f) (c : ι → ℝ)
    (hbd : ∀ (i : ι) (x x' : ι → β),
      (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι ↦ ν).real
        {x | (∫ y, f y ∂Measure.pi fun _ : ι ↦ ν) + t ≤ f x} ≤
      Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  have : Nonempty β := nonempty_of_isProbabilityMeasure ν
  let x₀ : ι → β := fun _ ↦ Classical.arbitrary β
  have hc : ∀ i, 0 ≤ c i := fun i ↦ by
    simpa using hbd i x₀ x₀ (fun _ _ ↦ rfl)
  let μPi : Measure (ι → β) := Measure.pi fun _ : ι ↦ ν
  let I : ℝ := ∫ y, f y ∂μPi
  let v : ℝ≥0 := ∑ i, (c i).toNNReal ^ 2 / 4
  have hsubg : HasSubgaussianMGF (fun x ↦ f x - I) v μPi :=
    TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences (fun _ ↦ ν) f hf c hbd
  have hv_coe : (v : ℝ) = (∑ i, c i ^ 2) / 4 := by
    dsimp only [v]
    rw [TauCeti.Probability.coe_sum_toNNReal_sq_div_four hc, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hset : {x | I + t ≤ f x} = {x | t ≤ f x - I} := by
    ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset]
  calc μPi.real {x | t ≤ f x - I}
      ≤ Real.exp (-t ^ 2 / (2 * (v : ℝ))) := hsubg.measure_ge_le ht
    _ = Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
        congr 1
        rw [hv_coe]
        rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i)) with hzero | hpos
        · rw [← hzero]; simp
        · field_simp [hpos.ne']
          ring

/-- Lower-tail McDiarmid / Azuma–Hoeffding concentration inequality for a measurable function `f`
on a finite i.i.d. product probability space `(Measure.pi fun _ : ι ↦ ν)` with coordinate
oscillation bounds `c : ι → ℝ`. -/
theorem azuma_bounded_diff_lower
    {ι : Type*} [Fintype ι] {β : Type*} [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν]
    (f : (ι → β) → ℝ) (hf : Measurable f) (c : ι → ℝ)
    (hbd : ∀ (i : ι) (x x' : ι → β),
      (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι ↦ ν).real
        {x | f x ≤ (∫ y, f y ∂Measure.pi fun _ : ι ↦ ν) - t} ≤
      Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  have hbd_neg : ∀ (i : ι) (x x' : ι → β),
      (∀ l, l ≠ i → x l = x' l) → |(-f) x - (-f) x'| ≤ c i := by
    intro i x x' hxx'
    have habs : |(-f) x - (-f) x'| = |f x - f x'| := by
      rw [Pi.neg_apply, Pi.neg_apply, ← abs_neg]
      congr 1
      ring
    rw [habs]
    exact hbd i x x' hxx'
  have hup := azuma_bounded_diff_upper ν (-f) hf.neg c hbd_neg ht
  have hint_neg : (∫ y, -f y ∂Measure.pi fun _ : ι ↦ ν) =
      -(∫ y, f y ∂Measure.pi fun _ : ι ↦ ν) :=
    integral_neg f
  have hset : {x | (∫ y, -f y ∂Measure.pi fun _ : ι ↦ ν) + t ≤ (-f) x} =
      {x | f x ≤ (∫ y, f y ∂Measure.pi fun _ : ι ↦ ν) - t} := by
    ext x
    simp only [Pi.neg_apply, hint_neg, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [← hset]
  exact hup

end Papers.arxiv_2302_08123
