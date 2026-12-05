module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiangshan Wang, Zheng Peng, "Stochastic Conjugate Frameworks for Nonconvex and Nonsmooth
Optimization", arXiv:2310.13251, https://arxiv.org/abs/2310.13251. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2310_13251.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.ConditionalExpectation

/-!
# Mini-Batch SARAH Variance Identities and Epoch Error Recursion

Combinatorial, conditional-expectation, and epoch-level variance identities for the mini-batch
SARAH recursive gradient estimator on real inner product spaces and filtered probability spaces,
formalizing Section 2.1 and Appendices C–D of Wang and Peng, *Stochastic Conjugate Frameworks for
Nonconvex and Nonsmooth Optimization* (`arXiv:2310.13251`, `SCG.tex`).

## Main declarations

* `Papers.arxiv_2310_13251.sarahGradUpdate_powersetCard_avg_eq`,
  `Papers.arxiv_2310_13251.sarahGradUpdate_powersetCard_eq`: exact combinatorial unbiasedness of
  the mini-batch SARAH increment averaged uniformly over `Finset.powersetCard b`.
* `Papers.arxiv_2310_13251.sarahGradUpdate_powersetCard_norm_sub_sq_eq`,
  `Papers.arxiv_2310_13251.sarahGradUpdate_powersetCard_norm_sub_sq_full_batch`: exact
  without-replacement second-moment identity for the mini-batch SARAH increment and its
  full-batch (`b = n`) reduction where the component-variance term vanishes.
* `Papers.arxiv_2310_13251.IsUniformMiniBatchGiven`,
  `Papers.arxiv_2310_13251.isUniformMiniBatchGiven_def`,
  `Papers.arxiv_2310_13251.isUniformMiniBatchGiven_iff`,
  `Papers.arxiv_2310_13251.isUniformMiniBatchGiven_of_indep`,
  `Papers.arxiv_2310_13251.isUniformMiniBatchGiven_of_indepFun`: conditional uniform
  without-replacement mini-batch sampling given a sub-σ-algebra `mF`, with constructors from
  σ-algebra and random-variable independence.
* `Papers.arxiv_2310_13251.condExp_sarahGradUpdate_sub_ae_eq`,
  `Papers.arxiv_2310_13251.condExp_norm_sarahGradUpdate_sub_sq_ae_eq`,
  `Papers.arxiv_2310_13251.integral_norm_sarahGradUpdate_sub_sq_eq`: measure-theoretic
  conditional unbiasedness, conditional second-moment identity, and unconditional expectation
  identity for the mini-batch SARAH increment.
* `Papers.arxiv_2310_13251.HasAvgSmoothGrad.norm_grad_sub_le`,
  `Papers.arxiv_2310_13251.HasAvgSmoothGrad.continuous_grad`,
  `Papers.arxiv_2310_13251.HasAvgSmoothGrad.memLp_grad_comp`,
  `Papers.arxiv_2310_13251.stronglyMeasurable_sarah_of_measurable_batch`: Lipschitz continuity,
  `L²`-preservation, and adaptedness of component gradients and SARAH iterates under
  `HasAvgSmoothGrad`.
* `Papers.arxiv_2310_13251.integral_norm_sarahGradUpdate_sub_sq_sub_le`,
  `Papers.arxiv_2310_13251.integral_norm_sarahGradUpdate_sub_sq_sub_le_of_momentum`: one-step
  SARAH variance increment bounds under `L`-average smoothness and Nesterov momentum steps.
* `Papers.arxiv_2310_13251.integral_norm_grad_sub_sarah_succ_sq_eq`,
  `Papers.arxiv_2310_13251.integral_norm_grad_sub_sarah_sq_eq`: exact one-step and telescoping
  SARAH estimation-error variance identities.
* `Papers.arxiv_2310_13251.sum_Icc_sum_range_eq`,
  `Papers.arxiv_2310_13251.sum_Icc_sum_range_le`: triangular double-sum reindexing identity and
  epoch-length upper bound.
* `Papers.arxiv_2310_13251.integral_norm_grad_sub_sarah_sq_le_range`,
  `Papers.arxiv_2310_13251.integral_norm_grad_sub_sarah_sq_le`,
  `Papers.arxiv_2310_13251.sum_integral_norm_grad_sub_sarah_sq_le`,
  `Papers.arxiv_2310_13251.sum_integral_norm_grad_sub_sarah_sq_le_mul`: single-step and
  epoch-summed SARAH gradient estimation error bounds under `L`-average smoothness.

## Source correspondence

Read against `SCG.tex` (Section 2.1, Appendix C, Appendix D):
* Section 2.1, Lemma 1 (`\label{lemma1}`, lines 239–250):
  `Papers.arxiv_2310_13251.sarahGradUpdate_powersetCard_norm_sub_sq_eq`,
  `Papers.arxiv_2310_13251.condExp_norm_sarahGradUpdate_sub_sq_ae_eq`,
  `Papers.arxiv_2310_13251.integral_norm_sarahGradUpdate_sub_sq_eq`.
* Section 2.1, full-batch remark (line 253):
  `Papers.arxiv_2310_13251.sarahGradUpdate_powersetCard_norm_sub_sq_full_batch`.
* Appendix C, SARAH variance identity (line 1365):
  `Papers.arxiv_2310_13251.integral_norm_grad_sub_sarah_sq_eq`.
* Appendix C, one-step variance increment bound (line 1369):
  `Papers.arxiv_2310_13251.integral_norm_sarahGradUpdate_sub_sq_sub_le_of_momentum`.
* Appendix C, `\label{Thm_2}` and double-sum bound (lines 1375, 1399–1402):
  `Papers.arxiv_2310_13251.sum_Icc_sum_range_eq`,
  `Papers.arxiv_2310_13251.sum_Icc_sum_range_le`,
  `Papers.arxiv_2310_13251.sum_integral_norm_grad_sub_sarah_sq_le`,
  `Papers.arxiv_2310_13251.sum_integral_norm_grad_sub_sarah_sq_le_mul`.
* Appendix D, single-step epoch variance bound (lines 1463–1464):
  `Papers.arxiv_2310_13251.integral_norm_grad_sub_sarah_sq_le`.

## Source notes

None. In Appendix C (lines 1369 and 1375), the expectation operator around
`‖y_{j-1}^{(s)} - w_{j-1}^{(s)}‖ ^ 2` is omitted in the intermediate displays and restored in
lines 1392 and 1399; the formalization uses the full expectation throughout.
-/

@[expose] public section
noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2310_13251

/-! ### Combinatorial mini-batch SARAH identities -/
section Combinatorial
private lemma miniBatchAvg_univ_grad_sub {H : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (g : Fin n → H → H) (wPrev wCurr : H) :
    ProbabilityTheory.miniBatchAvg (fun i ↦ g i wCurr - g i wPrev) (Finset.univ : Finset (Fin n)) =
      TauCeti.finiteSumGrad g wCurr - TauCeti.finiteSumGrad g wPrev := by
  rw [ProbabilityTheory.miniBatchAvg_sub]
  simp only [ProbabilityTheory.miniBatchAvg_def, TauCeti.finiteSumGrad_def, Finset.card_univ,
    Fintype.card_fin]

/-- Exact combinatorial unbiasedness of the mini-batch SARAH increment averaged uniformly over all
`b`-element subsets of `Fin n` (`1 ≤ b ≤ n`). -/
theorem sarahGradUpdate_powersetCard_avg_eq {H : Type*} [AddCommGroup H] [Module ℝ H]
    {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) (g : Fin n → H → H) (wPrev wCurr vPrev : H) :
    (Nat.choose n b : ℝ)⁻¹ •
        ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
          (sarahGradUpdate g B wPrev wCurr vPrev - vPrev) =
      TauCeti.finiteSumGrad g wCurr - TauCeti.finiteSumGrad g wPrev := by
  have hcard : #(Finset.univ : Finset (Fin n)) = n := by simp
  rw [Finset.sum_congr rfl fun B _ ↦ sarahGradUpdate_sub_self g B wPrev wCurr vPrev]
  have havg := ProbabilityTheory.miniBatchAvg_powersetCard_eq
    (S := (Finset.univ : Finset (Fin n))) hb1 (hcard.symm ▸ hbn) (fun i ↦ g i wCurr - g i wPrev)
  rw [hcard, miniBatchAvg_univ_grad_sub] at havg; exact havg
/-- Exact combinatorial expectation of `sarahGradUpdate` averaged uniformly over all `b`-element
subsets of `Fin n` (`1 ≤ b ≤ n`). -/
theorem sarahGradUpdate_powersetCard_eq {H : Type*} [AddCommGroup H] [Module ℝ H]
    {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) (g : Fin n → H → H) (wPrev wCurr vPrev : H) :
    (Nat.choose n b : ℝ)⁻¹ •
        ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
          sarahGradUpdate g B wPrev wCurr vPrev =
      TauCeti.finiteSumGrad g wCurr - TauCeti.finiteSumGrad g wPrev + vPrev := by
  have hch_ne : (Nat.choose n b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hbn).ne'
  have hcard : #((Finset.univ : Finset (Fin n)).powersetCard b) = Nat.choose n b := by simp
  have hsplit : ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
        sarahGradUpdate g B wPrev wCurr vPrev =
      (∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
        (sarahGradUpdate g B wPrev wCurr vPrev - vPrev)) + (Nat.choose n b : ℝ) • vPrev := by
    rw [Finset.sum_congr rfl fun B _ ↦ (sub_add_cancel (sarahGradUpdate g B wPrev wCurr vPrev)
        vPrev).symm, Finset.sum_add_distrib, Finset.sum_const, hcard, Nat.cast_smul_eq_nsmul]
  rw [hsplit, smul_add, sarahGradUpdate_powersetCard_avg_eq hb1 hbn, smul_smul,
    inv_mul_cancel₀ hch_ne, one_smul]
/-- Exact combinatorial second-moment identity for the mini-batch SARAH increment averaged
uniformly without replacement over all `b`-element subsets of `Fin n` (`1 ≤ b ≤ n`, `2 ≤ n`). -/
theorem sarahGradUpdate_powersetCard_norm_sub_sq_eq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n b : ℕ}
    (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn2 : 2 ≤ n) (g : Fin n → H → H) (wPrev wCurr vPrev : H) :
    (Nat.choose n b : ℝ)⁻¹ *
        ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
          ‖sarahGradUpdate g B wPrev wCurr vPrev - vPrev‖ ^ 2 =
      ((n : ℝ) * (b - 1 : ℝ)) / ((b : ℝ) * (n - 1 : ℝ)) *
        ‖TauCeti.finiteSumGrad g wCurr - TauCeti.finiteSumGrad g wPrev‖ ^ 2 +
      ((n - b : ℝ) / ((b : ℝ) * (n - 1 : ℝ))) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i wCurr - g i wPrev‖ ^ 2) := by
  let S : Finset (Fin n) := Finset.univ
  let u : Fin n → H := fun i ↦ g i wCurr - g i wPrev
  have hS_card : #S = n := by simp [S]
  have hP_card : #(S.powersetCard b) = Nat.choose n b := by simp [S]
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n - 1 : ℝ) ≠ 0 := sub_ne_zero.2 (ne_of_gt (by exact_mod_cast (by omega : 1 < n)))
  have hch_ne : (Nat.choose n b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hbn).ne'
  have hmean_P : ProbabilityTheory.miniBatchAvg (fun B ↦ ProbabilityTheory.miniBatchAvg u B)
        (S.powersetCard b) = ProbabilityTheory.miniBatchAvg u S := by
    have havg := ProbabilityTheory.miniBatchAvg_powersetCard_eq (S := S) hb1 (hS_card.symm ▸ hbn) u
    rw [hS_card] at havg; rw [ProbabilityTheory.miniBatchAvg_def, hP_card]; exact havg
  have hpyth_P := ProbabilityTheory.sum_norm_sub_miniBatchAvg_sq_eq (S.powersetCard b)
    (fun B ↦ ProbabilityTheory.miniBatchAvg u B)
  rw [hmean_P, hP_card] at hpyth_P
  have hvar_B : (Nat.choose n b : ℝ)⁻¹ *
        ∑ B ∈ S.powersetCard b, ‖ProbabilityTheory.miniBatchAvg u B‖ ^ 2 =
      ‖ProbabilityTheory.miniBatchAvg u S‖ ^ 2 + (Nat.choose n b : ℝ)⁻¹ *
        ∑ B ∈ S.powersetCard b,
          ‖ProbabilityTheory.miniBatchAvg u B - ProbabilityTheory.miniBatchAvg u S‖ ^ 2 := by
    rw [show ∑ B ∈ S.powersetCard b, ‖ProbabilityTheory.miniBatchAvg u B‖ ^ 2 =
        (Nat.choose n b : ℝ) * ‖ProbabilityTheory.miniBatchAvg u S‖ ^ 2 + ∑ B ∈ S.powersetCard b,
          ‖ProbabilityTheory.miniBatchAvg u B - ProbabilityTheory.miniBatchAvg u S‖ ^ 2 by linarith,
      mul_add, ← mul_assoc, inv_mul_cancel₀ hch_ne, one_mul]
  have hfpc := ProbabilityTheory.inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq
    hb1 (hS_card.symm ▸ hbn) (hS_card.symm ▸ hn2) u
  have hpyth_S := ProbabilityTheory.sum_norm_sub_miniBatchAvg_sq_eq S u
  rw [hS_card] at hfpc hpyth_S
  rw [Finset.sum_congr rfl fun B _ ↦ by rw [sarahGradUpdate_sub_self], hvar_B, hfpc, hpyth_S,
    miniBatchAvg_univ_grad_sub g wPrev wCurr, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
  have hcoeff : 1 - (n - b : ℝ) / ((n - 1 : ℝ) * (b : ℝ)) =
      ((n : ℝ) * (b - 1 : ℝ)) / ((b : ℝ) * (n - 1 : ℝ)) := by field_simp [hb_ne, hn1_ne]; ring
  calc ‖TauCeti.finiteSumGrad g wCurr - TauCeti.finiteSumGrad g wPrev‖ ^ 2 +
        (n - b : ℝ) / ((n - 1 : ℝ) * (b : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2 -
          ‖TauCeti.finiteSumGrad g wCurr - TauCeti.finiteSumGrad g wPrev‖ ^ 2)
      = (1 - (n - b : ℝ) / ((n - 1 : ℝ) * (b : ℝ))) *
          ‖TauCeti.finiteSumGrad g wCurr - TauCeti.finiteSumGrad g wPrev‖ ^ 2 +
        ((n - b : ℝ) / ((b : ℝ) * (n - 1 : ℝ))) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2) := by ring
    _ = ((n : ℝ) * (b - 1 : ℝ)) / ((b : ℝ) * (n - 1 : ℝ)) *
          ‖TauCeti.finiteSumGrad g wCurr - TauCeti.finiteSumGrad g wPrev‖ ^ 2 +
        ((n - b : ℝ) / ((b : ℝ) * (n - 1 : ℝ))) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i wCurr - g i wPrev‖ ^ 2) := by rw [hcoeff]
/-- Full-batch specialization (`b = n`): the component-variance term vanishes and the mini-batch
SARAH increment norm squared equals `‖finiteSumGrad g wCurr - finiteSumGrad g wPrev‖ ^ 2`. -/
theorem sarahGradUpdate_powersetCard_norm_sub_sq_full_batch {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ}
    (g : Fin n → H → H) (wPrev wCurr vPrev : H) :
    (Nat.choose n n : ℝ)⁻¹ *
        ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard n,
          ‖sarahGradUpdate g B wPrev wCurr vPrev - vPrev‖ ^ 2 =
      ‖TauCeti.finiteSumGrad g wCurr - TauCeti.finiteSumGrad g wPrev‖ ^ 2 := by
  have hself : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [hself, Nat.choose_self, Nat.cast_one, inv_one, one_mul, Finset.sum_singleton,
    sarahGradUpdate_univ_eq, add_sub_cancel_right]
end Combinatorial

/-! ### Conditional uniform mini-batch sampling and conditional expectation identities -/

section UniformMiniBatch

/-- A random `Finset (Fin n)`-valued mini-batch `B` is conditionally uniform of size `b` given a
sub-σ-algebra `mF ≤ m₀` if `B` is `m₀`-measurable, takes values in
`(Finset.univ : Finset (Fin n)).powersetCard b`, and every `b`-element subset `S` has conditional
probability `(Nat.choose n b : ℝ)⁻¹` given `mF` almost everywhere. -/
def IsUniformMiniBatchGiven {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (mF : MeasurableSpace Ω) {n : ℕ} (b : ℕ) (B : Ω → Finset (Fin n)) : Prop :=
  mF ≤ m₀ ∧ Measurable[m₀] B ∧ (∀ ω, B ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b) ∧
    ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
      μ[Set.indicator {ω | B ω = S} (1 : Ω → ℝ) | mF] =ᵐ[μ] fun _ ↦ (Nat.choose n b : ℝ)⁻¹
/-- Defining formula for `Papers.arxiv_2310_13251.IsUniformMiniBatchGiven`. -/
theorem isUniformMiniBatchGiven_def {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (mF : MeasurableSpace Ω) {n : ℕ} (b : ℕ) (B : Ω → Finset (Fin n)) :
    IsUniformMiniBatchGiven μ mF b B =
      (mF ≤ m₀ ∧ Measurable[m₀] B ∧ (∀ ω, B ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b) ∧
        ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
          μ[Set.indicator {ω | B ω = S} (1 : Ω → ℝ) | mF] =ᵐ[μ]
            fun _ ↦ (Nat.choose n b : ℝ)⁻¹) := rfl
/-- Characterization of `Papers.arxiv_2310_13251.IsUniformMiniBatchGiven`. -/
@[simp, grind =]
theorem isUniformMiniBatchGiven_iff {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {mF : MeasurableSpace Ω} {n b : ℕ} {B : Ω → Finset (Fin n)} :
    IsUniformMiniBatchGiven μ mF b B ↔
      mF ≤ m₀ ∧ Measurable[m₀] B ∧ (∀ ω, B ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b) ∧
        ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
          μ[Set.indicator {ω | B ω = S} (1 : Ω → ℝ) | mF] =ᵐ[μ]
            fun _ ↦ (Nat.choose n b : ℝ)⁻¹ := Iff.rfl

namespace IsUniformMiniBatchGiven
variable {Ω : Type*} {mF m₀ : MeasurableSpace Ω} {μ : Measure Ω} {n b : ℕ}
  {B : Ω → Finset (Fin n)}
/-- The conditioning σ-algebra satisfies `mF ≤ m₀`. -/
theorem le (h : IsUniformMiniBatchGiven μ mF b B) : mF ≤ m₀ := h.1
/-- The mini-batch random variable `B` is `m₀`-measurable. -/
theorem measurable (h : IsUniformMiniBatchGiven μ mF b B) : Measurable[m₀] B := h.2.1
/-- Every realization `B ω` belongs to `(Finset.univ : Finset (Fin n)).powersetCard b`. -/
theorem mem_powersetCard (h : IsUniformMiniBatchGiven μ mF b B) (ω : Ω) :
    B ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b := h.2.2.1 ω
/-- Every realization `B ω` has cardinality `b`. -/
theorem card_eq (h : IsUniformMiniBatchGiven μ mF b B) (ω : Ω) : #(B ω) = b :=
  (Finset.mem_powersetCard.mp (h.mem_powersetCard ω)).2
/-- Conditional probability of `{ω | B ω = S}` given `mF` equals `(Nat.choose n b : ℝ)⁻¹` a.e. -/
theorem condExp_indicator_ae_eq (h : IsUniformMiniBatchGiven μ mF b B)
    {S : Finset (Fin n)} (hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard b) :
    μ[Set.indicator {ω | B ω = S} (1 : Ω → ℝ) | mF] =ᵐ[μ]
      fun _ ↦ (Nat.choose n b : ℝ)⁻¹ := h.2.2.2 S hS
/-- Measurability of the event `{ω | B ω = S}` in the ambient σ-algebra `m₀`. -/
theorem measurableSet_eq (h : IsUniformMiniBatchGiven μ mF b B) (S : Finset (Fin n)) :
    MeasurableSet[m₀] {ω | B ω = S} := h.measurable (measurableSet_singleton S)
end IsUniformMiniBatchGiven

/-- Constructor for `IsUniformMiniBatchGiven` from σ-algebra independence: if `B` is independent
of `mF ≤ m₀` under a finite measure `μ` and takes every `b`-element subset of `Fin n` with
probability `(Nat.choose n b : ℝ)⁻¹`, then `IsUniformMiniBatchGiven μ mF b B`. -/
theorem isUniformMiniBatchGiven_of_indep {Ω : Type*} {mF m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {n b : ℕ} {B : Ω → Finset (Fin n)}
    (hm : mF ≤ m₀) (hB_meas : Measurable[m₀] B)
    (hB_mem : ∀ ω, B ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b)
    (hindep : ProbabilityTheory.Indep (MeasurableSpace.comap B inferInstance) mF μ)
    (hunif : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
      μ.real {ω | B ω = S} = (Nat.choose n b : ℝ)⁻¹) :
    IsUniformMiniBatchGiven μ mF b B := by
  refine ⟨hm, hB_meas, hB_mem, fun S hS ↦ ?_⟩
  let gS : Finset (Fin n) → ℝ := Set.indicator ({S} : Set (Finset (Fin n))) (1 : Finset (Fin n) → ℝ)
  have hf_sm : StronglyMeasurable[MeasurableSpace.comap B inferInstance]
      (Set.indicator {ω | B ω = S} (1 : Ω → ℝ)) := by
    rw [show Set.indicator {ω | B ω = S} (1 : Ω → ℝ) = gS ∘ B by
      ext ω; by_cases hω : B ω = S <;> simp [gS, hω]]
    exact ((stronglyMeasurable_const : StronglyMeasurable (1 : Finset (Fin n) → ℝ)).indicator
      (measurableSet_singleton S)).comp_measurable (comap_measurable B)
  have : SigmaFinite (μ.trim hm) := (isFiniteMeasure_trim hm).toSigmaFinite
  have hind := condExp_indep_eq hB_meas.comap_le hm hf_sm hindep
  have hset : {ω' | B ω' = S} = B ⁻¹' {S} := rfl
  have hint : ∫ ω, Set.indicator {ω' | B ω' = S} (1 : Ω → ℝ) ω ∂μ = (Nat.choose n b : ℝ)⁻¹ := by
    rw [hset, integral_indicator_one (hB_meas (measurableSet_singleton S)), ← hset, hunif S hS]
  filter_upwards [hind] with ω hω; simpa [hint] using hω
/-- Constructor for `IsUniformMiniBatchGiven` from `ProbabilityTheory.IndepFun`: if `B` is
independent of a measurable history `X : Ω → γ` under a finite measure `μ` and uniformly
distributed over `(Finset.univ : Finset (Fin n)).powersetCard b`, then
`IsUniformMiniBatchGiven μ (MeasurableSpace.comap X mγ) b B`. -/
theorem isUniformMiniBatchGiven_of_indepFun {Ω γ : Type*} {m₀ : MeasurableSpace Ω}
    [mγ : MeasurableSpace γ] {μ : Measure Ω} [IsFiniteMeasure μ] {n b : ℕ}
    {B : Ω → Finset (Fin n)} {X : Ω → γ} (hX : Measurable[m₀] X) (hB_meas : Measurable[m₀] B)
    (hB_mem : ∀ ω, B ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b)
    (hindep : ProbabilityTheory.IndepFun B X μ)
    (hunif : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
      μ.real {ω | B ω = S} = (Nat.choose n b : ℝ)⁻¹) :
    IsUniformMiniBatchGiven μ (MeasurableSpace.comap X mγ) b B :=
  isUniformMiniBatchGiven_of_indep hX.comap_le hB_meas hB_mem
    ((ProbabilityTheory.IndepFun_iff_Indep B X μ).mp hindep) hunif

private lemma indicator_powersetCard_sum_smul {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    {n b : ℕ} {B : Ω → Finset (Fin n)}
    (hB_mem : ∀ ω, B ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b)
    (Φ : Finset (Fin n) → Ω → E) (ω : Ω) :
    Φ (B ω) ω = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
      (Set.indicator {ω' | B ω' = S} (1 : Ω → ℝ) ω) • Φ S ω := by
  classical
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
      (Set.indicator {ω' | B ω' = S} (1 : Ω → ℝ) ω) • Φ S ω =
        if S = B ω then Φ (B ω) ω else 0 := fun S _ ↦ by
    by_cases h : S = B ω
    · subst h; simp
    · have hne : B ω ≠ S := Ne.symm h; simp [h, hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [hB_mem ω]

private lemma condExp_uniformMiniBatch_ae_eq {Ω E : Type*} {mF m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n b : ℕ} {B : Ω → Finset (Fin n)} (hB : IsUniformMiniBatchGiven μ mF b B)
    (Φ : Finset (Fin n) → Ω → E) (hΦ_meas : ∀ S, StronglyMeasurable[mF] (Φ S))
    (hΦ_int : ∀ S, Integrable (Φ S) μ) :
    μ[fun ω ↦ Φ (B ω) ω | mF] =ᵐ[μ] fun ω ↦
      (Nat.choose n b : ℝ)⁻¹ • ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard b, Φ S ω := by
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard b
  have hterm_int : ∀ S ∈ P, Integrable (Set.indicator {ω' | B ω' = S} (1 : Ω → ℝ) • Φ S) μ := by
    intro S _
    have heq : Set.indicator {ω' | B ω' = S} (1 : Ω → ℝ) • Φ S =
        Set.indicator {ω' | B ω' = S} (Φ S) := by ext ω; by_cases h : B ω = S <;> simp [h]
    rw [heq]; exact (hΦ_int S).indicator (hB.measurableSet_eq S)
  have hdecomp : (fun ω ↦ Φ (B ω) ω) =
      ∑ S ∈ P, (Set.indicator {ω' | B ω' = S} (1 : Ω → ℝ) • Φ S) := by
    ext ω; simp only [Finset.sum_apply]
    exact indicator_powersetCard_sum_smul hB.mem_powersetCard Φ ω
  have hpull : ∀ S ∈ P, μ[Set.indicator {ω' | B ω' = S} (1 : Ω → ℝ) • Φ S | mF] =ᵐ[μ]
      fun ω ↦ (Nat.choose n b : ℝ)⁻¹ • Φ S ω := fun S hS ↦ by
    have hp := condExp_smul_of_aestronglyMeasurable_right (m := mF)
      (f := Set.indicator {ω' | B ω' = S} (1 : Ω → ℝ))
      ((integrable_const (1 : ℝ)).indicator (hB.measurableSet_eq S))
      (hterm_int S hS) (hΦ_meas S).aestronglyMeasurable
    filter_upwards [hp, hB.condExp_indicator_ae_eq hS] with ω h1 h2
    rw [h1, Pi.smul_apply', h2]
  have hsum_ae : μ[fun ω ↦ Φ (B ω) ω | mF] =ᵐ[μ]
      ∑ S ∈ P, fun ω ↦ (Nat.choose n b : ℝ)⁻¹ • Φ S ω := by
    rw [hdecomp]
    refine (condExp_finsetSum hterm_int mF).trans ?_
    filter_upwards [(ae_ball_iff P.countable_toSet).mpr hpull] with ω hω
    simp only [Finset.sum_apply]; exact Finset.sum_congr rfl hω
  filter_upwards [hsum_ae] with ω hω; rw [hω, Finset.sum_apply, ← Finset.smul_sum]

private lemma stronglyMeasurable_miniBatchAvg {Ω H : Type*} {mF : MeasurableSpace Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ} {u : Fin n → Ω → H}
    (hu_meas : ∀ i, StronglyMeasurable[mF] (u i)) (S : Finset (Fin n)) :
    StronglyMeasurable[mF] (fun ω ↦ ProbabilityTheory.miniBatchAvg (fun i ↦ u i ω) S) := by
  rw [show (fun ω ↦ ProbabilityTheory.miniBatchAvg (fun i ↦ u i ω) S) =
      (#S : ℝ)⁻¹ • ∑ i ∈ S, u i by
    ext ω; simp only [ProbabilityTheory.miniBatchAvg_def, Pi.smul_apply, Finset.sum_apply]]
  exact (Finset.stronglyMeasurable_sum S fun i _ ↦ hu_meas i).const_smul (#S : ℝ)⁻¹

private lemma memLp_miniBatchAvg {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ} {u : Fin n → Ω → H}
    (hu_L2 : ∀ i, MemLp (u i) 2 μ) (S : Finset (Fin n)) :
    MemLp (fun ω ↦ ProbabilityTheory.miniBatchAvg (fun i ↦ u i ω) S) 2 μ := by
  rw [show (fun ω ↦ ProbabilityTheory.miniBatchAvg (fun i ↦ u i ω) S) =
      (#S : ℝ)⁻¹ • fun ω ↦ ∑ i ∈ S, u i ω by
    ext ω; simp only [ProbabilityTheory.miniBatchAvg_def, Pi.smul_apply]]
  exact (memLp_finsetSum S fun i _ ↦ hu_L2 i).const_smul (#S : ℝ)⁻¹

private lemma stronglyMeasurable_finiteSumGrad {Ω H : Type*} {mF : MeasurableSpace Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ} {g : Fin n → H → H} {w : Ω → H}
    (hg_meas : ∀ i, StronglyMeasurable[mF] (fun ω ↦ g i (w ω))) :
    StronglyMeasurable[mF] (fun ω ↦ TauCeti.finiteSumGrad g (w ω)) := by
  rw [show (fun ω ↦ TauCeti.finiteSumGrad g (w ω)) = (n : ℝ)⁻¹ • ∑ i : Fin n, fun ω ↦ g i (w ω) by
    ext ω; simp only [TauCeti.finiteSumGrad_def, Pi.smul_apply, Finset.sum_apply]]
  exact (Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ hg_meas i).const_smul _

private lemma memLp_finiteSumGrad {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ} {g : Fin n → H → H} {w : Ω → H}
    (hg_L2 : ∀ i, MemLp (fun ω ↦ g i (w ω)) 2 μ) :
    MemLp (fun ω ↦ TauCeti.finiteSumGrad g (w ω)) 2 μ := by
  rw [show (fun ω ↦ TauCeti.finiteSumGrad g (w ω)) = (n : ℝ)⁻¹ • fun ω ↦ ∑ i : Fin n, g i (w ω) by
    ext ω; simp only [TauCeti.finiteSumGrad_def, Pi.smul_apply]]
  exact (memLp_finsetSum Finset.univ fun i _ ↦ hg_L2 i).const_smul (n : ℝ)⁻¹

/-- Conditional unbiasedness of the mini-batch SARAH increment on a real Banach space: if `B` is
conditionally uniform of size `b` (`1 ≤ b ≤ n`) given `mF`, and each component gradient difference
`g i (wCurr ·) - g i (wPrev ·)` is strongly `mF`-measurable and `μ`-integrable, then
`μ[sarahGradUpdate g (B ·) (wPrev ·) (wCurr ·) (vPrev ·) - vPrev · | mF] =ᵐ[μ]
finiteSumGrad g (wCurr ·) - finiteSumGrad g (wPrev ·)`. -/
theorem condExp_sarahGradUpdate_sub_ae_eq {Ω H : Type*} {mF m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    {g : Fin n → H → H} {B : Ω → Finset (Fin n)} {wPrev wCurr vPrev : Ω → H}
    (hB : IsUniformMiniBatchGiven μ mF b B)
    (hg_meas : ∀ i, StronglyMeasurable[mF] (fun ω ↦ g i (wCurr ω) - g i (wPrev ω)))
    (hg_int : ∀ i, Integrable (fun ω ↦ g i (wCurr ω) - g i (wPrev ω)) μ) :
    μ[fun ω ↦ sarahGradUpdate g (B ω) (wPrev ω) (wCurr ω) (vPrev ω) - vPrev ω | mF] =ᵐ[μ]
      fun ω ↦ TauCeti.finiteSumGrad g (wCurr ω) - TauCeti.finiteSumGrad g (wPrev ω) := by
  let Φ : Finset (Fin n) → Ω → H :=
    fun S ω ↦ sarahGradUpdate g S (wPrev ω) (wCurr ω) (vPrev ω) - vPrev ω
  have hΦ_eq : ∀ S, Φ S = fun ω ↦
      ProbabilityTheory.miniBatchAvg (fun i ↦ g i (wCurr ω) - g i (wPrev ω)) S :=
    fun S ↦ funext fun ω ↦ sarahGradUpdate_sub_self ..
  have havg := condExp_uniformMiniBatch_ae_eq hB Φ
    (fun S ↦ by rw [hΦ_eq S]; exact stronglyMeasurable_miniBatchAvg hg_meas S)
    (fun S ↦ by
      rw [show Φ S = fun ω ↦ (#S : ℝ)⁻¹ • ∑ i ∈ S, (g i (wCurr ω) - g i (wPrev ω)) by
        rw [hΦ_eq S]; ext ω; rw [ProbabilityTheory.miniBatchAvg_def]]
      exact (integrable_finsetSum S fun i _ ↦ hg_int i).smul (#S : ℝ)⁻¹)
  filter_upwards [havg] with ω hω
  rw [hω]; exact sarahGradUpdate_powersetCard_avg_eq hb1 hbn g (wPrev ω) (wCurr ω) (vPrev ω)
/-- Conditional second-moment identity for the mini-batch SARAH increment on any real inner
product space (`1 ≤ b ≤ n`, `2 ≤ n`). -/
theorem condExp_norm_sarahGradUpdate_sub_sq_ae_eq {Ω H : Type*} {mF m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn2 : 2 ≤ n)
    {g : Fin n → H → H} {B : Ω → Finset (Fin n)} {wPrev wCurr vPrev : Ω → H}
    (hB : IsUniformMiniBatchGiven μ mF b B)
    (hg_meas : ∀ i, StronglyMeasurable[mF] (fun ω ↦ g i (wCurr ω) - g i (wPrev ω)))
    (hg_sq : ∀ i, Integrable (fun ω ↦ ‖g i (wCurr ω) - g i (wPrev ω)‖ ^ 2) μ) :
    μ[fun ω ↦ ‖sarahGradUpdate g (B ω) (wPrev ω) (wCurr ω) (vPrev ω) - vPrev ω‖ ^ 2 | mF] =ᵐ[μ]
      fun ω ↦
        ((n : ℝ) * (b - 1 : ℝ)) / ((b : ℝ) * (n - 1 : ℝ)) *
          ‖TauCeti.finiteSumGrad g (wCurr ω) - TauCeti.finiteSumGrad g (wPrev ω)‖ ^ 2 +
        ((n - b : ℝ) / ((b : ℝ) * (n - 1 : ℝ))) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i (wCurr ω) - g i (wPrev ω)‖ ^ 2) := by
  have hg_L2 : ∀ i, MemLp (fun ω ↦ g i (wCurr ω) - g i (wPrev ω)) 2 μ := fun i ↦
    (memLp_two_iff_integrable_sq_norm ((hg_meas i).mono hB.le).aestronglyMeasurable).mpr (hg_sq i)
  let φ : Finset (Fin n) → Ω → ℝ :=
    fun S ω ↦ ‖sarahGradUpdate g S (wPrev ω) (wCurr ω) (vPrev ω) - vPrev ω‖ ^ 2
  have hφ_eq : ∀ S, φ S = fun ω ↦
      ‖ProbabilityTheory.miniBatchAvg (fun i ↦ g i (wCurr ω) - g i (wPrev ω)) S‖ ^ 2 :=
    fun S ↦ funext fun ω ↦ by simp only [φ, sarahGradUpdate_sub_self]
  have havg := condExp_uniformMiniBatch_ae_eq hB φ
    (fun S ↦ by rw [hφ_eq S]; exact (stronglyMeasurable_miniBatchAvg hg_meas S).norm.pow 2)
    (fun S ↦ by rw [hφ_eq S]; exact (memLp_miniBatchAvg hg_L2 S).integrable_norm_pow (by norm_num))
  filter_upwards [havg] with ω hω
  rw [hω, smul_eq_mul]
  exact sarahGradUpdate_powersetCard_norm_sub_sq_eq hb1 hbn hn2 g (wPrev ω) (wCurr ω) (vPrev ω)
/-- Unconditional expectation second-moment identity for the mini-batch SARAH increment on any
real inner product space (`1 ≤ b ≤ n`, `2 ≤ n`). -/
theorem integral_norm_sarahGradUpdate_sub_sq_eq {Ω H : Type*} {mF m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn2 : 2 ≤ n)
    {g : Fin n → H → H} {B : Ω → Finset (Fin n)} {wPrev wCurr vPrev : Ω → H}
    (hB : IsUniformMiniBatchGiven μ mF b B)
    (hg_meas : ∀ i, StronglyMeasurable[mF] (fun ω ↦ g i (wCurr ω) - g i (wPrev ω)))
    (hg_sq : ∀ i, Integrable (fun ω ↦ ‖g i (wCurr ω) - g i (wPrev ω)‖ ^ 2) μ) :
    ∫ ω, ‖sarahGradUpdate g (B ω) (wPrev ω) (wCurr ω) (vPrev ω) - vPrev ω‖ ^ 2 ∂μ =
      ((n : ℝ) * (b - 1 : ℝ)) / ((b : ℝ) * (n - 1 : ℝ)) *
        (∫ ω, ‖TauCeti.finiteSumGrad g (wCurr ω) - TauCeti.finiteSumGrad g (wPrev ω)‖ ^ 2 ∂μ) +
      ((n - b : ℝ) / ((b : ℝ) * (n - 1 : ℝ))) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖g i (wCurr ω) - g i (wPrev ω)‖ ^ 2 ∂μ) := by
  have : SigmaFinite (μ.trim hB.le) := (isFiniteMeasure_trim hB.le).toSigmaFinite
  have hg_L2 : ∀ i, MemLp (fun ω ↦ g i (wCurr ω) - g i (wPrev ω)) 2 μ := fun i ↦
    (memLp_two_iff_integrable_sq_norm ((hg_meas i).mono hB.le).aestronglyMeasurable).mpr (hg_sq i)
  have hgrad_sq : Integrable
      (fun ω ↦ ‖TauCeti.finiteSumGrad g (wCurr ω) - TauCeti.finiteSumGrad g (wPrev ω)‖ ^ 2) μ := by
    rw [show (fun ω ↦ ‖TauCeti.finiteSumGrad g (wCurr ω) - TauCeti.finiteSumGrad g (wPrev ω)‖ ^ 2) =
        fun ω ↦ ‖ProbabilityTheory.miniBatchAvg (fun i ↦ g i (wCurr ω) - g i (wPrev ω))
          Finset.univ‖ ^ 2 from funext fun ω ↦ by rw [miniBatchAvg_univ_grad_sub]]
    exact (memLp_miniBatchAvg hg_L2 Finset.univ).integrable_norm_pow (by norm_num)
  have havg_sq : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i (wCurr ω) - g i (wPrev ω)‖ ^ 2)
      μ := (integrable_finsetSum Finset.univ fun i _ ↦ hg_sq i).const_mul _
  rw [← integral_condExp hB.le,
    integral_congr_ae (condExp_norm_sarahGradUpdate_sub_sq_ae_eq hb1 hbn hn2 hB hg_meas hg_sq),
    integral_add (hgrad_sq.const_mul _) (havg_sq.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ hg_sq i]
end UniformMiniBatch

/-! ### Average-smoothness regularity and one-step variance increment bounds -/

section AvgSmoothOneStep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Under `HasAvgSmoothGrad L f g`, every component gradient `g i` satisfies the global Lipschitz
bound `‖g i x - g i y‖ ≤ Real.sqrt n * L * ‖x - y‖`. -/
theorem HasAvgSmoothGrad.norm_grad_sub_le {n : ℕ} {L : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (h : HasAvgSmoothGrad L f g) (i : Fin n) (x y : H) :
    ‖g i x - g i y‖ ≤ Real.sqrt n * L * ‖x - y‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Fin.pos i)
  have hsingle : ‖g i x - g i y‖ ^ 2 ≤ ∑ j : Fin n, ‖g j x - g j y‖ ^ 2 :=
    Finset.single_le_sum (f := fun j : Fin n ↦ ‖g j x - g j y‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hsum : ∑ j : Fin n, ‖g j x - g j y‖ ^ 2 ≤ (n : ℝ) * (L ^ 2 * ‖x - y‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left (h.avg_lipschitz_sq x y) hn_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
  have hsq : ‖g i x - g i y‖ ^ 2 ≤ (Real.sqrt n * L * ‖x - y‖) ^ 2 := by
    calc ‖g i x - g i y‖ ^ 2 ≤ (n : ℝ) * (L ^ 2 * ‖x - y‖ ^ 2) := hsingle.trans hsum
      _ = (Real.sqrt n) ^ 2 * (L ^ 2 * ‖x - y‖ ^ 2) := by rw [Real.sq_sqrt hn_pos.le]
      _ = (Real.sqrt n * L * ‖x - y‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by have := h.nonneg; positivity)
/-- Under `HasAvgSmoothGrad L f g`, every component gradient `g i : H → H` is continuous. -/
theorem HasAvgSmoothGrad.continuous_grad {n : ℕ} {L : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (h : HasAvgSmoothGrad L f g) (i : Fin n) : Continuous (g i) := by
  rw [Metric.continuous_iff]; intro x ε hε
  have hC : 0 < Real.sqrt n * L + 1 := by have := h.nonneg; positivity
  refine ⟨ε / (Real.sqrt n * L + 1), div_pos hε hC, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  calc ‖g i y - g i x‖ ≤ Real.sqrt n * L * ‖y - x‖ := h.norm_grad_sub_le i y x
    _ ≤ (Real.sqrt n * L + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (Real.sqrt n * L + 1) * (ε / (Real.sqrt n * L + 1)) := mul_lt_mul_of_pos_left hy hC
    _ = ε := mul_div_cancel₀ ε hC.ne'
/-- Under `HasAvgSmoothGrad L f g` on a finite measure space, composing a component gradient `g i`
with an `L²` random vector `w` yields an `L²` random vector. -/
theorem HasAvgSmoothGrad.memLp_grad_comp {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} {L : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (h : HasAvgSmoothGrad L f g) (i : Fin n) {w : Ω → H} (hw : MemLp w 2 μ) :
    MemLp (fun ω ↦ g i (w ω)) 2 μ := by
  refine ((hw.norm.const_mul (Real.sqrt n * L)).add (memLp_const ‖g i 0‖)).mono'
    ((h.continuous_grad i).comp_aestronglyMeasurable hw.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  calc ‖g i (w ω)‖ = ‖(g i (w ω) - g i 0) + g i 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖g i (w ω) - g i 0‖ + ‖g i 0‖ := norm_add_le _ _
    _ ≤ Real.sqrt n * L * ‖w ω - 0‖ + ‖g i 0‖ := add_le_add_left (h.norm_grad_sub_le i (w ω) 0) _
    _ = Real.sqrt n * L * ‖w ω‖ + ‖g i 0‖ := by rw [sub_zero]

/-- Adaptedness of a SARAH gradient sequence from adapted iterates and adapted mini-batches: if
`g i (w j ·)` is `ℱ j`-measurable for `j ≤ m`, `v 0 = finiteSumGrad g (w 0 ·)`, and each batch
`B (j + 1)` takes values in `powersetCard b` and is `ℱ (j + 2)`-measurable for `j + 1 < m`, then
`v j` is strongly `ℱ (j + 1)`-measurable for every `j < m`. -/
theorem stronglyMeasurable_sarah_of_measurable_batch {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m₀} {n b m : ℕ} {g : Fin n → H → H} {w v : ℕ → Ω → H}
    {B : ℕ → Ω → Finset (Fin n)}
    (hg_meas : ∀ j ≤ m, ∀ i, StronglyMeasurable[ℱ j] (fun ω ↦ g i (w j ω)))
    (hB_mem : ∀ j < m, ∀ ω, B (j + 1) ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b)
    (hB_meas : ∀ j, j + 1 < m → Measurable[ℱ (j + 2)] (B (j + 1)))
    (hv0 : ∀ ω, v 0 ω = TauCeti.finiteSumGrad g (w 0 ω))
    (hv_step : ∀ j < m, ∀ ω,
      v (j + 1) ω = sarahGradUpdate g (B (j + 1) ω) (w j ω) (w (j + 1) ω) (v j ω)) :
    ∀ j < m, StronglyMeasurable[ℱ (j + 1)] (v j) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [show v 0 = fun ω ↦ TauCeti.finiteSumGrad g (w 0 ω) from funext hv0]
    exact (stronglyMeasurable_finiteSumGrad (hg_meas 0 (Nat.zero_le m))).mono
      (ℱ.mono (Nat.zero_le 1))
  | succ j ih =>
    intro hj
    let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard b
    have hj_lt : j < m := Nat.lt_of_succ_lt hj
    have hdecomp : v (j + 1) =
        (∑ S ∈ P, Set.indicator {ω' | B (j + 1) ω' = S} (1 : Ω → ℝ) •
          fun ω ↦ ProbabilityTheory.miniBatchAvg (fun i ↦ g i (w (j + 1) ω) - g i (w j ω)) S) +
        v j := by
      ext ω; simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply']
      rw [hv_step j hj_lt ω, sarahGradUpdate_eq_sub_add]; congr 1
      exact indicator_powersetCard_sum_smul (hB_mem j hj_lt)
        (fun S ω' ↦ ProbabilityTheory.miniBatchAvg (fun i ↦ g i (w (j + 1) ω') - g i (w j ω')) S) ω
    rw [hdecomp]
    refine StronglyMeasurable.add ?_ ((ih hj_lt).mono (ℱ.mono (Nat.le_succ (j + 1))))
    refine Finset.stronglyMeasurable_sum P fun S _ ↦
      ((stronglyMeasurable_const : StronglyMeasurable[ℱ (j + 2)] (1 : Ω → ℝ)).indicator
        (hB_meas j hj (measurableSet_singleton S))).smul (stronglyMeasurable_miniBatchAvg (fun i ↦
          ((hg_meas (j + 1) hj.le i).mono (ℱ.mono (Nat.le_succ (j + 1)))).sub
            ((hg_meas j hj_lt.le i).mono (ℱ.mono (by omega)))) S)

private lemma fpc_coeff_nonneg {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn2 : 2 ≤ n) :
    0 ≤ (n - b : ℝ) / ((b : ℝ) * (n - 1 : ℝ)) := by
  have hn1 : (0 : ℝ) < (n - 1 : ℝ) := sub_pos.2 (by exact_mod_cast (by omega : 1 < n))
  exact div_nonneg (sub_nonneg.2 (by exact_mod_cast hbn)) (mul_pos (Nat.cast_pos.2 hb1) hn1).le

private lemma var_coeff_nonneg {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn2 : 2 ≤ n) (L γ : ℝ) :
    0 ≤ ((n - b : ℝ) * L ^ 2 * γ ^ 2) / ((b : ℝ) * (n - 1 : ℝ)) := by
  have := fpc_coeff_nonneg hb1 hbn hn2
  rw [show ((n - b : ℝ) * L ^ 2 * γ ^ 2) / ((b : ℝ) * (n - 1 : ℝ)) =
      ((n - b : ℝ) / ((b : ℝ) * (n - 1 : ℝ))) * (L ^ 2 * γ ^ 2) by ring]; positivity

/-- One-step SARAH variance increment bound under `L`-average smoothness (`1 ≤ b ≤ n`, `2 ≤ n`):
`∫ ‖vCurr - vPrev‖² - ∫ ‖∇f(wCurr) - ∇f(wPrev)‖²` is bounded by
`((n - b) * L² / (b * (n - 1))) * ∫ ‖wCurr - wPrev‖²`. -/
theorem integral_norm_sarahGradUpdate_sub_sq_sub_le {Ω : Type*} {mF m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {n b : ℕ} {L : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
    {B : Ω → Finset (Fin n)} {wPrev wCurr vPrev : Ω → H}
    (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn2 : 2 ≤ n) (hSmooth : HasAvgSmoothGrad L f g)
    (hB : IsUniformMiniBatchGiven μ mF b B)
    (hwPrev : StronglyMeasurable[mF] wPrev) (hwCurr : StronglyMeasurable[mF] wCurr)
    (hstep_sq : Integrable (fun ω ↦ ‖wCurr ω - wPrev ω‖ ^ 2) μ) :
    (∫ ω, ‖sarahGradUpdate g (B ω) (wPrev ω) (wCurr ω) (vPrev ω) - vPrev ω‖ ^ 2 ∂μ) -
        ∫ ω, ‖TauCeti.finiteSumGrad g (wCurr ω) - TauCeti.finiteSumGrad g (wPrev ω)‖ ^ 2 ∂μ ≤
      (((n - b : ℝ) * L ^ 2) / ((b : ℝ) * (n - 1 : ℝ))) *
        ∫ ω, ‖wCurr ω - wPrev ω‖ ^ 2 ∂μ := by
  have hg_meas : ∀ i, StronglyMeasurable[mF] (fun ω ↦ g i (wCurr ω) - g i (wPrev ω)) := fun i ↦
    ((hSmooth.continuous_grad i).comp_stronglyMeasurable hwCurr).sub
      ((hSmooth.continuous_grad i).comp_stronglyMeasurable hwPrev)
  have hg_sq : ∀ i, Integrable (fun ω ↦ ‖g i (wCurr ω) - g i (wPrev ω)‖ ^ 2) μ := fun i ↦ by
    refine (hstep_sq.const_mul ((n : ℝ) * L ^ 2)).mono'
      (((hg_meas i).mono hB.le).norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall
        fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖g i (wCurr ω) - g i (wPrev ω)‖ ^ 2
        ≤ (Real.sqrt n * L * ‖wCurr ω - wPrev ω‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hSmooth.norm_grad_sub_le i (wCurr ω) (wPrev ω)) 2
      _ = (Real.sqrt n) ^ 2 * L ^ 2 * ‖wCurr ω - wPrev ω‖ ^ 2 := by ring
      _ = (n : ℝ) * L ^ 2 * ‖wCurr ω - wPrev ω‖ ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  have heq := integral_norm_sarahGradUpdate_sub_sq_eq (vPrev := vPrev) hb1 hbn hn2 hB hg_meas hg_sq
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n - 1 : ℝ) ≠ 0 := sub_ne_zero.2 (ne_of_gt (by exact_mod_cast (by omega : 1 < n)))
  have hfpc_nonneg := fpc_coeff_nonneg hb1 hbn hn2
  have hsub_coeff : ((n : ℝ) * (b - 1 : ℝ)) / ((b : ℝ) * (n - 1 : ℝ)) - 1 =
      -((n - b : ℝ) / ((b : ℝ) * (n - 1 : ℝ))) := by field_simp [hb_ne, hn1_ne]; ring
  have hA_nonneg : 0 ≤ ∫ ω,
      ‖TauCeti.finiteSumGrad g (wCurr ω) - TauCeti.finiteSumGrad g (wPrev ω)‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have havg_le : (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖g i (wCurr ω) - g i (wPrev ω)‖ ^ 2 ∂μ ≤
      L ^ 2 * ∫ ω, ‖wCurr ω - wPrev ω‖ ^ 2 ∂μ := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hg_sq i, ← integral_const_mul,
      ← integral_const_mul]
    exact integral_mono ((integrable_finsetSum Finset.univ fun i _ ↦ hg_sq i).const_mul _)
      (hstep_sq.const_mul _) fun ω ↦ hSmooth.avg_lipschitz_sq (wCurr ω) (wPrev ω)
  calc (∫ ω, ‖sarahGradUpdate g (B ω) (wPrev ω) (wCurr ω) (vPrev ω) - vPrev ω‖ ^ 2 ∂μ) -
        ∫ ω, ‖TauCeti.finiteSumGrad g (wCurr ω) - TauCeti.finiteSumGrad g (wPrev ω)‖ ^ 2 ∂μ
      = (((n : ℝ) * (b - 1 : ℝ)) / ((b : ℝ) * (n - 1 : ℝ)) - 1) *
          (∫ ω, ‖TauCeti.finiteSumGrad g (wCurr ω) - TauCeti.finiteSumGrad g (wPrev ω)‖ ^ 2 ∂μ) +
        ((n - b : ℝ) / ((b : ℝ) * (n - 1 : ℝ))) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖g i (wCurr ω) - g i (wPrev ω)‖ ^ 2 ∂μ) := by
        rw [heq]; ring
    _ ≤ ((n - b : ℝ) / ((b : ℝ) * (n - 1 : ℝ))) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖g i (wCurr ω) - g i (wPrev ω)‖ ^ 2 ∂μ) := by
        rw [hsub_coeff]; nlinarith
    _ ≤ ((n - b : ℝ) / ((b : ℝ) * (n - 1 : ℝ))) * (L ^ 2 * ∫ ω, ‖wCurr ω - wPrev ω‖ ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left havg_le hfpc_nonneg
    _ = (((n - b : ℝ) * L ^ 2) / ((b : ℝ) * (n - 1 : ℝ))) * ∫ ω, ‖wCurr ω - wPrev ω‖ ^ 2 ∂μ := by
        ring
/-- One-step SARAH variance increment bound along a Nesterov momentum step
`wCurr ω = scgMomentumStep γ (wPrev ω) (y ω)` under `L`-average smoothness (`1 ≤ b ≤ n`, `2 ≤ n`).
-/
theorem integral_norm_sarahGradUpdate_sub_sq_sub_le_of_momentum {Ω : Type*}
    {mF m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {n b : ℕ} {L γ : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
    {B : Ω → Finset (Fin n)} {wPrev wCurr y vPrev : Ω → H}
    (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn2 : 2 ≤ n) (hSmooth : HasAvgSmoothGrad L f g)
    (hB : IsUniformMiniBatchGiven μ mF b B)
    (hwPrev : StronglyMeasurable[mF] wPrev) (hwCurr : StronglyMeasurable[mF] wCurr)
    (hmom : ∀ ω, wCurr ω = scgMomentumStep γ (wPrev ω) (y ω))
    (hy_sq : Integrable (fun ω ↦ ‖y ω - wPrev ω‖ ^ 2) μ) :
    (∫ ω, ‖sarahGradUpdate g (B ω) (wPrev ω) (wCurr ω) (vPrev ω) - vPrev ω‖ ^ 2 ∂μ) -
        ∫ ω, ‖TauCeti.finiteSumGrad g (wCurr ω) - TauCeti.finiteSumGrad g (wPrev ω)‖ ^ 2 ∂μ ≤
      (((n - b : ℝ) * L ^ 2 * γ ^ 2) / ((b : ℝ) * (n - 1 : ℝ))) *
        ∫ ω, ‖y ω - wPrev ω‖ ^ 2 ∂μ := by
  have hnorm : (fun ω ↦ ‖wCurr ω - wPrev ω‖ ^ 2) = fun ω ↦ γ ^ 2 * ‖y ω - wPrev ω‖ ^ 2 := by
    ext ω; rw [hmom ω, scgMomentumStep_sub_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h1 := integral_norm_sarahGradUpdate_sub_sq_sub_le (vPrev := vPrev)
    hb1 hbn hn2 hSmooth hB hwPrev hwCurr (by rw [hnorm]; exact hy_sq.const_mul (γ ^ 2))
  rw [hnorm, integral_const_mul] at h1
  calc _ ≤ (((n - b : ℝ) * L ^ 2) / ((b : ℝ) * (n - 1 : ℝ))) *
          (γ ^ 2 * ∫ ω, ‖y ω - wPrev ω‖ ^ 2 ∂μ) := h1
    _ = (((n - b : ℝ) * L ^ 2 * γ ^ 2) / ((b : ℝ) * (n - 1 : ℝ))) *
          ∫ ω, ‖y ω - wPrev ω‖ ^ 2 ∂μ := by ring
end AvgSmoothOneStep

/-! ### SARAH martingale error identity, double-sum bounds, and epoch error sums -/

section SarahVarianceRecursion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma memLp_sarahGradUpdate_sub {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {n b : ℕ} {g : Fin n → H → H} {B : Ω → Finset (Fin n)} {wPrev wCurr vPrev : Ω → H}
    (hB_meas : Measurable[m₀] B)
    (hB_mem : ∀ ω, B ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b)
    (hg_L2 : ∀ i, MemLp (fun ω ↦ g i (wCurr ω) - g i (wPrev ω)) 2 μ) :
    MemLp (fun ω ↦ sarahGradUpdate g (B ω) (wPrev ω) (wCurr ω) (vPrev ω) - vPrev ω) 2 μ := by
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard b
  rw [show (fun ω ↦ sarahGradUpdate g (B ω) (wPrev ω) (wCurr ω) (vPrev ω) - vPrev ω) =
      fun ω ↦ ∑ S ∈ P, Set.indicator {ω' | B ω' = S} (fun ω' ↦
        ProbabilityTheory.miniBatchAvg (fun i ↦ g i (wCurr ω') - g i (wPrev ω')) S) ω by
    ext ω
    rw [indicator_powersetCard_sum_smul hB_mem
      (fun S ω' ↦ sarahGradUpdate g S (wPrev ω') (wCurr ω') (vPrev ω') - vPrev ω') ω]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hω : B ω = S <;> simp [hω, sarahGradUpdate_sub_self]]
  exact memLp_finsetSum P fun S _ ↦
    (memLp_miniBatchAvg hg_L2 S).indicator (hB_meas (measurableSet_singleton S)).nullMeasurableSet

private lemma integral_inner_sarah_increment_eq_zero {Ω : Type*} {mF m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    {g : Fin n → H → H} {B : Ω → Finset (Fin n)} {wPrev wCurr vPrev U : Ω → H}
    (hB : IsUniformMiniBatchGiven μ mF b B)
    (hg_meas : ∀ i, StronglyMeasurable[mF] (fun ω ↦ g i (wCurr ω) - g i (wPrev ω)))
    (hg_L2 : ∀ i, MemLp (fun ω ↦ g i (wCurr ω) - g i (wPrev ω)) 2 μ)
    (hU_meas : StronglyMeasurable[mF] U) (hU_L2 : MemLp U 2 μ) :
    ∫ ω, ⟪U ω,
      (TauCeti.finiteSumGrad g (wCurr ω) - TauCeti.finiteSumGrad g (wPrev ω)) -
        (sarahGradUpdate g (B ω) (wPrev ω) (wCurr ω) (vPrev ω) - vPrev ω)⟫_ℝ ∂μ = 0 := by
  let ψ : Finset (Fin n) → Ω → ℝ :=
    fun S ω ↦ ⟪U ω, sarahGradUpdate g S (wPrev ω) (wCurr ω) (vPrev ω) - vPrev ω⟫_ℝ
  have hΦ_eq : ∀ S, (fun ω ↦ sarahGradUpdate g S (wPrev ω) (wCurr ω) (vPrev ω) - vPrev ω) =
      fun ω ↦ ProbabilityTheory.miniBatchAvg (fun i ↦ g i (wCurr ω) - g i (wPrev ω)) S :=
    fun S ↦ funext fun ω ↦ sarahGradUpdate_sub_self ..
  have hcond_v : μ[fun ω ↦ ψ (B ω) ω | mF] =ᵐ[μ]
      fun ω ↦ ⟪U ω, TauCeti.finiteSumGrad g (wCurr ω) - TauCeti.finiteSumGrad g (wPrev ω)⟫_ℝ := by
    have havg := condExp_uniformMiniBatch_ae_eq hB ψ
      (fun S ↦ hU_meas.inner (by rw [hΦ_eq S]; exact stronglyMeasurable_miniBatchAvg hg_meas S))
      (fun S ↦ memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hU_L2
        (by rw [hΦ_eq S]; exact memLp_miniBatchAvg hg_L2 S)))
    filter_upwards [havg] with ω hω
    rw [hω, smul_eq_mul]; simp only [ψ, ← inner_sum, ← real_inner_smul_right]
    rw [sarahGradUpdate_powersetCard_avg_eq hb1 hbn g (wPrev ω) (wCurr ω) (vPrev ω)]
  have hΔg_L2 :
      MemLp (fun ω ↦ TauCeti.finiteSumGrad g (wCurr ω) - TauCeti.finiteSumGrad g (wPrev ω)) 2 μ :=
    by
    rw [show (fun ω ↦ TauCeti.finiteSumGrad g (wCurr ω) - TauCeti.finiteSumGrad g (wPrev ω)) =
        fun ω ↦ ProbabilityTheory.miniBatchAvg (fun i ↦ g i (wCurr ω) - g i (wPrev ω))
          Finset.univ from funext fun ω ↦ (miniBatchAvg_univ_grad_sub ..).symm]
    exact memLp_miniBatchAvg hg_L2 Finset.univ
  have hinner_g : Integrable
      (fun ω ↦ ⟪U ω, TauCeti.finiteSumGrad g (wCurr ω) - TauCeti.finiteSumGrad g (wPrev ω)⟫_ℝ) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hU_L2 hΔg_L2)
  have hinner_v : Integrable (fun ω ↦ ψ (B ω) ω) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hU_L2
      (memLp_sarahGradUpdate_sub hB.measurable hB.mem_powersetCard hg_L2))
  have : SigmaFinite (μ.trim hB.le) := (isFiniteMeasure_trim hB.le).toSigmaFinite
  have heq_int : ∫ ω, ψ (B ω) ω ∂μ =
      ∫ ω, ⟪U ω, TauCeti.finiteSumGrad g (wCurr ω) - TauCeti.finiteSumGrad g (wPrev ω)⟫_ℝ ∂μ := by
    rw [← integral_condExp hB.le, integral_congr_ae hcond_v]
  simp_rw [show ∀ ω, ⟪U ω, (TauCeti.finiteSumGrad g (wCurr ω) - TauCeti.finiteSumGrad g (wPrev ω)) -
      (sarahGradUpdate g (B ω) (wPrev ω) (wCurr ω) (vPrev ω) - vPrev ω)⟫_ℝ =
    ⟪U ω, TauCeti.finiteSumGrad g (wCurr ω) - TauCeti.finiteSumGrad g (wPrev ω)⟫_ℝ - ψ (B ω) ω from
      fun ω ↦ inner_sub_right _ _ _]
  rw [integral_sub hinner_g hinner_v, heq_int, sub_self]

/-- Exact one-step SARAH estimation-error variance recursion on any real inner product space
(`1 ≤ b ≤ n`): `∫ ‖∇f(wCurr) - vCurr‖²` equals
`∫ ‖∇f(wPrev) - vPrev‖² + (∫ ‖vCurr - vPrev‖² - ∫ ‖∇f(wCurr) - ∇f(wPrev)‖²)`. -/
theorem integral_norm_grad_sub_sarah_succ_sq_eq {Ω : Type*} {mF m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    {g : Fin n → H → H} {B : Ω → Finset (Fin n)} {wPrev wCurr vPrev : Ω → H}
    (hB : IsUniformMiniBatchGiven μ mF b B)
    (hgPrev_meas : ∀ i, StronglyMeasurable[mF] (fun ω ↦ g i (wPrev ω)))
    (hgCurr_meas : ∀ i, StronglyMeasurable[mF] (fun ω ↦ g i (wCurr ω)))
    (hgPrev_L2 : ∀ i, MemLp (fun ω ↦ g i (wPrev ω)) 2 μ)
    (hgCurr_L2 : ∀ i, MemLp (fun ω ↦ g i (wCurr ω)) 2 μ)
    (hvPrev_meas : StronglyMeasurable[mF] vPrev) (hvPrev_L2 : MemLp vPrev 2 μ) :
    ∫ ω, ‖TauCeti.finiteSumGrad g (wCurr ω) -
        sarahGradUpdate g (B ω) (wPrev ω) (wCurr ω) (vPrev ω)‖ ^ 2 ∂μ =
      (∫ ω, ‖TauCeti.finiteSumGrad g (wPrev ω) - vPrev ω‖ ^ 2 ∂μ) +
        ((∫ ω, ‖sarahGradUpdate g (B ω) (wPrev ω) (wCurr ω) (vPrev ω) - vPrev ω‖ ^ 2 ∂μ) -
          ∫ ω, ‖TauCeti.finiteSumGrad g (wCurr ω) - TauCeti.finiteSumGrad g (wPrev ω)‖ ^ 2 ∂μ) := by
  let X : Ω → H := fun ω ↦ TauCeti.finiteSumGrad g (wPrev ω) - vPrev ω
  let Δg : Ω → H := fun ω ↦ TauCeti.finiteSumGrad g (wCurr ω) - TauCeti.finiteSumGrad g (wPrev ω)
  let Δv : Ω → H := fun ω ↦ sarahGradUpdate g (B ω) (wPrev ω) (wCurr ω) (vPrev ω) - vPrev ω
  let Y : Ω → H := fun ω ↦ Δg ω - Δv ω
  have hg_meas : ∀ i, StronglyMeasurable[mF] (fun ω ↦ g i (wCurr ω) - g i (wPrev ω)) :=
    fun i ↦ (hgCurr_meas i).sub (hgPrev_meas i)
  have hg_L2 : ∀ i, MemLp (fun ω ↦ g i (wCurr ω) - g i (wPrev ω)) 2 μ :=
    fun i ↦ (hgCurr_L2 i).sub (hgPrev_L2 i)
  have hX_meas : StronglyMeasurable[mF] X :=
    (stronglyMeasurable_finiteSumGrad hgPrev_meas).sub hvPrev_meas
  have hX_L2 : MemLp X 2 μ := (memLp_finiteSumGrad hgPrev_L2).sub hvPrev_L2
  have hΔg_meas : StronglyMeasurable[mF] Δg :=
    (stronglyMeasurable_finiteSumGrad hgCurr_meas).sub
      (stronglyMeasurable_finiteSumGrad hgPrev_meas)
  have hΔg_L2 : MemLp Δg 2 μ := (memLp_finiteSumGrad hgCurr_L2).sub (memLp_finiteSumGrad hgPrev_L2)
  have hY_L2 : MemLp Y 2 μ :=
    hΔg_L2.sub (memLp_sarahGradUpdate_sub hB.measurable hB.mem_powersetCard hg_L2)
  have hpyth : ∀ {U : Ω → H} (hU_meas : StronglyMeasurable[mF] U) (hU_L2 : MemLp U 2 μ),
      ∫ ω, ‖U ω + Y ω‖ ^ 2 ∂μ = (∫ ω, ‖U ω‖ ^ 2 ∂μ) + ∫ ω, ‖Y ω‖ ^ 2 ∂μ ∧
      ∫ ω, ‖U ω - Y ω‖ ^ 2 ∂μ = (∫ ω, ‖U ω‖ ^ 2 ∂μ) + ∫ ω, ‖Y ω‖ ^ 2 ∂μ := by
    intro U hU_meas hU_L2
    have hU_sq : Integrable (fun ω ↦ ‖U ω‖ ^ 2) μ := hU_L2.integrable_norm_pow (by norm_num)
    have hY_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ := hY_L2.integrable_norm_pow (by norm_num)
    have hUY : Integrable (fun ω ↦ 2 * ⟪U ω, Y ω⟫_ℝ) μ :=
      (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hU_L2 hY_L2)).const_mul 2
    have h0 := integral_inner_sarah_increment_eq_zero (vPrev := vPrev) hb1 hbn hB hg_meas hg_L2
      hU_meas hU_L2
    refine ⟨?_, ?_⟩
    · simp_rw [norm_add_sq_real]
      rw [integral_add (f := fun ω ↦ ‖U ω‖ ^ 2 + 2 * ⟪U ω, Y ω⟫_ℝ) (hU_sq.add hUY) hY_sq,
        integral_add (f := fun ω ↦ ‖U ω‖ ^ 2) hU_sq hUY, integral_const_mul, h0, mul_zero, add_zero]
    · simp_rw [norm_sub_sq_real]
      rw [integral_add (f := fun ω ↦ ‖U ω‖ ^ 2 - 2 * ⟪U ω, Y ω⟫_ℝ) (hU_sq.sub hUY) hY_sq,
        integral_sub (f := fun ω ↦ ‖U ω‖ ^ 2) hU_sq hUY, integral_const_mul, h0, mul_zero, sub_zero]
  have h1 : ∫ ω, ‖TauCeti.finiteSumGrad g (wCurr ω) -
        sarahGradUpdate g (B ω) (wPrev ω) (wCurr ω) (vPrev ω)‖ ^ 2 ∂μ =
      (∫ ω, ‖X ω‖ ^ 2 ∂μ) + ∫ ω, ‖Y ω‖ ^ 2 ∂μ := by
    simp_rw [show ∀ ω, TauCeti.finiteSumGrad g (wCurr ω) -
        sarahGradUpdate g (B ω) (wPrev ω) (wCurr ω) (vPrev ω) = X ω + Y ω from
      fun ω ↦ by dsimp only [X, Y, Δg, Δv]; abel]
    exact (hpyth hX_meas hX_L2).1
  have h2 : ∫ ω, ‖Δv ω‖ ^ 2 ∂μ = (∫ ω, ‖Δg ω‖ ^ 2 ∂μ) + ∫ ω, ‖Y ω‖ ^ 2 ∂μ := by
    simp_rw [show ∀ ω, Δv ω = Δg ω - Y ω from fun ω ↦ by dsimp only [Y]; abel]
    exact (hpyth hΔg_meas hΔg_L2).2
  change ∫ ω, ‖TauCeti.finiteSumGrad g (wCurr ω) -
      sarahGradUpdate g (B ω) (wPrev ω) (wCurr ω) (vPrev ω)‖ ^ 2 ∂μ =
    (∫ ω, ‖X ω‖ ^ 2 ∂μ) + ((∫ ω, ‖Δv ω‖ ^ 2 ∂μ) - ∫ ω, ‖Δg ω‖ ^ 2 ∂μ)
  linarith
/-- Exact telescoping SARAH estimation-error variance identity on any real inner product space
(`1 ≤ b ≤ n`):
`∫ ‖∇f(w k) - v k‖² = ∑ j ∈ range k, (∫ ‖v (j + 1) - v j‖² - ∫ ‖∇f(w (j + 1)) - ∇f(w j)‖²)`. -/
theorem integral_norm_grad_sub_sarah_sq_eq {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ m₀} {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    {g : Fin n → H → H} {w v : ℕ → Ω → H} {B : ℕ → Ω → Finset (Fin n)} (k : ℕ)
    (hg_meas : ∀ j ≤ k, ∀ i, StronglyMeasurable[ℱ j] (fun ω ↦ g i (w j ω)))
    (hg_L2 : ∀ j ≤ k, ∀ i, MemLp (fun ω ↦ g i (w j ω)) 2 μ)
    (hv_meas : ∀ j < k, StronglyMeasurable[ℱ (j + 1)] (v j))
    (hB : ∀ j < k, IsUniformMiniBatchGiven μ (ℱ (j + 1)) b (B (j + 1)))
    (hv0 : ∀ ω, v 0 ω = TauCeti.finiteSumGrad g (w 0 ω))
    (hv_step : ∀ j < k, ∀ ω,
      v (j + 1) ω = sarahGradUpdate g (B (j + 1) ω) (w j ω) (w (j + 1) ω) (v j ω)) :
    ∫ ω, ‖TauCeti.finiteSumGrad g (w k ω) - v k ω‖ ^ 2 ∂μ =
      ∑ j ∈ Finset.range k,
        ((∫ ω, ‖v (j + 1) ω - v j ω‖ ^ 2 ∂μ) -
          ∫ ω, ‖TauCeti.finiteSumGrad g (w (j + 1) ω) - TauCeti.finiteSumGrad g (w j ω)‖ ^ 2 ∂μ) :=
  by
  have hv_L2 : ∀ j ≤ k, MemLp (v j) 2 μ := by
    intro j
    induction j with
    | zero =>
      intro _; rw [show v 0 = fun ω ↦ TauCeti.finiteSumGrad g (w 0 ω) from funext hv0]
      exact memLp_finiteSumGrad (hg_L2 0 (Nat.zero_le k))
    | succ j ih =>
      intro hj; have hj_lt : j < k := Nat.lt_of_succ_le hj
      rw [show v (j + 1) = (fun ω ↦ sarahGradUpdate g (B (j + 1) ω) (w j ω) (w (j + 1) ω) (v j ω) -
        v j ω) + v j by ext ω; simp [hv_step j hj_lt ω]]
      exact (memLp_sarahGradUpdate_sub (hB j hj_lt).measurable (hB j hj_lt).mem_powersetCard
        fun i ↦ (hg_L2 (j + 1) hj i).sub (hg_L2 j hj_lt.le i)).add (ih hj_lt.le)
  induction k with
  | zero => simp [hv0]
  | succ k ih =>
    have hk_lt : k < k + 1 := Nat.lt_succ_self k
    have hprev := ih (fun j hj ↦ hg_meas j (Nat.le_succ_of_le hj))
      (fun j hj ↦ hg_L2 j (Nat.le_succ_of_le hj)) (fun j hj ↦ hv_meas j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hB j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hv_step j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hv_L2 j (Nat.le_succ_of_le hj))
    have hsucc := integral_norm_grad_sub_sarah_succ_sq_eq hb1 hbn (hB k hk_lt)
      (fun i ↦ (hg_meas k (Nat.le_succ k) i).mono (ℱ.mono (Nat.le_succ k)))
      (fun i ↦ hg_meas (k + 1) le_rfl i) (fun i ↦ hg_L2 k (Nat.le_succ k) i)
      (fun i ↦ hg_L2 (k + 1) le_rfl i) (hv_meas k hk_lt) (hv_L2 k (Nat.le_succ k))
    rw [Finset.sum_range_succ, ← hprev]
    simp_rw [hv_step k hk_lt]; exact hsucc
/-- Triangular double-sum reindexing identity:
`∑ k ∈ Finset.Icc 1 m, ∑ j ∈ Finset.range k, a j = ∑ j ∈ Finset.range m, ((m - j : ℕ) : ℝ) * a j`.
-/
theorem sum_Icc_sum_range_eq (m : ℕ) (a : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 m, ∑ j ∈ Finset.range k, a j =
      ∑ j ∈ Finset.range m, ((m - j : ℕ) : ℝ) * a j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih, Finset.sum_range_succ,
      Finset.sum_range_succ, ← add_assoc, ← Finset.sum_add_distrib,
      show ((m + 1 - m : ℕ) : ℝ) * a m = a m by simp]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.mp hj
    rw [show m + 1 - j = (m - j) + 1 by omega]; push_cast; ring
/-- Epoch double-sum upper bound for nonnegative sequences:
`∑ k ∈ Finset.Icc 1 m, ∑ j ∈ Finset.range k, a j ≤ (m : ℝ) * ∑ k ∈ Finset.range (m + 1), a k`. -/
theorem sum_Icc_sum_range_le {m : ℕ} {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) :
    ∑ k ∈ Finset.Icc 1 m, ∑ j ∈ Finset.range k, a j ≤
      (m : ℝ) * ∑ k ∈ Finset.range (m + 1), a k := by
  rw [sum_Icc_sum_range_eq, Finset.sum_range_succ, mul_add, Finset.mul_sum]
  have hmain : ∑ j ∈ Finset.range m, ((m - j : ℕ) : ℝ) * a j ≤
      ∑ j ∈ Finset.range m, (m : ℝ) * a j := Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m j) (ha j)
  linarith [mul_nonneg (Nat.cast_nonneg m) (ha m)]

private lemma memLp_iterate_of_momentum {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {γ : ℝ} {w y : ℕ → Ω → H} {m : ℕ} (hw0 : MemLp (w 0) 2 μ) (hy : ∀ j < m, MemLp (y j) 2 μ)
    (hw_step : ∀ j < m, ∀ ω, w (j + 1) ω = scgMomentumStep γ (w j ω) (y j ω)) :
    ∀ j ≤ m, MemLp (w j) 2 μ := by
  intro j
  induction j with
  | zero => intro _; exact hw0
  | succ j ih =>
    intro hj; have hj_lt : j < m := Nat.lt_of_succ_le hj
    rw [show w (j + 1) = (1 - γ) • w j + γ • y j by ext ω; simp [hw_step j hj_lt ω,
      scgMomentumStep_def]]
    exact ((ih hj_lt.le).const_smul (1 - γ)).add ((hy j hj_lt).const_smul γ)

section EpochBounds

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m₀} {n b : ℕ} {L γ : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
  {w y v : ℕ → Ω → H} {B : ℕ → Ω → Finset (Fin n)}

/-- Single-step SARAH estimation-error bound over `Finset.range k` under `L`-average smoothness
and Nesterov momentum updates (`1 ≤ b ≤ n`, `2 ≤ n`). -/
theorem integral_norm_grad_sub_sarah_sq_le_range {k : ℕ}
    (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn2 : 2 ≤ n) (hSmooth : HasAvgSmoothGrad L f g)
    (hw_meas : ∀ j ≤ k, StronglyMeasurable[ℱ j] (w j))
    (hv_meas : ∀ j < k, StronglyMeasurable[ℱ (j + 1)] (v j))
    (hw0_L2 : MemLp (w 0) 2 μ) (hy_L2 : ∀ j < k, MemLp (y j) 2 μ)
    (hB : ∀ j < k, IsUniformMiniBatchGiven μ (ℱ (j + 1)) b (B (j + 1)))
    (hv0 : ∀ ω, v 0 ω = TauCeti.finiteSumGrad g (w 0 ω))
    (hv_step : ∀ j < k, ∀ ω,
      v (j + 1) ω = sarahGradUpdate g (B (j + 1) ω) (w j ω) (w (j + 1) ω) (v j ω))
    (hw_step : ∀ j < k, ∀ ω, w (j + 1) ω = scgMomentumStep γ (w j ω) (y j ω)) :
    ∫ ω, ‖TauCeti.finiteSumGrad g (w k ω) - v k ω‖ ^ 2 ∂μ ≤
      (((n - b : ℝ) * L ^ 2 * γ ^ 2) / ((b : ℝ) * (n - 1 : ℝ))) *
        ∑ j ∈ Finset.range k, ∫ ω, ‖y j ω - w j ω‖ ^ 2 ∂μ := by
  have hw_L2 : ∀ j ≤ k, MemLp (w j) 2 μ := memLp_iterate_of_momentum hw0_L2 hy_L2 hw_step
  rw [integral_norm_grad_sub_sarah_sq_eq hb1 hbn k
      (fun j hj i ↦ (hSmooth.continuous_grad i).comp_stronglyMeasurable (hw_meas j hj))
      (fun j hj i ↦ hSmooth.memLp_grad_comp i (hw_L2 j hj)) hv_meas hB hv0 hv_step, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj_lt : j < k := Finset.mem_range.mp hj
  simp_rw [hv_step j hj_lt]
  exact integral_norm_sarahGradUpdate_sub_sq_sub_le_of_momentum hb1 hbn hn2 hSmooth (hB j hj_lt)
    ((hw_meas j hj_lt.le).mono (ℱ.mono (Nat.le_succ j))) (hw_meas (j + 1) hj_lt)
    (hw_step j hj_lt) (((hy_L2 j hj_lt).sub (hw_L2 j hj_lt.le)).integrable_norm_pow (by norm_num))
/-- Single-step SARAH estimation-error bound for any `k ≤ m` in terms of the full epoch sum
`∑ j ∈ Finset.range m, ∫ ω, ‖y j ω - w j ω‖ ^ 2 ∂μ` under `L`-average smoothness (`1 ≤ b ≤ n`,
`2 ≤ n`). -/
theorem integral_norm_grad_sub_sarah_sq_le {m k : ℕ}
    (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn2 : 2 ≤ n) (hk : k ≤ m) (hSmooth : HasAvgSmoothGrad L f g)
    (hw_meas : ∀ j ≤ m, StronglyMeasurable[ℱ j] (w j))
    (hv_meas : ∀ j < m, StronglyMeasurable[ℱ (j + 1)] (v j))
    (hw0_L2 : MemLp (w 0) 2 μ) (hy_L2 : ∀ j < m, MemLp (y j) 2 μ)
    (hB : ∀ j < m, IsUniformMiniBatchGiven μ (ℱ (j + 1)) b (B (j + 1)))
    (hv0 : ∀ ω, v 0 ω = TauCeti.finiteSumGrad g (w 0 ω))
    (hv_step : ∀ j < m, ∀ ω,
      v (j + 1) ω = sarahGradUpdate g (B (j + 1) ω) (w j ω) (w (j + 1) ω) (v j ω))
    (hw_step : ∀ j < m, ∀ ω, w (j + 1) ω = scgMomentumStep γ (w j ω) (y j ω)) :
    ∫ ω, ‖TauCeti.finiteSumGrad g (w k ω) - v k ω‖ ^ 2 ∂μ ≤
      (((n - b : ℝ) * L ^ 2 * γ ^ 2) / ((b : ℝ) * (n - 1 : ℝ))) *
        ∑ j ∈ Finset.range m, ∫ ω, ‖y j ω - w j ω‖ ^ 2 ∂μ := by
  have hk_bound := integral_norm_grad_sub_sarah_sq_le_range hb1 hbn hn2 hSmooth
    (fun j hj ↦ hw_meas j (hj.trans hk)) (fun j hj ↦ hv_meas j (hj.trans_le hk)) hw0_L2
    (fun j hj ↦ hy_L2 j (hj.trans_le hk)) (fun j hj ↦ hB j (hj.trans_le hk)) hv0
    (fun j hj ↦ hv_step j (hj.trans_le hk)) (fun j hj ↦ hw_step j (hj.trans_le hk))
  exact hk_bound.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (var_coeff_nonneg hb1 hbn hn2 L γ))
/-- Epoch-summed SARAH estimation-error bound under `L`-average smoothness and Nesterov momentum
updates (`1 ≤ b ≤ n`, `2 ≤ n`):
`∑ k ∈ range (m + 1), ∫ ‖∇f(w k) - v k‖² ≤ ((n - b) * L² * γ² / (b * (n - 1))) *
∑ k ∈ Icc 1 m, ∑ j ∈ range k, ∫ ‖y j - w j‖²`. -/
theorem sum_integral_norm_grad_sub_sarah_sq_le {m : ℕ}
    (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn2 : 2 ≤ n) (hSmooth : HasAvgSmoothGrad L f g)
    (hw_meas : ∀ j ≤ m, StronglyMeasurable[ℱ j] (w j))
    (hv_meas : ∀ j < m, StronglyMeasurable[ℱ (j + 1)] (v j))
    (hw0_L2 : MemLp (w 0) 2 μ) (hy_L2 : ∀ j < m, MemLp (y j) 2 μ)
    (hB : ∀ j < m, IsUniformMiniBatchGiven μ (ℱ (j + 1)) b (B (j + 1)))
    (hv0 : ∀ ω, v 0 ω = TauCeti.finiteSumGrad g (w 0 ω))
    (hv_step : ∀ j < m, ∀ ω,
      v (j + 1) ω = sarahGradUpdate g (B (j + 1) ω) (w j ω) (w (j + 1) ω) (v j ω))
    (hw_step : ∀ j < m, ∀ ω, w (j + 1) ω = scgMomentumStep γ (w j ω) (y j ω)) :
    ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖TauCeti.finiteSumGrad g (w k ω) - v k ω‖ ^ 2 ∂μ ≤
      (((n - b : ℝ) * L ^ 2 * γ ^ 2) / ((b : ℝ) * (n - 1 : ℝ))) *
        ∑ k ∈ Finset.Icc 1 m, ∑ j ∈ Finset.range k, ∫ ω, ‖y j ω - w j ω‖ ^ 2 ∂μ := by
  have hrange_split : ∑ k ∈ Finset.range (m + 1),
        ∫ ω, ‖TauCeti.finiteSumGrad g (w k ω) - v k ω‖ ^ 2 ∂μ =
      ∑ k ∈ Finset.Icc 1 m, ∫ ω, ‖TauCeti.finiteSumGrad g (w k ω) - v k ω‖ ^ 2 ∂μ := by
    rw [Finset.sum_range_succ', show ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω) - v 0 ω‖ ^ 2 ∂μ = 0 by
      simp [hv0], add_zero]
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro j₁ _ j₂ _ h; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  rw [hrange_split, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
  exact integral_norm_grad_sub_sarah_sq_le_range hb1 hbn hn2 hSmooth
    (fun j hj ↦ hw_meas j (hj.trans hkm)) (fun j hj ↦ hv_meas j (hj.trans_le hkm)) hw0_L2
    (fun j hj ↦ hy_L2 j (hj.trans_le hkm)) (fun j hj ↦ hB j (hj.trans_le hkm)) hv0
    (fun j hj ↦ hv_step j (hj.trans_le hkm)) (fun j hj ↦ hw_step j (hj.trans_le hkm))
/-- Epoch-summed SARAH estimation-error bound collapsed into a single sum over
`Finset.range (m + 1)` with factor `(m : ℝ)` under `L`-average smoothness (`1 ≤ b ≤ n`, `2 ≤ n`).
-/
theorem sum_integral_norm_grad_sub_sarah_sq_le_mul {m : ℕ}
    (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn2 : 2 ≤ n) (hSmooth : HasAvgSmoothGrad L f g)
    (hw_meas : ∀ j ≤ m, StronglyMeasurable[ℱ j] (w j))
    (hv_meas : ∀ j < m, StronglyMeasurable[ℱ (j + 1)] (v j))
    (hw0_L2 : MemLp (w 0) 2 μ) (hy_L2 : ∀ j < m, MemLp (y j) 2 μ)
    (hB : ∀ j < m, IsUniformMiniBatchGiven μ (ℱ (j + 1)) b (B (j + 1)))
    (hv0 : ∀ ω, v 0 ω = TauCeti.finiteSumGrad g (w 0 ω))
    (hv_step : ∀ j < m, ∀ ω,
      v (j + 1) ω = sarahGradUpdate g (B (j + 1) ω) (w j ω) (w (j + 1) ω) (v j ω))
    (hw_step : ∀ j < m, ∀ ω, w (j + 1) ω = scgMomentumStep γ (w j ω) (y j ω)) :
    ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖TauCeti.finiteSumGrad g (w k ω) - v k ω‖ ^ 2 ∂μ ≤
      (((n - b : ℝ) * L ^ 2 * γ ^ 2 * (m : ℝ)) / ((b : ℝ) * (n - 1 : ℝ))) *
        ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖y k ω - w k ω‖ ^ 2 ∂μ := by
  have h1 := sum_integral_norm_grad_sub_sarah_sq_le hb1 hbn hn2 hSmooth hw_meas hv_meas hw0_L2
    hy_L2 hB hv0 hv_step hw_step
  have h2 := sum_Icc_sum_range_le (m := m) (a := fun k ↦ ∫ ω, ‖y k ω - w k ω‖ ^ 2 ∂μ)
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  calc _ ≤ (((n - b : ℝ) * L ^ 2 * γ ^ 2) / ((b : ℝ) * (n - 1 : ℝ))) *
          ∑ k ∈ Finset.Icc 1 m, ∑ j ∈ Finset.range k, ∫ ω, ‖y j ω - w j ω‖ ^ 2 ∂μ := h1
    _ ≤ (((n - b : ℝ) * L ^ 2 * γ ^ 2) / ((b : ℝ) * (n - 1 : ℝ))) *
          ((m : ℝ) * ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖y k ω - w k ω‖ ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left h2 (var_coeff_nonneg hb1 hbn hn2 L γ)
    _ = (((n - b : ℝ) * L ^ 2 * γ ^ 2 * (m : ℝ)) / ((b : ℝ) * (n - 1 : ℝ))) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖y k ω - w k ω‖ ^ 2 ∂μ := by ring
end EpochBounds
end SarahVarianceRecursion
end Papers.arxiv_2310_13251
end
end
