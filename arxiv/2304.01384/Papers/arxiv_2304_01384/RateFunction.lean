module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Budhiraja, Adam Waterbury, Pavlos
   Zoubouloglou, "Large deviations for empirical measures of self-interacting Markov chains",
   arXiv:2304.01384, https://arxiv.org/abs/2304.01384, DOI:
   https://doi.org/10.1016/j.spa.2025.104640. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2304_01384.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Self-Interacting Markov Chains: Finite KL Disintegration, Control Trajectories, and Rate Function

This module formalizes finite-state relative entropy and row disintegration, the graph-invariant
probability simplex $\mathcal{P}^*(\Delta^o)$, admissible rate-control trajectories
$\mathcal{U}(m)$ satisfying properties `(P1)`–`(P3)`, the dynamical large-deviation rate function
$I(m)$, the classical Markov static rate function $\tilde I(m)$, and their comparison from
Sections 1.1, 1.2, and 2.3 (up to Remark 2.4) of Amarjit Budhiraja, Adam Waterbury, and Pavlos
Zoubouloglou, *Large deviations for empirical measures of self-interacting Markov chains*
(`arXiv:2304.01384`). All results hold under standard Lean axioms.

## Main declarations and source correspondence

- `main.tex`, Section 1.2 (lines 204–207) and Section 2.3
  (lines 333–336, 362–372): `ac_probMeasure_iff`, `klDiv_probMeasure_eq_top_iff`,
  `klDiv_probMeasure_ne_top_iff`, `klDiv_probMeasure_eq_ofReal_sum`, `measurable_klDiv_probMeasure`,
  `disintegrateRow`, `probMass_disintegrateRow_of_pos`, `mul_probMass_disintegrateRow`,
  `measurable_disintegrateRow`, `klDiv_semiDirectProb_eq_sum_disintegrateRow`.
- Section 2.3, graph-invariant simplex `\eqref{eq:nicemzr}` and control properties `\eqref{P1}`,
  `\eqref{P2}`, `\eqref{P3}` (lines 308–360): `IsBalancedCoupling`, `IsGraphInvariantProb`,
  `IsMeasurableRateControl`, `HasZeroOffSupportIntegral`, `hasZeroOffSupportIntegral_iff_ae`,
  `HasBalancedMarginalsAE`, `SolvesRateODE`, `rateODESolution`, `solvesRateODE_rateODESolution`,
  `SolvesRateODE.unique`, `SolvesRateODE.eq_rateODESolution`,
  `SolvesRateODE.probMass_eq_integral_exp_neg`, `SolvesRateControl`, `SolvesRateControl.apply_zero`,
  `SolvesRateControl.unique`, `SolvesRateControl.probMass_eq_integral_exp_neg`,
  `IsAdmissibleRateControl`, `IsAdmissibleRateControl.isGraphInvariantProb`.
- Section 1.1 `\eqref{eq:1230nn}` (lines 159–169) and Section 2.3 `\eqref{def:ratefunction1}`,
  `\eqref{def:ratefunction2}`, and Remark `\ref{rem:ivstili}` (lines 361–407):
  `lintegral_exp_neg_Ioi`, `lintegral_exp_neg_Ici`, `rateControlCost`,
  `rateControlCost_eq_joint_lintegral`, `simcRate`, `simcRate_eq_joint_iInf`,
  `simcRate_eq_top_of_not_isGraphInvariantProb`, `staticRate`, `isAdmissibleRateControl_const`,
  `simcRate_le_staticRate`, `staticRate_eq_zero_of_fixedPoint`, `simcRate_eq_zero_of_fixedPoint`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01384

open Filter InformationTheory MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### 1. Finite Relative Entropy and Row Disintegration -/

section FiniteKL

variable {α S : Type*}

/-- On a finite measurable space with measurable singletons, absolute continuity between probability
measures is equivalent to pointwise support inclusion on singleton masses. -/
theorem ac_probMeasure_iff [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν μ : ProbabilityMeasure α) :
    (ν : Measure α) ≪ (μ : Measure α) ↔ ∀ x : α, probMass μ x = 0 → probMass ν x = 0 := by
  refine ⟨fun hac x hμx ↦ (probMass_eq_zero_iff ν x).mpr (hac ((probMass_eq_zero_iff μ x).mp hμx)),
    fun h ↦ Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_⟩
  rw [measure_eq_sum_ofReal_probMass]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hμx : (μ : Measure α) {x} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hx)) hs
  simp [h x ((probMass_eq_zero_iff μ x).mpr hμx)]

/-- On a finite measurable space, the relative entropy $R(\nu \| \mu)$ equals $\infty$ if and only
if some state charged by $\nu$ has zero mass under $\mu$. -/
theorem klDiv_probMeasure_eq_top_iff [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν μ : ProbabilityMeasure α) :
    klDiv (ν : Measure α) (μ : Measure α) = ∞ ↔
      ∃ x : α, probMass ν x ≠ 0 ∧ probMass μ x = 0 := by
  rw [klDiv_eq_top_iff]
  have hint : Integrable (llr (ν : Measure α) (μ : Measure α)) (ν : Measure α) :=
    Integrable.of_finite
  simp only [hint, not_true_eq_false, imp_false, ac_probMeasure_iff]
  push Not
  exact exists_congr fun _ ↦ and_comm

/-- Finiteness characterization for relative entropy between finite-state probability measures. -/
theorem klDiv_probMeasure_ne_top_iff [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν μ : ProbabilityMeasure α) :
    klDiv (ν : Measure α) (μ : Measure α) ≠ ∞ ↔
      ∀ x : α, probMass μ x = 0 → probMass ν x = 0 := by
  rw [ne_eq, klDiv_probMeasure_eq_top_iff]
  exact ⟨fun h x hμ ↦ Classical.not_not.mp fun hν ↦ h ⟨x, hν, hμ⟩,
    fun h ⟨x, hν, hμ⟩ ↦ hν (h x hμ)⟩

/-- Gibbs' nonnegativity for the finite log-sum $\sum_x \nu(x) \log(\nu(x)/\mu(x))$ whenever
$\nu \ll \mu$. -/
theorem sum_probMass_mul_log_div_nonneg [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ν μ : ProbabilityMeasure α} (hac : ∀ x : α, probMass μ x = 0 → probMass ν x = 0) :
    0 ≤ ∑ x : α, probMass ν x * Real.log (probMass ν x / probMass μ x) := by
  have hterm : ∀ x : α, probMass ν x - probMass μ x ≤
      probMass ν x * Real.log (probMass ν x / probMass μ x) := fun x ↦ by
    by_cases hνx : probMass ν x = 0
    · simp [hνx, probMass_nonneg μ x]
    · have hν_pos : 0 < probMass ν x :=
        lt_of_le_of_ne (probMass_nonneg ν x) (Ne.symm hνx)
      have hμx : probMass μ x ≠ 0 := fun h0 ↦ hνx (hac x h0)
      have hμ_pos : 0 < probMass μ x :=
        lt_of_le_of_ne (probMass_nonneg μ x) (Ne.symm hμx)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hμ_pos hν_pos)
      have hinv : Real.log (probMass μ x / probMass ν x) =
          -Real.log (probMass ν x / probMass μ x) := by
        rw [← Real.log_inv, inv_div]
      have hmul := mul_le_mul_of_nonneg_left (hinv ▸ hlog) hν_pos.le
      have hsub : probMass ν x * (probMass μ x / probMass ν x - 1) =
          probMass μ x - probMass ν x := by
        rw [mul_sub, mul_div_cancel₀ _ hνx, mul_one]
      linarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hterm x
  simpa [Finset.sum_sub_distrib] using hsum

/-- Explicit finite-sum representation $R(\nu \| \mu) = \sum_x \nu(x) \log(\nu(x)/\mu(x))$ when
$\nu$ is absolutely continuous with respect to $\mu$. -/
theorem klDiv_probMeasure_eq_ofReal_sum [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ν μ : ProbabilityMeasure α} (hac : ∀ x : α, probMass μ x = 0 → probMass ν x = 0) :
    klDiv (ν : Measure α) (μ : Measure α) =
      ENNReal.ofReal (∑ x : α, probMass ν x * Real.log (probMass ν x / probMass μ x)) := by
  have hac_m : (ν : Measure α) ≪ (μ : Measure α) := (ac_probMeasure_iff ν μ).mpr hac
  rw [klDiv_of_ac_of_integrable hac_m Integrable.of_finite,
    integral_fintype (f := llr (ν : Measure α) (μ : Measure α)) Integrable.of_finite,
    probReal_univ, probReal_univ, add_sub_cancel_right]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hμx : probMass μ x = 0
  · have hνx : probMass ν x = 0 := hac x hμx
    change probMass ν x * llr (ν : Measure α) (μ : Measure α) x = _
    simp [hνx]
  · have hμ_ne : (μ : Measure α) {x} ≠ 0 := fun h0 ↦ hμx ((probMass_eq_zero_iff μ x).mpr h0)
    change probMass ν x * llr (ν : Measure α) (μ : Measure α) x = _
    rw [Measure.llr_eq_log_real_div_real_singleton (ν : Measure α) (μ : Measure α) x hμ_ne
      (measure_ne_top _ _)]
    rfl

/-- Joint measurability of relative entropy $(\nu, \mu) \mapsto R(\nu \| \mu)$ on finite-state
probability measures. -/
theorem measurable_klDiv_probMeasure [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α] :
    Measurable (fun p : ProbabilityMeasure α × ProbabilityMeasure α ↦
      klDiv (p.1 : Measure α) (p.2 : Measure α)) := by
  classical
  cases nonempty_fintype α
  let E : Set (ProbabilityMeasure α × ProbabilityMeasure α) :=
    {p | ∀ x : α, probMass p.2 x = 0 → probMass p.1 x = 0}
  have hE_eq : E = ⋂ x : α, ({p | probMass p.2 x = 0}ᶜ ∪ {p | probMass p.1 x = 0}) := by
    ext p; simp [E, imp_iff_not_or]
  have hmp1 : ∀ x : α, Measurable (fun p : ProbabilityMeasure α × ProbabilityMeasure α ↦
      probMass p.1 x) := fun x ↦ (measurable_iff_forall_probMass.mp measurable_fst) x
  have hmp2 : ∀ x : α, Measurable (fun p : ProbabilityMeasure α × ProbabilityMeasure α ↦
      probMass p.2 x) := fun x ↦ (measurable_iff_forall_probMass.mp measurable_snd) x
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    exact MeasurableSet.iInter fun x ↦
      ((hmp2 x (measurableSet_singleton 0)).compl).union (hmp1 x (measurableSet_singleton 0))
  have hsum_meas : Measurable (fun p : ProbabilityMeasure α × ProbabilityMeasure α ↦
      ENNReal.ofReal (∑ x : α, probMass p.1 x * Real.log (probMass p.1 x / probMass p.2 x))) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun x _ ↦
      (hmp1 x).mul (Real.measurable_log.comp ((hmp1 x).div (hmp2 x))))
  have heq : (fun p : ProbabilityMeasure α × ProbabilityMeasure α ↦
      klDiv (p.1 : Measure α) (p.2 : Measure α)) =
      fun p ↦ if p ∈ E then
        ENNReal.ofReal (∑ x : α, probMass p.1 x * Real.log (probMass p.1 x / probMass p.2 x))
      else ∞ := by
    ext p
    by_cases hp : p ∈ E
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      exact klDiv_probMeasure_eq_ofReal_sum hp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
      exact not_ne_iff.mp fun hne ↦ hp ((klDiv_probMeasure_ne_top_iff p.1 p.2).mp hne)
  exact heq ▸ Measurable.ite hE_meas hsum_meas measurable_const

/-- Row disintegration kernel $\gamma_{2|1}(\cdot \mid x) \in \mathcal{P}(S)$ of a joint probability
measure $\gamma \in \mathcal{P}(S \times S)$, defaulting to $\gamma_{(1)}$ when
$\gamma_{(1)}(x) = 0$. -/
noncomputable def disintegrateRow [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (γ : ProbabilityMeasure (S × S)) (x : S) : ProbabilityMeasure S :=
  if h : 0 < probMass (fstProb γ) x then
    probOfWeights (fun y ↦ probMass γ (x, y) / probMass (fstProb γ) x)
      (fun y ↦ div_nonneg (probMass_nonneg γ (x, y)) h.le)
      (by rw [← Finset.sum_div, ← probMass_fstProb, div_self h.ne'])
  else
    fstProb γ

theorem probMass_disintegrateRow_of_pos [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {γ : ProbabilityMeasure (S × S)} {x : S}
    (hx : 0 < probMass (fstProb γ) x) (y : S) :
    probMass (disintegrateRow γ x) y = probMass γ (x, y) / probMass (fstProb γ) x := by
  dsimp [disintegrateRow]
  split_ifs
  exact probMass_probOfWeights _ _ _ y

theorem disintegrateRow_of_probMass_eq_zero [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {γ : ProbabilityMeasure (S × S)} {x : S}
    (hx : probMass (fstProb γ) x = 0) :
    disintegrateRow γ x = fstProb γ := by
  dsimp [disintegrateRow]
  split_ifs with h
  · linarith
  · rfl

/-- Disintegration identity $\gamma_{(1)}(x) \, \gamma_{2|1}(y \mid x) = \gamma(x, y)$ for all
$(x, y) \in S \times S$. -/
theorem mul_probMass_disintegrateRow [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (γ : ProbabilityMeasure (S × S)) (x y : S) :
    probMass (fstProb γ) x * probMass (disintegrateRow γ x) y = probMass γ (x, y) := by
  by_cases hx : 0 < probMass (fstProb γ) x
  · rw [probMass_disintegrateRow_of_pos hx, mul_div_cancel₀ _ hx.ne']
  · have hx0 : probMass (fstProb γ) x = 0 :=
      le_antisymm (not_lt.mp hx) (probMass_nonneg (fstProb γ) x)
    have hγ0 : probMass γ (x, y) = 0 := by
      refine le_antisymm ?_ (probMass_nonneg γ (x, y))
      calc probMass γ (x, y) ≤ ∑ z : S, probMass γ (x, z) :=
            Finset.single_le_sum (f := fun z ↦ probMass γ (x, z))
              (fun z _ ↦ probMass_nonneg γ (x, z)) (Finset.mem_univ y)
        _ = 0 := by rw [← probMass_fstProb, hx0]
    rw [hx0, zero_mul, hγ0]

@[simp] theorem sum_mul_probMass_disintegrateRow [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (γ : ProbabilityMeasure (S × S)) (x y : S) :
    (∑ z : S, probMass γ (x, z)) * probMass (disintegrateRow γ x) y = probMass γ (x, y) := by
  rw [← probMass_fstProb, mul_probMass_disintegrateRow]

/-- Measurability of the row disintegration $\gamma \mapsto \gamma_{2|1}(\cdot \mid x)$. -/
theorem measurable_disintegrateRow [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (x : S) : Measurable (fun γ : ProbabilityMeasure (S × S) ↦ disintegrateRow γ x) := by
  classical
  refine measurable_iff_forall_probMass.mpr fun y ↦ ?_
  have hm_fst : Measurable (fun γ : ProbabilityMeasure (S × S) ↦ probMass (fstProb γ) x) :=
    (measurable_iff_forall_probMass.mp measurable_fstProb) x
  have hm_pair : Measurable (fun γ : ProbabilityMeasure (S × S) ↦ probMass γ (x, y)) :=
    (measurable_iff_forall_probMass.mp measurable_id) (x, y)
  have hm_fall : Measurable (fun γ : ProbabilityMeasure (S × S) ↦ probMass (fstProb γ) y) :=
    (measurable_iff_forall_probMass.mp measurable_fstProb) y
  have heq : (fun γ : ProbabilityMeasure (S × S) ↦ probMass (disintegrateRow γ x) y) =
      fun γ ↦ if 0 < probMass (fstProb γ) x then
        probMass γ (x, y) / probMass (fstProb γ) x else probMass (fstProb γ) y := by
    ext γ
    by_cases hx : 0 < probMass (fstProb γ) x
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, probMass_disintegrateRow_of_pos hx]
    · have hx0 : probMass (fstProb γ) x = 0 :=
        le_antisymm (not_lt.mp hx) (probMass_nonneg (fstProb γ) x)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, disintegrateRow_of_probMass_eq_zero hx0]
  exact heq ▸ Measurable.ite (hm_fst measurableSet_Ioi) (hm_pair.div hm_fst) hm_fall

/-- **Chain rule for relative entropy against a semidirect product**:
$R(\gamma \| \gamma_{(1)} \otimes K) = \sum_{x \in S} \gamma_{(1)}(x)\,
R(\gamma_{2|1}(\cdot \mid x) \| K(x, \cdot))$. -/
theorem klDiv_semiDirectProb_eq_sum_disintegrateRow [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (γ : ProbabilityMeasure (S × S)) (K : Matrix S S ℝ)
    (hK : IsStochasticMatrix K) :
    klDiv (γ : Measure (S × S)) (semiDirectProb (fstProb γ) K hK : Measure (S × S)) =
      ∑ x : S, ENNReal.ofReal (probMass (fstProb γ) x) *
        klDiv (disintegrateRow γ x : Measure S) (kernelRowProb K hK x : Measure S) := by
  by_cases hac : ∀ p : S × S, probMass (semiDirectProb (fstProb γ) K hK) p = 0 → probMass γ p = 0
  · rw [klDiv_probMeasure_eq_ofReal_sum hac, Fintype.sum_prod_type]
    let term : S → ℝ := fun x ↦
      ∑ y : S, probMass γ (x, y) *
        Real.log (probMass γ (x, y) / (probMass (fstProb γ) x * K x y))
    have hterm_eq : ∀ x : S, ENNReal.ofReal (probMass (fstProb γ) x) *
        klDiv (disintegrateRow γ x : Measure S) (kernelRowProb K hK x : Measure S) =
        ENNReal.ofReal (term x) := fun x ↦ by
      by_cases hx0 : probMass (fstProb γ) x = 0
      · have hγx : ∀ y : S, probMass γ (x, y) = 0 := fun y ↦ by
          rw [← mul_probMass_disintegrateRow, hx0, zero_mul]
        simp [term, hx0, hγx]
      · have hx_pos : 0 < probMass (fstProb γ) x :=
          lt_of_le_of_ne (probMass_nonneg (fstProb γ) x) (Ne.symm hx0)
        have hac_x : ∀ y : S, probMass (kernelRowProb K hK x) y = 0 →
            probMass (disintegrateRow γ x) y = 0 := fun y hy ↦ by
          rw [probMass_kernelRowProb] at hy
          have hγxy : probMass γ (x, y) = 0 := hac (x, y) (by simp [hy])
          rw [probMass_disintegrateRow_of_pos hx_pos, hγxy, zero_div]
        rw [klDiv_probMeasure_eq_ofReal_sum hac_x,
          ← ENNReal.ofReal_mul (probMass_nonneg (fstProb γ) x), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [probMass_disintegrateRow_of_pos hx_pos, probMass_kernelRowProb, div_div,
          ← mul_assoc, mul_div_cancel₀ _ hx0]
    have hterm_nonneg : ∀ x : S, 0 ≤ term x := fun x ↦ by
      by_cases hx0 : probMass (fstProb γ) x = 0
      · have hγx : ∀ y : S, probMass γ (x, y) = 0 := fun y ↦ by
          rw [← mul_probMass_disintegrateRow, hx0, zero_mul]
        simp [term, hγx]
      · have hx_pos : 0 < probMass (fstProb γ) x :=
          lt_of_le_of_ne (probMass_nonneg (fstProb γ) x) (Ne.symm hx0)
        have hac_x : ∀ y : S, probMass (kernelRowProb K hK x) y = 0 →
            probMass (disintegrateRow γ x) y = 0 := fun y hy ↦ by
          rw [probMass_kernelRowProb] at hy
          rw [probMass_disintegrateRow_of_pos hx_pos, hac (x, y) (by simp [hy]), zero_div]
        have h := mul_nonneg hx_pos.le (sum_probMass_mul_log_div_nonneg hac_x)
        rw [Finset.mul_sum] at h
        refine h.trans_eq (Finset.sum_congr rfl fun y _ ↦ ?_)
        rw [probMass_disintegrateRow_of_pos hx_pos, probMass_kernelRowProb, div_div,
          ← mul_assoc, mul_div_cancel₀ _ hx0]
    simp_rw [hterm_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hterm_nonneg x)]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [probMass_semiDirectProb]
  · push Not at hac
    rcases hac with ⟨⟨x, y⟩, hsemi0, hγ_ne⟩
    have hlhs : klDiv (γ : Measure (S × S))
        (semiDirectProb (fstProb γ) K hK : Measure (S × S)) = ∞ :=
      (klDiv_probMeasure_eq_top_iff _ _).mpr ⟨(x, y), hγ_ne, hsemi0⟩
    have hx_ne : probMass (fstProb γ) x ≠ 0 := fun hx0 ↦ hγ_ne (by
      rw [← mul_probMass_disintegrateRow, hx0, zero_mul])
    have hx_pos : 0 < probMass (fstProb γ) x :=
      lt_of_le_of_ne (probMass_nonneg (fstProb γ) x) (Ne.symm hx_ne)
    have hK0 : K x y = 0 := by
      rw [probMass_semiDirectProb] at hsemi0
      exact (mul_eq_zero.mp hsemi0).resolve_left hx_ne
    have hrow_top : klDiv (disintegrateRow γ x : Measure S)
        (kernelRowProb K hK x : Measure S) = ∞ :=
      (klDiv_probMeasure_eq_top_iff _ _).mpr ⟨y, by
        rw [probMass_disintegrateRow_of_pos hx_pos]; exact div_ne_zero hγ_ne hx_ne,
        by simp [hK0]⟩
    have hrhs : (∑ z : S, ENNReal.ofReal (probMass (fstProb γ) z) *
        klDiv (disintegrateRow γ z : Measure S) (kernelRowProb K hK z : Measure S)) = ∞ :=
      ENNReal.sum_eq_top.mpr ⟨x, Finset.mem_univ x, by
        rw [hrow_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hx_pos).ne']⟩
    rw [hlhs, hrhs]

end FiniteKL

/-! ### 2. Graph-Invariant Simplex and Admissible Rate Controls -/

section Controls

/-- Balanced coupling predicate $\gamma \in \mathcal{I}(m)$, requiring $\gamma_{(1)} = m$ and
$\gamma_{(2)} = m$. -/
def IsBalancedCoupling {S : Type*} [MeasurableSpace S] (m : ProbabilityMeasure S)
    (γ : ProbabilityMeasure (S × S)) : Prop :=
  fstProb γ = m ∧ sndProb γ = m

@[simp] theorem isBalancedCoupling_iff {S : Type*} [MeasurableSpace S] {m : ProbabilityMeasure S}
    {γ : ProbabilityMeasure (S × S)} :
    IsBalancedCoupling m γ ↔ fstProb γ = m ∧ sndProb γ = m := Iff.rfl

/-- Graph-invariant probability simplex $\mathcal{P}^*(S)$ associated with an adjacency matrix $A$:
measures $m \in \mathcal{P}(S)$ admitting a balanced coupling supported on $A_+$. -/
def IsGraphInvariantProb {S : Type*} [MeasurableSpace S] (A : Matrix S S ℝ)
    (m : ProbabilityMeasure S) : Prop :=
  ∃ γ : ProbabilityMeasure (S × S),
    fstProb γ = m ∧ sndProb γ = m ∧ ∀ p ∉ posSupport A, probMass γ p = 0

theorem isGraphInvariantProb_iff {S : Type*} [MeasurableSpace S] {A : Matrix S S ℝ}
    {m : ProbabilityMeasure S} :
    IsGraphInvariantProb A m ↔
      ∃ γ : ProbabilityMeasure (S × S),
        IsBalancedCoupling m γ ∧ ∀ p ∉ posSupport A, probMass γ p = 0 :=
  exists_congr fun _ ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Measurable joint rate-control family $\mathcal{U}$ on $[0, \infty)$ taking values in
$\mathcal{P}(S \times S)$. -/
def IsMeasurableRateControl {S : Type*} [MeasurableSpace S]
    (η : ℝ → ProbabilityMeasure (S × S)) : Prop :=
  Measurable (fun s : ℝ≥0 ↦ η s)

theorem isMeasurableRateControl_def {S : Type*} [MeasurableSpace S]
    (η : ℝ → ProbabilityMeasure (S × S)) :
    IsMeasurableRateControl η ↔ Measurable (fun s : ℝ≥0 ↦ η s) := Iff.rfl

theorem isMeasurableRateControl_iff_subtype {S : Type*} [MeasurableSpace S]
    (η : ℝ → ProbabilityMeasure (S × S)) :
    IsMeasurableRateControl η ↔ Measurable (fun s : Set.Ici (0 : ℝ) ↦ η s) := Iff.rfl

theorem isMeasurableRateControl_const {S : Type*} [MeasurableSpace S]
    (γ : ProbabilityMeasure (S × S)) : IsMeasurableRateControl (fun _ ↦ γ) := measurable_const

/-- Extending a measurable rate control across $\mathbb{R}$ via `Real.toNNReal` yields a globally
measurable map agreeing with $\eta$ on $[0, \infty)$. -/
theorem IsMeasurableRateControl.measurable_comp_toNNReal {S : Type*} [MeasurableSpace S]
    {η : ℝ → ProbabilityMeasure (S × S)} (hη : IsMeasurableRateControl η) :
    Measurable (fun s : ℝ ↦ η (Real.toNNReal s)) :=
  hη.comp continuous_real_toNNReal.measurable

theorem IsMeasurableRateControl.aestronglyMeasurable_on {S : Type*} [MeasurableSpace S]
    {η : ℝ → ProbabilityMeasure (S × S)} (hη : IsMeasurableRateControl η)
    {f : ProbabilityMeasure (S × S) → ℝ} (hf : Measurable f) {U : Set ℝ}
    (hU : U ⊆ Set.Ici 0) (hUm : MeasurableSet U) :
    AEStronglyMeasurable (fun s : ℝ ↦ f (η s)) (volume.restrict U) := by
  have hg : Measurable (fun s : ℝ ↦ f (η (Real.toNNReal s))) :=
    hf.comp hη.measurable_comp_toNNReal
  refine hg.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem hUm] with s hs
  rw [Real.coe_toNNReal s (hU hs)]

theorem IsMeasurableRateControl.integrableOn_probMass_Icc {S : Type*} [Finite S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {η : ℝ → ProbabilityMeasure (S × S)}
    (hη : IsMeasurableRateControl η) (p : S × S) {t : ℝ} (_ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ probMass (η s) p) (Set.Icc 0 t) := by
  cases nonempty_fintype S
  refine ⟨hη.aestronglyMeasurable_on
    ((measurable_iff_forall_probMass.mp measurable_id) p) Set.Icc_subset_Ici_self
    measurableSet_Icc, ?_⟩
  refine HasFiniteIntegral.restrict_of_bounded (C := 1) measure_Icc_lt_top ?_
  filter_upwards with s
  rw [Real.norm_eq_abs, abs_of_nonneg (probMass_nonneg (η s) p)]
  exact probMass_le_one (η s) p

theorem IsMeasurableRateControl.integrableOn_fstProb_Icc {S : Type*} [Finite S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {η : ℝ → ProbabilityMeasure (S × S)}
    (hη : IsMeasurableRateControl η) (x : S) {t : ℝ} (_ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ probMass (fstProb (η s)) x) (Set.Icc 0 t) := by
  cases nonempty_fintype S
  refine ⟨hη.aestronglyMeasurable_on
    ((measurable_iff_forall_probMass.mp measurable_fstProb) x) Set.Icc_subset_Ici_self
    measurableSet_Icc, ?_⟩
  refine HasFiniteIntegral.restrict_of_bounded (C := 1) measure_Icc_lt_top ?_
  filter_upwards with s
  rw [Real.norm_eq_abs, abs_of_nonneg (probMass_nonneg _ x)]
  exact probMass_le_one _ x

theorem IsMeasurableRateControl.integrableOn_exp_neg_mul_fstProb_Ioi {S : Type*} [Finite S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {η : ℝ → ProbabilityMeasure (S × S)}
    (hη : IsMeasurableRateControl η) (x : S) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * probMass (fstProb (η s)) x) (Set.Ioi 0) := by
  cases nonempty_fintype S
  refine (integrableOn_exp_neg_Ioi 0).mono' ?_ ?_
  · exact (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
      (hη.aestronglyMeasurable_on ((measurable_iff_forall_probMass.mp measurable_fstProb) x)
        Set.Ioi_subset_Ici_self measurableSet_Ioi)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-s)),
      abs_of_nonneg (probMass_nonneg _ x)]
    exact mul_le_of_le_one_right (Real.exp_pos (-s)).le (probMass_le_one _ x)

/-- Off-support vanishing condition `(P1)`: for every $(x, y) \notin A_+$ and $t \ge 0$,
$\int_0^t \eta(s)(x, y)\,ds = 0$. -/
def HasZeroOffSupportIntegral {S : Type*} [MeasurableSpace S] (A : Matrix S S ℝ)
    (η : ℝ → ProbabilityMeasure (S × S)) : Prop :=
  ∀ p ∉ posSupport A, ∀ t : ℝ, 0 ≤ t → ∫ s in Set.Icc 0 t, probMass (η s) p = 0

/-- Equivalence of the integral vanishing condition `(P1)` with almost-everywhere vanishing of
$\eta(s)(x, y)$ on $[0, \infty)$ for all $(x, y) \notin A_+$. -/
theorem hasZeroOffSupportIntegral_iff_ae {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {A : Matrix S S ℝ} {η : ℝ → ProbabilityMeasure (S × S)}
    (hη : IsMeasurableRateControl η) :
    HasZeroOffSupportIntegral A η ↔
      ∀ᵐ s ∂(volume.restrict (Set.Ici (0 : ℝ))), ∀ p ∉ posSupport A, probMass (η s) p = 0 := by
  refine ⟨fun h ↦ ?_, fun hae p hp t _ ↦ ?_⟩
  · rw [eventually_all]
    intro p
    by_cases hp : p ∈ posSupport A
    · exact Eventually.of_forall fun _ hnot ↦ absurd hp hnot
    · have hcov : Set.Ici (0 : ℝ) = ⋃ n : ℕ, Set.Icc 0 (n : ℝ) := by
        ext s; simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_Icc]
        exact ⟨fun hs ↦ ⟨⌈s⌉₊, hs, Nat.le_ceil s⟩, fun ⟨_, hs, _⟩ ↦ hs⟩
      have hae_n : ∀ n : ℕ,
          ∀ᵐ s ∂(volume.restrict (Set.Icc 0 (n : ℝ))), probMass (η s) p = 0 := fun n ↦ by
        have hz := (setIntegral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun s ↦ probMass_nonneg (η s) p)
          (hη.integrableOn_probMass_Icc p (Nat.cast_nonneg n))).mp
          (h p hp (n : ℝ) (Nat.cast_nonneg n))
        filter_upwards [hz] with s hs using hs
      have hunion : ∀ᵐ s ∂(volume.restrict (Set.Ici (0 : ℝ))), probMass (η s) p = 0 := by
        rw [hcov, ae_restrict_iUnion_iff]
        exact hae_n
      filter_upwards [hunion] with s hs _ using hs
  · have hsub_set : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0 := fun _ hs ↦ hs.1
    have hae_Icc : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)), probMass (η s) p = 0 := by
      have hsub := ae_mono (Measure.restrict_mono hsub_set le_rfl) hae
      filter_upwards [hsub] with s hs using hs p hp
    exact integral_eq_zero_of_ae hae_Icc

/-- Almost-everywhere marginal balance condition `(P2)`: $\eta_{(1)}(s) = \eta_{(2)}(s)$ for
Lebesgue-a.e. $s \in [0, \infty)$. -/
def HasBalancedMarginalsAE {S : Type*} [MeasurableSpace S]
    (η : ℝ → ProbabilityMeasure (S × S)) : Prop :=
  ∀ᵐ s ∂(volume.restrict (Set.Ici (0 : ℝ))), fstProb (η s) = sndProb (η s)

/-- Integral ODE `(P3)` on $[0, \infty)$ for an $\mathbb{R}^S$-valued trajectory $M$:
$M(t)_x = m(x) - \int_0^t \eta_{(1)}(s)_x\,ds + \int_0^t M(s)_x\,ds$. -/
def SolvesRateODE {S : Type*} [MeasurableSpace S] (m : ProbabilityMeasure S)
    (η : ℝ → ProbabilityMeasure (S × S)) (M : ℝ → S → ℝ) : Prop :=
  ContinuousOn M (Set.Ici 0) ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : S,
    M t x = probMass m x - (∫ s in Set.Icc 0 t, probMass (fstProb (η s)) x) +
      ∫ s in Set.Icc 0 t, M s x

/-- Initial-value property $M(0) = m$ for any solution of the rate integral equation. -/
theorem SolvesRateODE.apply_zero {S : Type*} [MeasurableSpace S] {m : ProbabilityMeasure S}
    {η : ℝ → ProbabilityMeasure (S × S)} {M : ℝ → S → ℝ} (hM : SolvesRateODE m η M) (x : S) :
    M 0 x = probMass m x := by
  have h := hM.2 0 le_rfl x
  have hnull : volume.restrict (Set.Icc (0 : ℝ) 0) = 0 := by
    rw [Set.Icc_self, Measure.restrict_eq_zero]
    exact measure_singleton 0
  simpa [hnull] using h

/-- Explicit variation-of-constants solution
$M(t)_x = e^t \left(m(x) - \int_0^t e^{-s} \eta_{(1)}(s)_x\,ds\right)$ to the rate integral
equation. -/
noncomputable def rateODESolution {S : Type*} [MeasurableSpace S] (m : ProbabilityMeasure S)
    (η : ℝ → ProbabilityMeasure (S × S)) (t : ℝ) (x : S) : ℝ :=
  Real.exp t * (probMass m x - ∫ s in Set.Icc 0 t, Real.exp (-s) * probMass (fstProb (η s)) x)

@[simp] theorem rateODESolution_zero {S : Type*} [MeasurableSpace S] (m : ProbabilityMeasure S)
    (η : ℝ → ProbabilityMeasure (S × S)) (x : S) :
    rateODESolution m η 0 x = probMass m x := by
  have hnull : volume.restrict (Set.Icc (0 : ℝ) 0) = 0 := by
    rw [Set.Icc_self, Measure.restrict_eq_zero]; exact measure_singleton 0
  rw [rateODESolution, hnull]
  simp

/-- Continuity of the variation-of-constants trajectory `rateODESolution` on $[0, \infty)$. -/
theorem continuousOn_rateODESolution {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (m : ProbabilityMeasure S) {η : ℝ → ProbabilityMeasure (S × S)}
    (hη : IsMeasurableRateControl η) :
    ContinuousOn (rateODESolution m η) (Set.Ici 0) := by
  cases nonempty_fintype S
  refine continuousOn_pi.mpr fun x ↦ Real.continuous_exp.continuousOn.mul
    (continuousOn_const.sub ?_)
  let g : ℝ → ℝ := fun s ↦ Real.exp (-s) * probMass (fstProb (η s)) x
  have hg_int : ∀ t : ℝ, 0 ≤ t → IntegrableOn g (Set.Icc 0 t) := fun t _ ↦ by
    refine ⟨(Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
      (hη.aestronglyMeasurable_on ((measurable_iff_forall_probMass.mp measurable_fstProb) x)
        Set.Icc_subset_Ici_self measurableSet_Icc), ?_⟩
    refine HasFiniteIntegral.restrict_of_bounded (C := 1) measure_Icc_lt_top ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-s)),
      abs_of_nonneg (probMass_nonneg _ x)]
    exact (mul_le_of_le_one_right (Real.exp_pos (-s)).le (probMass_le_one _ x)).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1))
  have hlip : ∀ ⦃a : ℝ⦄, a ∈ Set.Ici (0 : ℝ) → ∀ ⦃b : ℝ⦄, b ∈ Set.Ici (0 : ℝ) →
      |(∫ s in Set.Icc 0 a, g s) - (∫ s in Set.Icc 0 b, g s)| ≤ |a - b| := by
    have hle_case : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
        |(∫ s in Set.Icc 0 v, g s) - (∫ s in Set.Icc 0 u, g s)| ≤ v - u := fun u v hu huv ↦ by
      have hunion : Set.Icc 0 v = Set.Icc 0 u ∪ Set.Ioc u v :=
        (Set.Icc_union_Ioc_eq_Icc hu huv).symm
      have hdisj : Disjoint (Set.Icc 0 u) (Set.Ioc u v) :=
        Set.disjoint_left.mpr fun s hs1 hs2 ↦ hs2.1.not_ge hs1.2
      have hIoc_int : IntegrableOn g (Set.Ioc u v) :=
        (hg_int v (hu.trans huv)).mono_set (fun s hs ↦ ⟨hu.trans hs.1.le, hs.2⟩)
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc (hg_int u hu) hIoc_int,
        add_sub_cancel_left, ← Real.norm_eq_abs]
      calc ‖∫ s in Set.Ioc u v, g s‖
          ≤ ∫ s in Set.Ioc u v, ‖g s‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _s in Set.Ioc u v, (1 : ℝ) := by
            refine setIntegral_mono_on hIoc_int.norm (integrableOn_const measure_Ioc_lt_top.ne)
              measurableSet_Ioc fun s hs ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-s)),
              abs_of_nonneg (probMass_nonneg _ x)]
            exact (mul_le_of_le_one_right (Real.exp_pos (-s)).le (probMass_le_one _ x)).trans
              (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hu.trans hs.1.le)))
        _ = v - u := by simp [Real.volume_real_Ioc_of_le huv]
    intro a ha b hb
    rcases le_total a b with hab | hba
    · rw [abs_sub_comm, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact hle_case a b ha hab
    · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
      exact hle_case b a hb hba
  refine Metric.continuousOn_iff.mpr fun a ha ε hε ↦ ⟨ε, hε, fun b hb hab ↦ ?_⟩
  rw [Real.dist_eq] at hab ⊢
  exact (hlip hb ha).trans_lt hab

/-- **Existence for `(P3)`**: for every measurable control $\eta$, `rateODESolution m η` solves
`SolvesRateODE m η`. -/
theorem solvesRateODE_rateODESolution {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (m : ProbabilityMeasure S) {η : ℝ → ProbabilityMeasure (S × S)}
    (hη : IsMeasurableRateControl η) :
    SolvesRateODE m η (rateODESolution m η) := by
  cases nonempty_fintype S
  refine ⟨continuousOn_rateODESolution m hη, fun t ht x ↦ ?_⟩
  let f : ℝ → ℝ := fun r ↦ probMass (fstProb (η (Real.toNNReal r))) x
  have hf_meas : Measurable f :=
    ((measurable_iff_forall_probMass.mp measurable_fstProb) x).comp hη.measurable_comp_toNNReal
  have hf_eq : ∀ r ∈ Set.Icc (0 : ℝ) t, f r = probMass (fstProb (η r)) x := fun r hr ↦ by
    change probMass (fstProb (η (Real.toNNReal r : ℝ))) x = _
    rw [Real.coe_toNNReal r hr.1]
  have hf_nonneg : ∀ r, 0 ≤ f r := fun r ↦ probMass_nonneg _ x
  have hf_le_one : ∀ r, f r ≤ 1 := fun r ↦ probMass_le_one _ x
  let μt : Measure ℝ := volume.restrict (Set.Icc 0 t)
  let K : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ p.2 then Real.exp (p.2 - p.1) * f p.1 else 0
  have hK_meas : Measurable K :=
    Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      ((Real.continuous_exp.measurable.comp (measurable_snd.sub measurable_fst)).mul
        (hf_meas.comp measurable_fst)) measurable_const
  have hK_int : Integrable K (μt.prod μt) := by
    refine ⟨hK_meas.aestronglyMeasurable, ?_⟩
    have : IsFiniteMeasure μt := ⟨by simp [μt]⟩
    have hprod : μt.prod μt = volume.restrict (Set.Icc 0 t ×ˢ Set.Icc 0 t) :=
      Measure.prod_restrict (Set.Icc 0 t) (Set.Icc 0 t)
    have hrect_lt : volume (Set.Icc 0 t ×ˢ Set.Icc 0 t) < ∞ := by
      simpa [hprod] using measure_lt_top (μt.prod μt) Set.univ
    rw [hprod]
    refine HasFiniteIntegral.restrict_of_bounded (C := Real.exp t) hrect_lt ?_
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    dsimp [K]
    split_ifs with hle
    · rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hf_nonneg p.1)]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le (hf_le_one p.1)).trans
        (Real.exp_le_exp.mpr (by linarith [hp.1.1, hp.2.2]))
    · simp [(Real.exp_pos t).le]
  have hfub : (∫ s, (∫ r, K (r, s) ∂μt) ∂μt) = ∫ r, (∫ s, K (r, s) ∂μt) ∂μt :=
    (integral_prod_symm K hK_int).symm.trans (integral_prod K hK_int)
  have hslice_s : ∀ s ∈ Set.Icc (0 : ℝ) t,
      (∫ r, K (r, s) ∂μt) =
        Real.exp s * ∫ r in Set.Icc 0 s, Real.exp (-r) * probMass (fstProb (η r)) x := by
    intro s hs
    have hsub : Set.Icc 0 s ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_right hs.2
    have hcongr : ∫ r in Set.Icc 0 t, K (r, s) =
        ∫ r in Set.Icc 0 t,
          (Set.Icc 0 s).indicator (fun r ↦ Real.exp s * (Real.exp (-r) * f r)) r := by
      refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
      simp only [K, Set.indicator_apply, Set.mem_Icc, hr.1, true_and]
      split_ifs with hrs
      · rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
      · rfl
    rw [hcongr, integral_indicator measurableSet_Icc, Measure.restrict_restrict_of_subset hsub,
      integral_const_mul]
    congr 1
    exact setIntegral_congr_fun measurableSet_Icc fun r hr ↦ by
      rw [hf_eq r ⟨hr.1, hr.2.trans hs.2⟩]
  have hslice_r : ∀ r ∈ Set.Icc (0 : ℝ) t,
      (∫ s, K (r, s) ∂μt) = (Real.exp t - Real.exp r) * (Real.exp (-r) * f r) := by
    intro r hr
    have hsub : Set.Icc r t ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_left hr.1
    have hcongr : ∫ s in Set.Icc 0 t, K (r, s) =
        ∫ s in Set.Icc 0 t,
          (Set.Icc r t).indicator (fun s ↦ Real.exp s * (Real.exp (-r) * f r)) s := by
      refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
      simp only [K, Set.indicator_apply, Set.mem_Icc, hs.2, and_true]
      split_ifs with hrs
      · rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
      · rfl
    rw [hcongr, integral_indicator measurableSet_Icc, Measure.restrict_restrict_of_subset hsub,
      integral_mul_const, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.2,
      integral_exp]
  have hlhs_fub : (∫ s, (∫ r, K (r, s) ∂μt) ∂μt) =
      ∫ s in Set.Icc 0 t,
        Real.exp s * ∫ r in Set.Icc 0 s, Real.exp (-r) * probMass (fstProb (η r)) x :=
    setIntegral_congr_fun measurableSet_Icc hslice_s
  have hf_int_Icc : IntegrableOn f (Set.Icc 0 t) :=
    (hη.integrableOn_fstProb_Icc x ht).congr_fun
      (fun r hr ↦ (hf_eq r hr).symm) measurableSet_Icc
  have hexp_f_int : IntegrableOn (fun r ↦ Real.exp (-r) * f r) (Set.Icc 0 t) := by
    refine ⟨((Real.continuous_exp.comp continuous_neg).measurable.mul hf_meas).aestronglyMeasurable,
      HasFiniteIntegral.restrict_of_bounded (C := 1) measure_Icc_lt_top ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-r)), abs_of_nonneg (hf_nonneg r)]
    exact (mul_le_of_le_one_right (Real.exp_pos (-r)).le (hf_le_one r)).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr.1))
  have hrhs_fub : (∫ r, (∫ s, K (r, s) ∂μt) ∂μt) =
      Real.exp t * (∫ r in Set.Icc 0 t, Real.exp (-r) * probMass (fstProb (η r)) x) -
        ∫ r in Set.Icc 0 t, probMass (fstProb (η r)) x := by
    have h1 : (∫ r, (∫ s, K (r, s) ∂μt) ∂μt) =
        ∫ r in Set.Icc 0 t, (Real.exp t * (Real.exp (-r) * f r) - f r) := by
      refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
      have hexp_cancel : Real.exp r * (Real.exp (-r) * f r) = f r := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [hslice_r r hr, sub_mul, hexp_cancel]
    rw [h1, integral_sub (hexp_f_int.const_mul _) hf_int_Icc, integral_const_mul]
    congr 1
    · congr 1
      exact setIntegral_congr_fun measurableSet_Icc fun r hr ↦ by rw [hf_eq r hr]
    · exact setIntegral_congr_fun measurableSet_Icc fun r hr ↦ hf_eq r hr
  have hexp_const : ∫ s in Set.Icc 0 t, Real.exp s * probMass m x =
      (Real.exp t - 1) * probMass m x := by
    rw [integral_mul_const, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
      integral_exp, Real.exp_zero]
  have hint_const : IntegrableOn (fun s ↦ Real.exp s * probMass m x) (Set.Icc 0 t) :=
    (Real.continuous_exp.continuousOn.mul continuousOn_const).integrableOn_Icc
  have hint_vol : IntegrableOn
      (fun s ↦ Real.exp s * ∫ r in Set.Icc 0 s, Real.exp (-r) * probMass (fstProb (η r)) x)
      (Set.Icc 0 t) := by
    have hcont : ContinuousOn (fun s ↦ rateODESolution m η s x) (Set.Ici 0) :=
      (continuousOn_pi.mp (continuousOn_rateODESolution m hη) x)
    have hsub_eq : Set.EqOn
        (fun s ↦ Real.exp s * ∫ r in Set.Icc 0 s, Real.exp (-r) * probMass (fstProb (η r)) x)
        (fun s ↦ Real.exp s * probMass m x - rateODESolution m η s x) (Set.Icc 0 t) :=
      fun s _ ↦ by dsimp [rateODESolution]; ring
    exact (hint_const.sub (hcont.mono Set.Icc_subset_Ici_self).integrableOn_Icc).congr_fun
      (fun s hs ↦ (hsub_eq hs).symm) measurableSet_Icc
  have hint_sol : ∫ s in Set.Icc 0 t, rateODESolution m η s x =
      (Real.exp t - 1) * probMass m x -
        (Real.exp t * (∫ r in Set.Icc 0 t, Real.exp (-r) * probMass (fstProb (η r)) x) -
          ∫ r in Set.Icc 0 t, probMass (fstProb (η r)) x) := by
    have hexpand : (fun s ↦ rateODESolution m η s x) =
        fun s ↦ Real.exp s * probMass m x -
          Real.exp s * ∫ r in Set.Icc 0 s, Real.exp (-r) * probMass (fstProb (η r)) x := by
      ext s; dsimp [rateODESolution]; ring
    rw [hexpand, integral_sub hint_const hint_vol, hexp_const, ← hlhs_fub, hfub, hrhs_fub]
  rw [hint_sol]
  dsimp [rateODESolution]
  ring

/-- **Uniqueness for `(P3)`**: any two continuous solutions of `SolvesRateODE m η` coincide on
$[0, \infty)$. -/
theorem SolvesRateODE.unique {S : Type*} [MeasurableSpace S] {m : ProbabilityMeasure S}
    {η : ℝ → ProbabilityMeasure (S × S)} {M₁ M₂ : ℝ → S → ℝ}
    (h₁ : SolvesRateODE m η M₁) (h₂ : SolvesRateODE m η M₂) :
    Set.EqOn M₁ M₂ (Set.Ici 0) := by
  intro t ht
  ext x
  let D : ℝ → ℝ := fun s ↦ M₁ s x - M₂ s x
  have hD_cont : ContinuousOn D (Set.Ici 0) :=
    (continuousOn_pi.mp h₁.1 x).sub (continuousOn_pi.mp h₂.1 x)
  have hD_eq : ∀ u : ℝ, 0 ≤ u → D u = ∫ s in (0 : ℝ)..u, D s := fun u hu ↦ by
    have hsub : D u = (∫ s in Set.Icc 0 u, M₁ s x) - ∫ s in Set.Icc 0 u, M₂ s x := by
      dsimp [D]; linarith [h₁.2 u hu x, h₂.2 u hu x]
    rw [hsub, ← integral_sub
      ((continuousOn_pi.mp h₁.1 x).mono Set.Icc_subset_Ici_self).integrableOn_Icc
      ((continuousOn_pi.mp h₂.1 x).mono Set.Icc_subset_Ici_self).integrableOn_Icc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu]
  have hD0 : D 0 = 0 := by rw [hD_eq 0 le_rfl, intervalIntegral.integral_same]
  rcases eq_or_lt_of_le (ht : 0 ≤ t) with rfl | ht_pos
  · exact sub_eq_zero.mp hD0
  · let F : ℝ → ℝ := fun u ↦ Real.exp (-u) * D u
    have hF_cont : ContinuousOn F (Set.Icc 0 t) :=
      ((Real.continuous_exp.comp continuous_neg).continuousOn.mul hD_cont).mono
        Set.Icc_subset_Ici_self
    have hF_deriv : ∀ u ∈ Set.Ioo 0 t, HasDerivAt F 0 u := fun u hu ↦ by
      have hu_nhds : Set.Ici (0 : ℝ) ∈ 𝓝 u := Ici_mem_nhds hu.1
      have hD_int : IntervalIntegrable D volume 0 u :=
        (hD_cont.mono (Set.uIcc_of_le hu.1.le ▸ Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc
          hu.1.le
      have hD_at : ContinuousAt D u := hD_cont.continuousAt hu_nhds
      have hD_meas : StronglyMeasurableAtFilter D (𝓝 u) volume :=
        AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
          (hD_cont.aestronglyMeasurable measurableSet_Ici) hu_nhds
      have hG_deriv : HasDerivAt (fun v ↦ ∫ s in (0 : ℝ)..v, D s) (D u) u :=
        intervalIntegral.integral_hasDerivAt_right hD_int hD_meas hD_at
      have hD_hasDeriv : HasDerivAt D (D u) u :=
        hG_deriv.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hu_nhds fun v hv ↦ hD_eq v hv)
      have hexp_deriv : HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-u)) u := by
        convert (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u) using 1
        · rfl
        · ring
      convert hexp_deriv.mul hD_hasDeriv using 1
      ring
    rcases exists_hasDerivAt_eq_slope F 0 ht_pos hF_cont hF_deriv with ⟨c, _, hslope⟩
    have hFt : F t = F 0 := by
      have h0 : F t - F 0 = 0 :=
        (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr ht_pos.ne')
      linarith
    rw [show F 0 = 0 by simp [F, hD0]] at hFt
    exact sub_eq_zero.mp ((mul_eq_zero.mp hFt).resolve_left (Real.exp_pos (-t)).ne')

/-- Every solution of `SolvesRateODE m η` for measurable $\eta$ coincides with `rateODESolution m η`
on $[0, \infty)$. -/
theorem SolvesRateODE.eq_rateODESolution {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {m : ProbabilityMeasure S} {η : ℝ → ProbabilityMeasure (S × S)}
    {M : ℝ → S → ℝ} (hη : IsMeasurableRateControl η) (hM : SolvesRateODE m η M)
    {t : ℝ} (ht : 0 ≤ t) (x : S) :
    M t x = rateODESolution m η t x :=
  congrFun (hM.unique (solvesRateODE_rateODESolution m hη) ht) x

/-- **Infinite-horizon Laplace representation**: if $M$ solves `SolvesRateODE m η` and is bounded
on $[0, \infty)$, then $m(x) = \int_0^\infty e^{-s} \eta_{(1)}(s)_x\,ds$. -/
theorem SolvesRateODE.probMass_eq_integral_exp_neg {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {m : ProbabilityMeasure S} {η : ℝ → ProbabilityMeasure (S × S)}
    {M : ℝ → S → ℝ} (hη : IsMeasurableRateControl η) (hM : SolvesRateODE m η M)
    {x : S} {C : ℝ} (hbound : ∀ t : ℝ, 0 ≤ t → |M t x| ≤ C) :
    probMass m x = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * probMass (fstProb (η s)) x := by
  have hId : ∀ n : ℕ,
      probMass m x - ∫ s in Set.Ioc (0 : ℝ) n, Real.exp (-s) * probMass (fstProb (η s)) x =
        Real.exp (-(n : ℝ)) * M n x := fun n ↦ by
    have hsol := hM.eq_rateODESolution hη (Nat.cast_nonneg n) x
    rw [rateODESolution, integral_Icc_eq_integral_Ioc] at hsol
    calc probMass m x - ∫ s in Set.Ioc (0 : ℝ) n, Real.exp (-s) * probMass (fstProb (η s)) x
        = Real.exp (-(n : ℝ)) * (Real.exp (n : ℝ) *
            (probMass m x -
              ∫ s in Set.Ioc (0 : ℝ) n, Real.exp (-s) * probMass (fstProb (η s)) x)) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (-(n : ℝ)) * M n x := by rw [hsol]
  have hunion_eq : (⋃ n : ℕ, Set.Ioc (0 : ℝ) n) = Set.Ioi 0 := by
    ext s; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
    exact ⟨fun ⟨_, hs, _⟩ ↦ hs, fun hs ↦ ⟨⌈s⌉₊, hs, Nat.le_ceil s⟩⟩
  have htend_int : Tendsto
      (fun n : ℕ ↦ ∫ s in Set.Ioc (0 : ℝ) n, Real.exp (-s) * probMass (fstProb (η s)) x)
      atTop (𝓝 (∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * probMass (fstProb (η s)) x)) := by
    rw [← hunion_eq]
    exact tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Ioc)
      (fun i j hij ↦ Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hij))
      (hunion_eq ▸ hη.integrableOn_exp_neg_mul_fstProb_Ioi x)
  have htend_rhs : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ)) * M n x) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ)) * max C 0) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).mul_const (max C 0))
    refine squeeze_zero_norm (fun n ↦ ?_) hexp0
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left ((hbound n (Nat.cast_nonneg n)).trans (le_max_left C 0))
      (Real.exp_pos _).le
  have htend_sub : Tendsto
      (fun n : ℕ ↦
        probMass m x - ∫ s in Set.Ioc (0 : ℝ) n, Real.exp (-s) * probMass (fstProb (η s)) x)
      atTop (𝓝 (probMass m x -
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * probMass (fstProb (η s)) x)) :=
    tendsto_const_nhds.sub htend_int
  have hzero : probMass m x -
      (∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * probMass (fstProb (η s)) x) = 0 :=
    tendsto_nhds_unique htend_sub (by simpa [funext hId] using htend_rhs)
  exact sub_eq_zero.mp hzero

/-- Continuous $\mathcal{P}(S)$-valued solution predicate for `(P3)`:
$M \in C([0, \infty) : \mathcal{P}(S))$ solves
$M(t)_x = m(x) - \int_0^t \eta_{(1)}(s)_x\,ds + \int_0^t M(s)_x\,ds$. -/
def SolvesRateControl {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    (m : ProbabilityMeasure S) (η : ℝ → ProbabilityMeasure (S × S))
    (M : C(ℝ≥0, ProbabilityMeasure S)) : Prop :=
  ∀ (t : ℝ≥0) (x : S),
    probMass (M t) x = probMass m x - (∫ s in Set.Icc (0 : ℝ) t, probMass (fstProb (η s)) x) +
      ∫ s in Set.Icc (0 : ℝ) t, probMass (M (Real.toNNReal s)) x

/-- Equivalence between `SolvesRateControl` on $C(\mathbb{R}_{\ge 0}, \mathcal{P}(S))$ and
`SolvesRateODE` for its coordinate extension $t \mapsto M(\max(t, 0))$. -/
theorem solvesRateControl_iff_solvesRateODE {S : Type*} [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] {m : ProbabilityMeasure S}
    {η : ℝ → ProbabilityMeasure (S × S)} {M : C(ℝ≥0, ProbabilityMeasure S)} :
    SolvesRateControl m η M ↔
      SolvesRateODE m η (fun t ↦ probVec (M (Real.toNNReal t))) := by
  refine ⟨fun h ↦ ⟨(continuous_probVec.comp (M.continuous.comp
    continuous_real_toNNReal)).continuousOn, fun t ht x ↦ ?_⟩, fun h t x ↦ ?_⟩
  · dsimp
    rw [Real.toNNReal_of_nonneg ht]
    exact h ⟨t, ht⟩ x
  · simpa using h.2 t t.2 x

theorem SolvesRateControl.solvesRateODE {S : Type*} [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] {m : ProbabilityMeasure S}
    {η : ℝ → ProbabilityMeasure (S × S)} {M : C(ℝ≥0, ProbabilityMeasure S)}
    (hM : SolvesRateControl m η M) :
    SolvesRateODE m η (fun t ↦ probVec (M (Real.toNNReal t))) :=
  solvesRateControl_iff_solvesRateODE.mp hM

/-- Initial condition $M(0) = m$ for any continuous probability-measure solution of `(P3)`. -/
theorem SolvesRateControl.apply_zero {S : Type*} [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] {m : ProbabilityMeasure S}
    {η : ℝ → ProbabilityMeasure (S × S)} {M : C(ℝ≥0, ProbabilityMeasure S)}
    (hM : SolvesRateControl m η M) : M 0 = m :=
  ext_probMass fun x ↦ by simpa using hM.solvesRateODE.apply_zero x

/-- Uniqueness of the continuous $\mathcal{P}(S)$-valued trajectory solving `(P3)` for a given
$(m, \eta)$. -/
theorem SolvesRateControl.unique {S : Type*} [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] {m : ProbabilityMeasure S}
    {η : ℝ → ProbabilityMeasure (S × S)} {M₁ M₂ : C(ℝ≥0, ProbabilityMeasure S)}
    (h₁ : SolvesRateControl m η M₁) (h₂ : SolvesRateControl m η M₂) : M₁ = M₂ := by
  ext1 t
  refine ext_probMass fun x ↦ ?_
  have heq := h₁.solvesRateODE.unique h₂.solvesRateODE (t.2 : (0 : ℝ) ≤ t)
  simpa using congrFun heq x

/-- Infinite-horizon representation $m(x) = \int_0^\infty e^{-s} \eta_{(1)}(s)_x\,ds$ for any
probability-measure trajectory solving `(P3)` under a measurable control $\eta$. -/
theorem SolvesRateControl.probMass_eq_integral_exp_neg {S : Type*} [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] {m : ProbabilityMeasure S}
    {η : ℝ → ProbabilityMeasure (S × S)} {M : C(ℝ≥0, ProbabilityMeasure S)}
    (hη : IsMeasurableRateControl η) (hM : SolvesRateControl m η M) (x : S) :
    probMass m x = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * probMass (fstProb (η s)) x :=
  hM.solvesRateODE.probMass_eq_integral_exp_neg hη (C := 1) fun t _ ↦ by
    rw [probVec_apply, abs_of_nonneg (probMass_nonneg _ x)]
    exact probMass_le_one _ x

theorem SolvesRateControl.probMass_eq_integral_Ici_exp_neg {S : Type*} [Finite S]
    [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    {m : ProbabilityMeasure S} {η : ℝ → ProbabilityMeasure (S × S)}
    {M : C(ℝ≥0, ProbabilityMeasure S)} (hη : IsMeasurableRateControl η)
    (hM : SolvesRateControl m η M) (x : S) :
    probMass m x = ∫ s in Set.Ici (0 : ℝ), Real.exp (-s) * probMass (fstProb (η s)) x := by
  rw [integral_Ici_eq_integral_Ioi]
  exact hM.probMass_eq_integral_exp_neg hη x

/-- Admissible rate-control set $\mathcal{U}(m)$ consisting of measurable controls
$\eta \in \mathcal{U}$ satisfying `(P1)`, `(P2)`, and `(P3)` with a `2`-Lipschitz balanced
$A_+$-supported lift $T \in C([0, \infty) : \mathcal{P}(S \times S))$. -/
def IsAdmissibleRateControl {S : Type*} [Fintype S] [TopologicalSpace S] [DiscreteTopology S]
    [MeasurableSpace S] [BorelSpace S] (A : Matrix S S ℝ) (m : ProbabilityMeasure S)
    (η : ℝ → ProbabilityMeasure (S × S)) : Prop :=
  IsMeasurableRateControl η ∧ HasZeroOffSupportIntegral A η ∧ HasBalancedMarginalsAE η ∧
    ∃ (M : C(ℝ≥0, ProbabilityMeasure S)) (T : C(ℝ≥0, ProbabilityMeasure (S × S))),
      SolvesRateControl m η M ∧
      (∀ s t : ℝ≥0, l1Dist (T t) (T s) ≤ 2 * |(t : ℝ) - s|) ∧
      (∀ t : ℝ≥0, fstProb (T t) = M t ∧ sndProb (T t) = M t) ∧
      (∀ t : ℝ≥0, ∀ p ∉ posSupport A, probMass (T t) p = 0)

/-- Equivalence between `IsAdmissibleRateControl` and the universal `(P3)` formulation requiring
every continuous $\mathbb{R}^S$-valued solution of `SolvesRateODE m η` to lie in $\mathcal{P}(S)$
along a `2`-Lipschitz balanced $A_+$-supported lift. -/
theorem isAdmissibleRateControl_iff_forall_solvesRateODE {S : Type*} [Fintype S]
    [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    {A : Matrix S S ℝ} {m : ProbabilityMeasure S} {η : ℝ → ProbabilityMeasure (S × S)} :
    IsAdmissibleRateControl A m η ↔
      IsMeasurableRateControl η ∧ HasZeroOffSupportIntegral A η ∧ HasBalancedMarginalsAE η ∧
        ∀ M_vec : ℝ → S → ℝ, SolvesRateODE m η M_vec →
          ∃ (M : C(ℝ≥0, ProbabilityMeasure S)) (T : C(ℝ≥0, ProbabilityMeasure (S × S))),
            (∀ t : ℝ≥0, M_vec t = probVec (M t)) ∧
            (∀ s t : ℝ≥0, l1Dist (T t) (T s) ≤ 2 * |(t : ℝ) - s|) ∧
            (∀ t : ℝ≥0, fstProb (T t) = M t ∧ sndProb (T t) = M t) ∧
            (∀ t : ℝ≥0, ∀ p ∉ posSupport A, probMass (T t) p = 0) := by
  refine ⟨fun ⟨hη, hP1, hP2, M, T, hM, hLip, hBal, hSupp⟩ ↦
    ⟨hη, hP1, hP2, fun M_vec hM_vec ↦ ⟨M, T, fun t ↦ ?_, hLip, hBal, hSupp⟩⟩,
    fun ⟨hη, hP1, hP2, hall⟩ ↦ ?_⟩
  · simpa using hM_vec.unique hM.solvesRateODE t.2
  · rcases hall (rateODESolution m η) (solvesRateODE_rateODESolution m hη) with
      ⟨M, T, hM_eq, hLip, hBal, hSupp⟩
    refine ⟨hη, hP1, hP2, M, T, solvesRateControl_iff_solvesRateODE.mpr ?_, hLip, hBal, hSupp⟩
    have hsol := solvesRateODE_rateODESolution m hη
    refine ⟨(continuous_probVec.comp (M.continuous.comp
      continuous_real_toNNReal)).continuousOn, fun t ht x ↦ ?_⟩
    dsimp
    have h1 : probMass (M (Real.toNNReal t)) x = rateODESolution m η t x := by
      rw [Real.toNNReal_of_nonneg ht]
      exact congrFun (hM_eq ⟨t, ht⟩).symm x
    rw [h1, hsol.2 t ht x]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    rw [Real.toNNReal_of_nonneg hs.1]
    exact congrFun (hM_eq ⟨s, hs.1⟩) x

/-- Along any admissible rate control, the associated state trajectory lies in $\mathcal{P}^*(S)$
at every time $t \ge 0$. -/
theorem IsAdmissibleRateControl.isGraphInvariantProb_traj {S : Type*} [Fintype S]
    [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    {A : Matrix S S ℝ} {m : ProbabilityMeasure S} {η : ℝ → ProbabilityMeasure (S × S)}
    (hadm : IsAdmissibleRateControl A m η) {M : C(ℝ≥0, ProbabilityMeasure S)}
    (hM : SolvesRateControl m η M) (t : ℝ≥0) :
    IsGraphInvariantProb A (M t) := by
  rcases hadm with ⟨_, _, _, M', T, hM', _, hBal, hSupp⟩
  obtain rfl : M = M' := hM.unique hM'
  exact ⟨T t, (hBal t).1, (hBal t).2, hSupp t⟩

/-- If $\mathcal{U}(m)$ is nonempty, then $m \in \mathcal{P}^*(S)$. -/
theorem IsAdmissibleRateControl.isGraphInvariantProb {S : Type*} [Fintype S]
    [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    {A : Matrix S S ℝ} {m : ProbabilityMeasure S} {η : ℝ → ProbabilityMeasure (S × S)}
    (hadm : IsAdmissibleRateControl A m η) :
    IsGraphInvariantProb A m := by
  rcases hadm with ⟨hη, hP1, hP2, M, T, hM, hLip, hBal, hSupp⟩
  simpa [hM.apply_zero] using
    IsAdmissibleRateControl.isGraphInvariantProb_traj ⟨hη, hP1, hP2, M, T, hM, hLip, hBal, hSupp⟩
      hM 0

end Controls

/-! ### 3. Dynamical Rate Function $I(m)$, Static Rate Function $\tilde I(m)$, and Remark 2.4 -/

section RateFunctions

/-- Exponential unit-mass identity $\int_{(0, \infty)} e^{-s}\,ds = 1$ in `ℝ≥0∞`. -/
theorem lintegral_exp_neg_Ioi :
    (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s))) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
    (Eventually.of_forall fun s ↦ (Real.exp_pos (-s)).le), integral_exp_neg_Ioi_zero,
    ENNReal.ofReal_one]

/-- Exponential unit-mass identity $\int_{[0, \infty)} e^{-s}\,ds = 1$ in `ℝ≥0∞`. -/
theorem lintegral_exp_neg_Ici :
    (∫⁻ s in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-s))) = 1 := by
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm, lintegral_exp_neg_Ioi]

section FixedStateSpace

variable {S : Type*} [Fintype S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

/-- Discounted infinite-horizon control cost
$\int_0^\infty e^{-s} \sum_{x \in S} \eta_{(1)}(s)(x)\,
R(\eta_{2|1}(s)(\cdot \mid x) \| G(M(s))(x, \cdot))\,ds$. -/
noncomputable def rateControlCost (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (η : ℝ → ProbabilityMeasure (S × S))
    (M : C(ℝ≥0, ProbabilityMeasure S)) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-s)) *
    ∑ x : S, ENNReal.ofReal (probMass (fstProb (η s)) x) *
      klDiv (disintegrateRow (η s) x : Measure S)
        (kernelRowProb (G (M (Real.toNNReal s))) (hG _) x : Measure S)

/-- Chain-rule representation of `rateControlCost` as
$\int_0^\infty e^{-s} R(\eta(s) \| \eta_{(1)}(s) \otimes G(M(s)))\,ds$. -/
theorem rateControlCost_eq_joint_lintegral (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (η : ℝ → ProbabilityMeasure (S × S))
    (M : C(ℝ≥0, ProbabilityMeasure S)) :
    rateControlCost G hG η M =
      ∫⁻ s in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-s)) *
        klDiv (η s : Measure (S × S))
          (semiDirectProb (fstProb (η s)) (G (M (Real.toNNReal s))) (hG _) : Measure (S × S)) := by
  unfold rateControlCost
  simp_rw [← klDiv_semiDirectProb_eq_sum_disintegrateRow]

/-- Dynamical large-deviation rate function $I : \mathcal{P}(S) \to [0, \infty]$ for empirical
measures of a self-interacting Markov chain, equal to $\infty$ when $\mathcal{U}(m) = \emptyset$. -/
noncomputable def simcRate (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (A : Matrix S S ℝ)
    (m : ProbabilityMeasure S) : ℝ≥0∞ :=
  ⨅ (η : ℝ → ProbabilityMeasure (S × S)) (_ : IsAdmissibleRateControl A m η)
    (M : C(ℝ≥0, ProbabilityMeasure S)) (_ : SolvesRateControl m η M),
    rateControlCost G hG η M

/-- Equivalent joint-KL variational formula for `simcRate`. -/
theorem simcRate_eq_joint_iInf (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (A : Matrix S S ℝ) (m : ProbabilityMeasure S) :
    simcRate G hG A m =
      ⨅ (η : ℝ → ProbabilityMeasure (S × S)) (_ : IsAdmissibleRateControl A m η)
        (M : C(ℝ≥0, ProbabilityMeasure S)) (_ : SolvesRateControl m η M),
        ∫⁻ s in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-s)) *
          klDiv (η s : Measure (S × S))
            (semiDirectProb (fstProb (η s)) (G (M (Real.toNNReal s))) (hG _) :
              Measure (S × S)) := by
  unfold simcRate
  simp_rw [rateControlCost_eq_joint_lintegral]

/-- Outside the graph-invariant simplex $\mathcal{P}^*(S)$, $\mathcal{U}(m)$ is empty and
$I(m) = \infty$. -/
theorem simcRate_eq_top_of_not_isGraphInvariantProb (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) {A : Matrix S S ℝ} {m : ProbabilityMeasure S}
    (hm : ¬ IsGraphInvariantProb A m) :
    simcRate G hG A m = ∞ := by
  unfold simcRate
  refine iInf_eq_top.mpr fun η ↦ iInf_eq_top.mpr fun hadm ↦ absurd hadm.isGraphInvariantProb hm

/-- Classical Donsker–Varadhan static rate functional
$\tilde I(m) = \inf_{\gamma \in \mathcal{I}(m)} R(\gamma \| m \otimes G(m))$. -/
noncomputable def staticRate (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (m : ProbabilityMeasure S) : ℝ≥0∞ :=
  ⨅ (γ : ProbabilityMeasure (S × S)) (_ : IsBalancedCoupling m γ),
    klDiv (γ : Measure (S × S)) (semiDirectProb m (G m) (hG m) : Measure (S × S))

omit [Fintype S] [DiscreteTopology S] in
/-- Constant trajectory $M \equiv m$ solves `SolvesRateControl` under any constant control
$\eta \equiv \gamma$ with $\gamma_{(1)} = m$. -/
theorem solvesRateControl_const {m : ProbabilityMeasure S} {γ : ProbabilityMeasure (S × S)}
    (hγ : fstProb γ = m) :
    SolvesRateControl m (fun _ ↦ γ) (ContinuousMap.const ℝ≥0 m) := by
  intro t x
  simp [hγ]

/-- Every balanced $A_+$-supported coupling $\gamma \in \mathcal{I}(m)$ defines a stationary
admissible rate control $\eta \equiv \gamma \in \mathcal{U}(m)$. -/
theorem isAdmissibleRateControl_const {A : Matrix S S ℝ} {m : ProbabilityMeasure S}
    {γ : ProbabilityMeasure (S × S)} (hγ : IsBalancedCoupling m γ)
    (hsupp : ∀ p ∉ posSupport A, probMass γ p = 0) :
    IsAdmissibleRateControl A m (fun _ ↦ γ) := by
  refine ⟨isMeasurableRateControl_const γ, fun p hp t _ ↦ by simp [hsupp p hp],
    Eventually.of_forall fun _ ↦ hγ.1.trans hγ.2.symm,
    ContinuousMap.const ℝ≥0 m, ContinuousMap.const ℝ≥0 γ, solvesRateControl_const hγ.1,
    fun s t ↦ by simp, fun _ ↦ hγ, fun _ ↦ hsupp⟩

/-- Evaluation of `rateControlCost` on a stationary pair $(\eta \equiv \gamma, M \equiv m)$ with
$\gamma_{(1)} = m$. -/
theorem rateControlCost_const (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) {m : ProbabilityMeasure S}
    {γ : ProbabilityMeasure (S × S)} (hγ : fstProb γ = m) :
    rateControlCost G hG (fun _ ↦ γ) (ContinuousMap.const ℝ≥0 m) =
      klDiv (γ : Measure (S × S)) (semiDirectProb m (G m) (hG m) : Measure (S × S)) := by
  have hconst : ∀ s : ℝ,
      klDiv (γ : Measure (S × S))
        (semiDirectProb (fstProb γ)
          (G ((ContinuousMap.const ℝ≥0 m) (Real.toNNReal s))) (hG _) : Measure (S × S)) =
      klDiv (γ : Measure (S × S)) (semiDirectProb m (G m) (hG m) : Measure (S × S)) := fun s ↦ by
    rw [ContinuousMap.const_apply, hγ]
  have hm_exp : Measurable (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-s))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp continuous_neg).measurable
  rw [rateControlCost_eq_joint_lintegral]
  simp_rw [hconst]
  rw [lintegral_mul_const _ hm_exp, lintegral_exp_neg_Ici, one_mul]

/-- **Comparison between dynamical and static rate functions**: for every compatible adjacency
matrix $A \in \mathcal{A}$ and every $m \in \mathcal{P}(S)$, $I(m) \le \tilde I(m)$. -/
theorem simcRate_le_staticRate {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) {A : Matrix S S ℝ}
    (hA : IsCompatibleAdjacency G A) (m : ProbabilityMeasure S) :
    simcRate G hG A m ≤ staticRate G hG m := by
  refine le_iInf₂ fun γ hγ ↦ ?_
  by_cases hsupp : ∀ p ∉ posSupport A, probMass γ p = 0
  · have hadm := isAdmissibleRateControl_const hγ hsupp
    have hsol := solvesRateControl_const hγ.1
    calc simcRate G hG A m
        ≤ rateControlCost G hG (fun _ ↦ γ) (ContinuousMap.const ℝ≥0 m) :=
          iInf₂_le_of_le (fun _ ↦ γ) hadm (iInf₂_le (ContinuousMap.const ℝ≥0 m) hsol)
      _ = klDiv (γ : Measure (S × S)) (semiDirectProb m (G m) (hG m) : Measure (S × S)) :=
          rateControlCost_const G hG hγ.1
  · push Not at hsupp
    rcases hsupp with ⟨p, hp, hγp⟩
    have hA0 : A p.1 p.2 = 0 := (hA.1.notMem_posSupport_iff).mp hp
    have hG0 : G m p.1 p.2 = 0 := hA.2 p.1 p.2 hA0 m
    have hkl_top :
        klDiv (γ : Measure (S × S)) (semiDirectProb m (G m) (hG m) : Measure (S × S)) = ∞ :=
      (klDiv_probMeasure_eq_top_iff _ _).mpr ⟨p, hγp, by simp [hG0]⟩
    rw [hkl_top]
    exact le_top

/-- At any fixed-point distribution $\pi^*$ solving $\pi^* G(\pi^*) = \pi^*$, the static rate
functional vanishes: $\tilde I(\pi^*) = 0$. -/
theorem staticRate_eq_zero_of_fixedPoint {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) {πstar : ProbabilityMeasure S}
    (hfix : ∀ y : S, ∑ x : S, probMass πstar x * G πstar x y = probMass πstar y) :
    staticRate G hG πstar = 0 := by
  let γ : ProbabilityMeasure (S × S) := semiDirectProb πstar (G πstar) (hG πstar)
  have hbal : IsBalancedCoupling πstar γ :=
    ⟨fstProb_semiDirectProb πstar (G πstar) (hG πstar),
      ext_probMass fun y ↦ (probMass_sndProb_semiDirectProb πstar (G πstar) (hG πstar) y).trans
        (hfix y)⟩
  refine le_antisymm ?_ zero_le
  calc staticRate G hG πstar
      ≤ klDiv (γ : Measure (S × S)) (γ : Measure (S × S)) := iInf₂_le γ hbal
    _ = 0 := klDiv_self (γ : Measure (S × S))

/-- At any fixed-point distribution $\pi^*$ solving $\pi^* G(\pi^*) = \pi^*$ under a compatible
adjacency matrix $A \in \mathcal{A}$, the dynamical rate function vanishes: $I(\pi^*) = 0$. -/
theorem simcRate_eq_zero_of_fixedPoint {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) {A : Matrix S S ℝ}
    (hA : IsCompatibleAdjacency G A) {πstar : ProbabilityMeasure S}
    (hfix : ∀ y : S, ∑ x : S, probMass πstar x * G πstar x y = probMass πstar y) :
    simcRate G hG A πstar = 0 :=
  le_antisymm
    ((simcRate_le_staticRate hG hA πstar).trans_eq (staticRate_eq_zero_of_fixedPoint hG hfix))
    zero_le

end FixedStateSpace
end RateFunctions

end Papers.arxiv_2304_01384
