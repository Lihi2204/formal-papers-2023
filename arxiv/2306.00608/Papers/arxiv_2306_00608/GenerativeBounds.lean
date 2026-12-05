module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Federici, David Ruhe, Patrick Forré,
   "On the Effectiveness of Hybrid Mutual Information Estimation", arXiv:2306.00608 (v1),
   https://arxiv.org/abs/2306.00608v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Papers.arxiv_2306_00608.Defs

import Mathlib.Probability.Kernel.Composition.RadonNikodym
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Generative Mutual Information Bounds (GM, Barber–Agakov, and DoE)

Formalization of Section 3.2 (`sections/mutual_information.tex`, "On the Generative Approach",
Eq. (13) `eq:I_r`, and Table 2 `tab:generative`) of Federici, Ruhe, and Forré (`arXiv:2306.00608v1`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_00608.variationalMILowerBound_condProposal_eq_kernel`,
  `Papers.arxiv_2306_00608.variationalMILowerBound_condProposal_le_doe_kernel`,
  `Papers.arxiv_2306_00608.variationalMILowerBound_condProposal_eq`: conditional proposal
  decomposition and Difference-of-Entropies (DoE) upper bound on general measurable spaces.
* `Papers.arxiv_2306_00608.variationalMILowerBound_eq_integral_log_add_shannonEntropyReal`:
  discrete GM decomposition $I_r(P, R) = \mathbb{E}_P[\log R(\{(x, y)\})] + H(P_X) + H(P_Y)$.
* `Papers.arxiv_2306_00608.variationalMILowerBound_condProposal_eq_add_shannonEntropyReal`:
  discrete Barber–Agakov identity $I_{r_{\mathbf{x}}}(P, \kappa) =
  \mathbb{E}_P[\log \kappa(x)(\{y\})] + H(P_Y)$ (Eq. 13).
* `Papers.arxiv_2306_00608.variationalMILowerBound_condProposal_eq_sub_klDiv`,
  `Papers.arxiv_2306_00608.variationalMILowerBound_condProposal_le_doe`: discrete DoE identity
  and marginal-surrogate inequality (Table 2).
* `Papers.arxiv_2306_00608.variationalMILowerBound_eq_gm_marginal_surrogate_sub_klDiv`,
  `Papers.arxiv_2306_00608.variationalMILowerBound_le_gm_marginal_surrogate`: discrete GM
  marginal-surrogate identity and inequality (Table 2).

## Source correspondence

* `sections/mutual_information.tex` (Section 3.2, `eq:I_r`, `tab:generative` GM/BA/DoE rows): all
  declarations in this module.

## Formalization Notes

None.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_00608

section ConditionalProposalsAndGenerativeBounds

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private lemma ae_rnDeriv_condProposal_pos (P : Measure (α × β)) [IsProbabilityMeasure P]
    (κ : Kernel α β) [IsMarkovKernel κ]
    (hPκ : P ≪ P.fst ⊗ₘ κ) (hP : P ≪ P.fst.prod P.snd) :
    ∀ᵐ z ∂P, 0 < (P.fst ⊗ₘ κ).rnDeriv (P.fst.prod P.snd) z ∧
      (P.fst ⊗ₘ κ).rnDeriv (P.fst.prod P.snd) z ≠ ∞ := by
  have hmul : P.rnDeriv (P.fst ⊗ₘ κ) * (P.fst ⊗ₘ κ).rnDeriv (P.fst.prod P.snd) =ᵐ[P]
      P.rnDeriv (P.fst.prod P.snd) :=
    hP.ae_eq (Measure.rnDeriv_mul_rnDeriv hPκ)
  filter_upwards [hmul, Measure.rnDeriv_pos hP,
    hP.ae_le (Measure.rnDeriv_lt_top (P.fst ⊗ₘ κ) (P.fst.prod P.snd))] with z hz hpos htop
  refine ⟨?_, htop.ne⟩
  rw [pos_iff_ne_zero]
  intro hzero
  rw [Pi.mul_apply, hzero, mul_zero] at hz
  rw [← hz] at hpos
  exact lt_irrefl 0 hpos

/-- **Conditional proposal decomposition via kernel Radon–Nikodym derivative**: for a
conditional generative proposal `condProposal P.fst κ = P.fst ⊗ₘ κ` and marginal variational
distribution $\nu$ on $\beta$,
`variationalMILowerBound P (condProposal P.fst κ)` equals
`∫ z, Real.log (κ.rnDeriv (Kernel.const α ν) z.1 z.2).toReal ∂P - (klDiv P.snd ν).toReal`. -/
theorem variationalMILowerBound_condProposal_eq_kernel
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (P : Measure (α × β)) [IsProbabilityMeasure P]
    (κ : Kernel α β) [IsMarkovKernel κ]
    (ν : Measure β) [IsProbabilityMeasure ν]
    (hPκ : P ≪ condProposal P.fst κ)
    (hP : P ≪ P.fst.prod P.snd) (hPν : P.snd ≪ ν)
    (hintκ : Integrable (fun z : α × β ↦
      Real.log (κ.rnDeriv (Kernel.const α ν) z.1 z.2).toReal) P)
    (hintν : Integrable (llr P.snd ν) P.snd) :
    variationalMILowerBound P (condProposal P.fst κ) =
      ∫ z, Real.log (κ.rnDeriv (Kernel.const α ν) z.1 z.2).toReal ∂P -
        (klDiv P.snd ν).toReal := by
  rw [condProposal_def] at hPκ ⊢
  have hprod_ac : P.fst.prod P.snd ≪ P.fst.prod ν :=
    Measure.AbsolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl hPν
  have hP_prodν : P ≪ P.fst.prod ν := hP.trans hprod_ac
  have hrn_κ : (P.fst ⊗ₘ κ).rnDeriv (P.fst.prod ν) =ᵐ[P]
      fun z ↦ κ.rnDeriv (Kernel.const α ν) z.1 z.2 := by
    refine hP_prodν.ae_eq ?_
    rw [← Measure.compProd_const]
    exact rnDeriv_measure_compProd_right P.fst κ (Kernel.const α ν)
  have hrn_snd : (P.fst.prod P.snd).rnDeriv (P.fst.prod ν) =ᵐ[P]
      fun z ↦ P.snd.rnDeriv ν z.2 := by
    refine hP_prodν.ae_eq ?_
    have h1 : (P.fst.prod P.snd).rnDeriv (P.fst.prod ν) =ᵐ[P.fst.prod ν]
        fun z ↦ (Kernel.const α P.snd).rnDeriv (Kernel.const α ν) z.1 z.2 := by
      rw [← Measure.compProd_const, ← Measure.compProd_const]
      exact rnDeriv_measure_compProd_right P.fst (Kernel.const α P.snd) (Kernel.const α ν)
    have h2 : (fun z : α × β ↦ (Kernel.const α P.snd).rnDeriv (Kernel.const α ν) z.1 z.2) =ᵐ[
        P.fst.prod ν] fun z ↦ P.snd.rnDeriv ν z.2 := by
      rw [← Measure.compProd_const]
      exact Measure.ae_compProd_of_ae_ae
        (measurableSet_eq_fun (Kernel.measurable_rnDeriv (Kernel.const α P.snd) (Kernel.const α ν))
          ((Measure.measurable_rnDeriv P.snd ν).comp measurable_snd))
        (ae_of_all _ fun _ ↦ Kernel.rnDeriv_eq_rnDeriv_measure)
    exact h1.trans h2
  have hrn_chain : (P.fst ⊗ₘ κ).rnDeriv (P.fst.prod P.snd) *
      (P.fst.prod P.snd).rnDeriv (P.fst.prod ν) =ᵐ[P]
      (P.fst ⊗ₘ κ).rnDeriv (P.fst.prod ν) :=
    hP.ae_eq (Measure.rnDeriv_mul_rnDeriv' hprod_ac)
  have hsnd_pos : ∀ᵐ z ∂P, 0 < P.snd.rnDeriv ν z.2 ∧ P.snd.rnDeriv ν z.2 ≠ ∞ := by
    have hae_snd : ∀ᵐ y ∂P.snd, 0 < P.snd.rnDeriv ν y ∧ P.snd.rnDeriv ν y ≠ ∞ := by
      filter_upwards [Measure.rnDeriv_pos hPν,
        hPν.ae_le (Measure.rnDeriv_lt_top P.snd ν)] with y hy1 hy2
      exact ⟨hy1, hy2.ne⟩
    exact ae_of_ae_map measurable_snd.aemeasurable hae_snd
  have hlog_ae : llr (P.fst ⊗ₘ κ) (P.fst.prod P.snd) =ᵐ[P]
      fun z ↦ Real.log (κ.rnDeriv (Kernel.const α ν) z.1 z.2).toReal - llr P.snd ν z.2 := by
    filter_upwards [ae_rnDeriv_condProposal_pos P κ hPκ hP, hrn_κ, hrn_snd, hrn_chain,
      hsnd_pos] with z ⟨ha_pos, ha_top⟩ hκ hsnd hmul ⟨hb_pos, hb_top⟩
    have ha_ne : ((P.fst ⊗ₘ κ).rnDeriv (P.fst.prod P.snd) z).toReal ≠ 0 :=
      (ENNReal.toReal_pos ha_pos.ne' ha_top).ne'
    have hb_ne : (P.snd.rnDeriv ν z.2).toReal ≠ 0 :=
      (ENNReal.toReal_pos hb_pos.ne' hb_top).ne'
    have hprod_eq : (κ.rnDeriv (Kernel.const α ν) z.1 z.2).toReal =
        ((P.fst ⊗ₘ κ).rnDeriv (P.fst.prod P.snd) z).toReal * (P.snd.rnDeriv ν z.2).toReal := by
      rw [← hκ, ← hmul, Pi.mul_apply, hsnd, ENNReal.toReal_mul]
    rw [llr_def, llr_def, hprod_eq, Real.log_mul ha_ne hb_ne, add_sub_cancel_right]
  have hint_sndP : Integrable (fun z : α × β ↦ llr P.snd ν z.2) P :=
    hintν.comp_measurable measurable_snd
  have hint_snd_eq : ∫ z : α × β, llr P.snd ν z.2 ∂P = (klDiv P.snd ν).toReal := by
    rw [toReal_klDiv_of_measure_eq hPν (by simp), Measure.snd]
    exact (integral_map measurable_snd.aemeasurable
      (stronglyMeasurable_llr P.snd ν).aestronglyMeasurable).symm
  rw [variationalMILowerBound_def, integral_congr_ae hlog_ae, integral_sub hintκ hint_sndP,
    hint_snd_eq]

/-- **General DoE upper bound (Table 2, `tab:generative`)**: on any countably generated measurable
spaces, the conditional proposal lower bound $I_{r_{\mathbf{x}}}(P, \kappa)$ never exceeds the
DoE surrogate $\mathbb{E}_P[\log(d\kappa / d\nu)]$ (with non-negative gap
$\mathrm{KL}(P_Y \Vert \nu)$). -/
theorem variationalMILowerBound_condProposal_le_doe_kernel
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (P : Measure (α × β)) [IsProbabilityMeasure P]
    (κ : Kernel α β) [IsMarkovKernel κ]
    (ν : Measure β) [IsProbabilityMeasure ν]
    (hPκ : P ≪ condProposal P.fst κ)
    (hP : P ≪ P.fst.prod P.snd) (hPν : P.snd ≪ ν)
    (hintκ : Integrable (fun z : α × β ↦
      Real.log (κ.rnDeriv (Kernel.const α ν) z.1 z.2).toReal) P)
    (hintν : Integrable (llr P.snd ν) P.snd) :
    variationalMILowerBound P (condProposal P.fst κ) ≤
      ∫ z, Real.log (κ.rnDeriv (Kernel.const α ν) z.1 z.2).toReal ∂P := by
  rw [variationalMILowerBound_condProposal_eq_kernel P κ ν hPκ hP hPν hintκ hintν]
  exact sub_le_self _ ENNReal.toReal_nonneg

/-- **Pointwise conditional proposal decomposition**: on countable discrete $\alpha$ (in
particular all finite discrete spaces),
`variationalMILowerBound P (condProposal P.fst κ)` equals
`∫ z, Real.log ((κ z.1).rnDeriv ν z.2).toReal ∂P - (klDiv P.snd ν).toReal`. -/
theorem variationalMILowerBound_condProposal_eq [Countable α] [MeasurableSingletonClass α]
    (P : Measure (α × β)) [IsProbabilityMeasure P]
    (κ : Kernel α β) [IsMarkovKernel κ]
    (ν : Measure β) [IsProbabilityMeasure ν]
    (hPκ : P ≪ condProposal P.fst κ)
    (hP : P ≪ P.fst.prod P.snd) (hPν : P.snd ≪ ν)
    (hintκ : Integrable (fun z : α × β ↦ Real.log ((κ z.1).rnDeriv ν z.2).toReal) P)
    (hintν : Integrable (llr P.snd ν) P.snd) :
    variationalMILowerBound P (condProposal P.fst κ) =
      ∫ z, Real.log ((κ z.1).rnDeriv ν z.2).toReal ∂P - (klDiv P.snd ν).toReal := by
  have hae : (fun z : α × β ↦ Real.log (κ.rnDeriv (Kernel.const α ν) z.1 z.2).toReal) =ᵐ[P]
      fun z ↦ Real.log ((κ z.1).rnDeriv ν z.2).toReal := by
    have hprod_ac : P.fst.prod P.snd ≪ P.fst.prod ν :=
      Measure.AbsolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl hPν
    refine (hP.trans hprod_ac).ae_eq ?_
    have hprod : (fun z : α × β ↦ κ.rnDeriv (Kernel.const α ν) z.1 z.2) =ᵐ[P.fst.prod ν]
        fun z ↦ (κ z.1).rnDeriv ν z.2 := by
      rw [← Measure.compProd_const]
      exact Measure.ae_compProd_of_ae_ae
        (measurableSet_eq_fun (Kernel.measurable_rnDeriv κ (Kernel.const α ν))
          (measurable_from_prod_countable_right fun a ↦ Measure.measurable_rnDeriv (κ a) ν))
        (ae_of_all _ fun _ ↦ Kernel.rnDeriv_eq_rnDeriv_measure)
    filter_upwards [hprod] with z hz
    rw [hz]
  have hintκ' : Integrable (fun z : α × β ↦
      Real.log (κ.rnDeriv (Kernel.const α ν) z.1 z.2).toReal) P :=
    (integrable_congr hae).mpr hintκ
  rw [variationalMILowerBound_condProposal_eq_kernel P κ ν hPκ hP hPν hintκ' hintν,
    integral_congr_ae hae]

private lemma measureReal_fst_singleton_eq_sum [Fintype β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (P : Measure (α × β)) [IsFiniteMeasure P] (x : α) :
    P.fst.real {x} = ∑ y : β, P.real {(x, y)} := by
  have hpre : Prod.fst ⁻¹' ({x} : Set α) =
      ⋃ y ∈ (Finset.univ : Finset β), ({(x, y)} : Set (α × β)) := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [Measure.real, Measure.fst_apply (measurableSet_singleton x), hpre,
    measure_biUnion_finset (fun y₁ _ y₂ _ hne ↦ Set.disjoint_singleton.mpr (by simp [hne]))
      (fun y _ ↦ measurableSet_singleton _),
    ENNReal.toReal_sum (fun y _ ↦ measure_ne_top P _)]
  rfl

private lemma measureReal_snd_singleton_eq_sum [Fintype α] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (P : Measure (α × β)) [IsFiniteMeasure P] (y : β) :
    P.snd.real {y} = ∑ x : α, P.real {(x, y)} := by
  have hpre : Prod.snd ⁻¹' ({y} : Set β) =
      ⋃ x ∈ (Finset.univ : Finset α), ({(x, y)} : Set (α × β)) := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [Measure.real, Measure.snd_apply (measurableSet_singleton y), hpre,
    measure_biUnion_finset (fun x₁ _ x₂ _ hne ↦ Set.disjoint_singleton.mpr (by simp [hne]))
      (fun x _ ↦ measurableSet_singleton _),
    ENNReal.toReal_sum (fun x _ ↦ measure_ne_top P _)]
  rfl

/-- **Discrete GM decomposition (Section 3.2, line 101)**: on finite discrete spaces,
$$I_r(P, R) = \mathbb{E}_P[\log R(\{(x, y)\})] + H(P_X) + H(P_Y).$$ -/
theorem variationalMILowerBound_eq_integral_log_add_shannonEntropyReal
    [Fintype α] [Fintype β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (P R : Measure (α × β)) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hPR : P ≪ R) :
    variationalMILowerBound P R =
      ∫ z, Real.log (R.real {z}) ∂P + shannonEntropyReal P.fst + shannonEntropyReal P.snd := by
  rw [variationalMILowerBound_def, integral_fintype Integrable.of_finite,
    integral_fintype Integrable.of_finite, shannonEntropyReal_def, shannonEntropyReal_def]
  simp_rw [smul_eq_mul]
  have hterm : ∀ z : α × β,
      P.real {z} * llr R (P.fst.prod P.snd) z =
        P.real {z} * Real.log (R.real {z}) +
          P.real {z} * (-Real.log (P.fst.real {z.1})) +
          P.real {z} * (-Real.log (P.snd.real {z.2})) := by
    rintro ⟨x, y⟩
    by_cases hPz : P {(x, y)} = 0
    · have hPzR : P.real {(x, y)} = 0 := by simp [Measure.real, hPz]
      simp [hPzR]
    · have hRz0 : R {(x, y)} ≠ 0 := fun h0 ↦ hPz (hPR h0)
      have hRzR : R.real {(x, y)} ≠ 0 :=
        (ENNReal.toReal_pos hRz0 (measure_ne_top R _)).ne'
      have hPx0 : P.fst {x} ≠ 0 := by
        rw [Measure.fst_apply (measurableSet_singleton x)]
        intro h0
        exact hPz (measure_mono_null (fun w hw ↦ by simp at hw; simp [hw]) h0)
      have hPy0 : P.snd {y} ≠ 0 := by
        rw [Measure.snd_apply (measurableSet_singleton y)]
        intro h0
        exact hPz (measure_mono_null (fun w hw ↦ by simp at hw; simp [hw]) h0)
      have hPxR : P.fst.real {x} ≠ 0 :=
        (ENNReal.toReal_pos hPx0 (measure_ne_top P.fst _)).ne'
      have hPyR : P.snd.real {y} ≠ 0 :=
        (ENNReal.toReal_pos hPy0 (measure_ne_top P.snd _)).ne'
      have hprod_meas : (P.fst.prod P.snd) {(x, y)} = P.fst {x} * P.snd {y} := by
        rw [← Set.singleton_prod_singleton, Measure.prod_prod]
      have hprod_ne0 : (P.fst.prod P.snd) {(x, y)} ≠ 0 := by
        rw [hprod_meas]
        exact mul_ne_zero hPx0 hPy0
      have hprod_real : (P.fst.prod P.snd).real {(x, y)} = P.fst.real {x} * P.snd.real {y} := by
        rw [Measure.real, hprod_meas, ENNReal.toReal_mul]
        rfl
      rw [Measure.llr_eq_log_real_div_real_singleton R (P.fst.prod P.snd) (x, y) hprod_ne0
        (measure_ne_top _ _), hprod_real,
        Real.log_div hRzR (mul_ne_zero hPxR hPyR), Real.log_mul hPxR hPyR]
      ring
  rw [Finset.sum_congr rfl fun z _ ↦ hterm z, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsumX : ∑ z : α × β, P.real {z} * (-Real.log (P.fst.real {z.1})) =
      ∑ x : α, Real.negMulLog (P.fst.real {x}) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only
    rw [← Finset.sum_mul, ← measureReal_fst_singleton_eq_sum P x, Real.negMulLog_def]
    ring
  have hsumY : ∑ z : α × β, P.real {z} * (-Real.log (P.snd.real {z.2})) =
      ∑ y : β, Real.negMulLog (P.snd.real {y}) := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only
    rw [← Finset.sum_mul, ← measureReal_snd_singleton_eq_sum P y, Real.negMulLog_def]
    ring
  rw [hsumX, hsumY]

/-- **Discrete Barber–Agakov bound (Eq. 13, `eq:I_r`)**: on finite discrete spaces, for a
conditional proposal `condProposal P.fst κ`,
$$I_{r_{\mathbf{x}}}(P, \kappa) = \mathbb{E}_P[\log \kappa(x)(\{y\})] + H(P_Y).$$ -/
theorem variationalMILowerBound_condProposal_eq_add_shannonEntropyReal
    [Finite α] [Fintype β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (P : Measure (α × β)) [IsProbabilityMeasure P]
    (κ : Kernel α β) [IsMarkovKernel κ]
    (hPκ : P ≪ condProposal P.fst κ) :
    variationalMILowerBound P (condProposal P.fst κ) =
      ∫ z, Real.log ((κ z.1).real {z.2}) ∂P + shannonEntropyReal P.snd := by
  classical
  let _ := Fintype.ofFinite α
  have : IsProbabilityMeasure (condProposal P.fst κ) := by
    rw [condProposal_def]
    infer_instance
  have hcond_real : ∀ x y,
      (condProposal P.fst κ).real {(x, y)} = P.fst.real {x} * (κ x).real {y} := by
    intro x y
    rw [condProposal_def, Measure.real, Measure.compProd_apply (measurableSet_singleton _)]
    have hpre : ∀ a : α, Prod.mk a ⁻¹' ({(x, y)} : Set (α × β)) =
        if a = x then ({y} : Set β) else ∅ := by
      intro a
      ext b
      by_cases hax : a = x <;> simp [hax]
    simp_rw [hpre]
    have hlint : ∫⁻ a, κ a (if a = x then ({y} : Set β) else ∅) ∂P.fst =
        P.fst {x} * κ x {y} := by
      rw [lintegral_fintype, Finset.sum_eq_single x]
      · simp [mul_comm]
      · intro a _ hax
        simp [hax]
      · intro hx
        exact absurd (Finset.mem_univ x) hx
    rw [hlint, ENNReal.toReal_mul]
    rfl
  rw [variationalMILowerBound_eq_integral_log_add_shannonEntropyReal P (condProposal P.fst κ) hPκ,
    integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite,
    shannonEntropyReal_def]
  simp_rw [smul_eq_mul]
  have hsplit : ∀ z : α × β,
      P.real {z} * Real.log ((condProposal P.fst κ).real {z}) =
        P.real {z} * Real.log (P.fst.real {z.1}) +
          P.real {z} * Real.log ((κ z.1).real {z.2}) := by
    rintro ⟨x, y⟩
    by_cases hPz : P {(x, y)} = 0
    · have hPzR : P.real {(x, y)} = 0 := by simp [Measure.real, hPz]
      simp [hPzR]
    · have hcond0 : condProposal P.fst κ {(x, y)} ≠ 0 := fun h0 ↦ hPz (hPκ h0)
      have hcondR : (condProposal P.fst κ).real {(x, y)} ≠ 0 :=
        (ENNReal.toReal_pos hcond0 (measure_ne_top _ _)).ne'
      rw [hcond_real] at hcondR ⊢
      obtain ⟨hxR, hκR⟩ := mul_ne_zero_iff.mp hcondR
      rw [Real.log_mul hxR hκR, mul_add]
  rw [Finset.sum_congr rfl fun z _ ↦ hsplit z, Finset.sum_add_distrib]
  have hcancel : ∑ z : α × β, P.real {z} * Real.log (P.fst.real {z.1}) +
      ∑ x : α, Real.negMulLog (P.fst.real {x}) = 0 := by
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    dsimp only
    rw [← Finset.sum_mul, ← measureReal_fst_singleton_eq_sum P x, Real.negMulLog_def]
    ring
  linarith

private lemma toReal_klDiv_snd_eq_neg_shannonEntropy_sub [Finite α] [Fintype β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (P : Measure (α × β)) [IsProbabilityMeasure P]
    (ν : Measure β) [IsProbabilityMeasure ν] (hPν : P.snd ≪ ν) :
    (klDiv P.snd ν).toReal =
      -shannonEntropyReal P.snd - ∫ z : α × β, Real.log (ν.real {z.2}) ∂P := by
  let _ := Fintype.ofFinite α
  rw [toReal_klDiv_of_measure_eq hPν (by simp), integral_fintype Integrable.of_finite,
    integral_fintype Integrable.of_finite, shannonEntropyReal_def]
  simp_rw [smul_eq_mul]
  have hsplit : ∀ y : β,
      P.snd.real {y} * llr P.snd ν y =
        -Real.negMulLog (P.snd.real {y}) - P.snd.real {y} * Real.log (ν.real {y}) := by
    intro y
    by_cases hPy0 : P.snd {y} = 0
    · have hPyR : P.snd.real {y} = 0 := by simp [Measure.real, hPy0]
      simp [hPyR]
    · have hν0 : ν {y} ≠ 0 := fun h0 ↦ hPy0 (hPν h0)
      have hPyR : P.snd.real {y} ≠ 0 :=
        (ENNReal.toReal_pos hPy0 (measure_ne_top P.snd _)).ne'
      have hνR : ν.real {y} ≠ 0 :=
        (ENNReal.toReal_pos hν0 (measure_ne_top ν _)).ne'
      rw [Measure.llr_eq_log_real_div_real_singleton P.snd ν y hν0 (measure_ne_top _ _),
        Real.log_div hPyR hνR, Real.negMulLog_def]
      ring
  rw [Finset.sum_congr rfl fun y _ ↦ hsplit y, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hsumY : ∑ z : α × β, P.real {z} * Real.log (ν.real {z.2}) =
      ∑ y : β, P.snd.real {y} * Real.log (ν.real {y}) := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only
    rw [← Finset.sum_mul, ← measureReal_snd_singleton_eq_sum P y]
  rw [← hsumY]

/-- **Discrete DoE identity (Table 2, `tab:generative`)**: on finite discrete spaces,
`variationalMILowerBound P (condProposal P.fst κ)` equals
`∫ z, Real.log ((κ z.1).real {z.2}) ∂P - ∫ z, Real.log (ν.real {z.2}) ∂P`
minus `(klDiv P.snd ν).toReal`. -/
theorem variationalMILowerBound_condProposal_eq_sub_klDiv
    [Finite α] [Finite β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (P : Measure (α × β)) [IsProbabilityMeasure P]
    (κ : Kernel α β) [IsMarkovKernel κ]
    (ν : Measure β) [IsProbabilityMeasure ν]
    (hPκ : P ≪ condProposal P.fst κ) (hPν : P.snd ≪ ν) :
    variationalMILowerBound P (condProposal P.fst κ) =
      ∫ z, Real.log ((κ z.1).real {z.2}) ∂P - ∫ z, Real.log (ν.real {z.2}) ∂P -
        (klDiv P.snd ν).toReal := by
  let _ := Fintype.ofFinite β
  rw [variationalMILowerBound_condProposal_eq_add_shannonEntropyReal P κ hPκ,
    toReal_klDiv_snd_eq_neg_shannonEntropy_sub P ν hPν]
  ring

/-- **Discrete DoE lower bound (Table 2, `tab:generative`)**: on finite discrete spaces, for a
conditional proposal `condProposal P.fst κ` and marginal variational law $\nu$ on $\beta$,
`variationalMILowerBound P (condProposal P.fst κ)` is at most
`∫ z, Real.log ((κ z.1).real {z.2}) ∂P - ∫ z, Real.log (ν.real {z.2}) ∂P`. -/
theorem variationalMILowerBound_condProposal_le_doe
    [Finite α] [Finite β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (P : Measure (α × β)) [IsProbabilityMeasure P]
    (κ : Kernel α β) [IsMarkovKernel κ]
    (ν : Measure β) [IsProbabilityMeasure ν]
    (hPκ : P ≪ condProposal P.fst κ) (hPν : P.snd ≪ ν) :
    variationalMILowerBound P (condProposal P.fst κ) ≤
      ∫ z, Real.log ((κ z.1).real {z.2}) ∂P - ∫ z, Real.log (ν.real {z.2}) ∂P := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  rw [variationalMILowerBound_condProposal_eq_sub_klDiv P κ ν hPκ hPν]
  exact sub_le_self _ ENNReal.toReal_nonneg

/-- **Discrete GM marginal-surrogate identity (Table 2, `tab:generative`)**: on finite discrete
spaces, replacing the unknown marginals $P_X, P_Y$ in the GM objective by variational marginals
$\mu, \nu$ equals $\mathbb{E}_P[\log R - \log \mu - \log \nu] -
\mathrm{KL}(P_X \Vert \mu) - \mathrm{KL}(P_Y \Vert \nu)$. -/
theorem variationalMILowerBound_eq_gm_marginal_surrogate_sub_klDiv
    [Finite α] [Finite β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (P R : Measure (α × β)) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (ν : Measure β) [IsProbabilityMeasure ν]
    (hPR : P ≪ R) (hPμ : P.fst ≪ μ) (hPν : P.snd ≪ ν) :
    variationalMILowerBound P R =
      ∫ z, Real.log (R.real {z}) ∂P -
        ∫ z, Real.log (μ.real {z.1}) ∂P -
        ∫ z, Real.log (ν.real {z.2}) ∂P -
        (klDiv P.fst μ).toReal - (klDiv P.snd ν).toReal := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  have hkl_fst : (klDiv P.fst μ).toReal =
      -shannonEntropyReal P.fst - ∫ z : α × β, Real.log (μ.real {z.1}) ∂P := by
    have hswap : (P.map Prod.swap).snd = P.fst := Measure.snd_map_swap
    have hswap_ac : (P.map Prod.swap).snd ≪ μ := by rwa [hswap]
    have h := toReal_klDiv_snd_eq_neg_shannonEntropy_sub (P.map Prod.swap) μ hswap_ac
    rw [hswap, integral_map measurable_swap.aemeasurable
      (Measurable.of_discrete).aestronglyMeasurable] at h
    exact h
  have hkl_snd : (klDiv P.snd ν).toReal =
      -shannonEntropyReal P.snd - ∫ z : α × β, Real.log (ν.real {z.2}) ∂P :=
    toReal_klDiv_snd_eq_neg_shannonEntropy_sub P ν hPν
  rw [variationalMILowerBound_eq_integral_log_add_shannonEntropyReal P R hPR, hkl_fst, hkl_snd]
  ring

/-- **Discrete GM marginal-surrogate bound (Table 2, `tab:generative`)**: on finite discrete
spaces, replacing the unknown marginals $P_X, P_Y$ in the GM objective by variational marginals
$\mu, \nu$ yields a lower bound on $I_r(P, R)$ with gap
$\mathrm{KL}(P_X \Vert \mu) + \mathrm{KL}(P_Y \Vert \nu)$. -/
theorem variationalMILowerBound_le_gm_marginal_surrogate
    [Finite α] [Finite β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (P R : Measure (α × β)) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (ν : Measure β) [IsProbabilityMeasure ν]
    (hPR : P ≪ R) (hPμ : P.fst ≪ μ) (hPν : P.snd ≪ ν) :
    variationalMILowerBound P R ≤
      ∫ z, Real.log (R.real {z}) ∂P -
        ∫ z, Real.log (μ.real {z.1}) ∂P -
        ∫ z, Real.log (ν.real {z.2}) ∂P := by
  rw [variationalMILowerBound_eq_gm_marginal_surrogate_sub_klDiv P R μ ν hPR hPμ hPν]
  have h1 : 0 ≤ (klDiv P.fst μ).toReal := ENNReal.toReal_nonneg
  have h2 : 0 ≤ (klDiv P.snd ν).toReal := ENNReal.toReal_nonneg
  linarith

end ConditionalProposalsAndGenerativeBounds

end Papers.arxiv_2306_00608
