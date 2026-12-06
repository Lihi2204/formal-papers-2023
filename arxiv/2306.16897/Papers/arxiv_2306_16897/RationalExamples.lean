module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, "On the exact survival
   probability by setting discrete random variables in E. Sparre Andersen's model",
   arXiv:2306.16897, https://arxiv.org/abs/2306.16897, DOI:
   https://doi.org/10.3934/puqr.2023020. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Geometric
public import Papers.arxiv_2306_16897.ExactSurvival

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Rational and Algebraic Survival Examples

Formalization of Examples 1 and 2 (`sn-article.tex`,
lines 707–786), proved under standard Lean axioms (`ex1Measure` Bernoulli/two-unit and
`ex2Measure` `Geometric(1/2)`/`Binomial(4,1/2)`).
-/

public section
noncomputable section
namespace Papers.arxiv_2306_16897
open Filter MeasureTheory Metric ProbabilityTheory Topology
open scoped BigOperators ENNReal MeasureTheory

section Helpers
private lemma real_lt_one_of_norm_lt {x : ℝ} (h : ‖(x : ℂ)‖ < 1) : x < 1 :=
  (abs_lt.1 (by simpa only [Complex.norm_real, Real.norm_eq_abs] using h)).2
private lemma real_le_one_of_norm_le {x : ℝ} (h : ‖(x : ℂ)‖ ≤ 1) : x ≤ 1 :=
  (abs_le.1 (by simpa only [Complex.norm_real, Real.norm_eq_abs] using h)).2

private lemma prod_infinitePi_laws {μ₁ μ₂ : Measure ℕ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    let P := (Measure.infinitePi fun _ : ℕ ↦ μ₁).prod (Measure.infinitePi fun _ : ℕ ↦ μ₂)
    (∀ k, HasLaw (fun ω : (ℕ → ℕ) × (ℕ → ℕ) ↦ ω.1 k) μ₁ P) ∧
      (∀ k, HasLaw (fun ω : (ℕ → ℕ) × (ℕ → ℕ) ↦ ω.2 k) μ₂ P) ∧
      iIndepFun (fun n (ω : (ℕ → ℕ) × (ℕ → ℕ)) ↦ ω.1 n) P ∧
      iIndepFun (fun n (ω : (ℕ → ℕ) × (ℕ → ℕ)) ↦ ω.2 n) P ∧
      IndepFun (fun ω : (ℕ → ℕ) × (ℕ → ℕ) ↦ ω.1) (fun ω ↦ ω.2) P ∧
      (∀ k, IdentDistrib (fun ω : (ℕ → ℕ) × (ℕ → ℕ) ↦ ω.1 k) (fun ω ↦ ω.1 0) P P) ∧
      (∀ k, IdentDistrib (fun ω : (ℕ → ℕ) × (ℕ → ℕ) ↦ ω.2 k) (fun ω ↦ ω.2 0) P P) := by
  intro P
  have hL {f : (ℕ → ℕ) × (ℕ → ℕ) → ℕ → ℕ} {μ : Measure ℕ} [IsProbabilityMeasure μ]
      (hf : MeasurePreserving f P (Measure.infinitePi fun _ : ℕ ↦ μ)) :
      (∀ k, HasLaw (fun ω ↦ f ω k) μ P) ∧ iIndepFun (fun n ω ↦ f ω n) P ∧
        (∀ k, IdentDistrib (fun ω ↦ f ω k) (fun ω ↦ f ω 0) P P) := by
    have h k : HasLaw (fun ω ↦ f ω k) μ P :=
      ⟨((measurable_pi_apply k).comp hf.measurable).aemeasurable,
       (Measure.map_map (measurable_pi_apply k) hf.measurable).symm.trans
         (by rw [hf.map_eq, Measure.infinitePi_map_eval])⟩
    exact ⟨h, (iIndepFun_iff_map_fun_eq_infinitePi_map₀' fun k ↦ (h k).aemeasurable).2
      (by rw [hf.map_eq]; congr 1; funext k; exact (h k).map_eq.symm),
     fun k ↦ ⟨(h k).aemeasurable, (h 0).aemeasurable, by rw [(h k).map_eq, (h 0).map_eq]⟩⟩
  have h1 := hL measurePreserving_fst; have h2 := hL measurePreserving_snd
  exact ⟨h1.1, h2.1, h1.2.1, h2.2.1, indepFun_prod measurable_id measurable_id, h1.2.2, h2.2.2⟩

private lemma integrable_natCast_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Ω → ℕ} (hZm : AEMeasurable Z P) {c : ℕ} (hZ : ∀ᵐ ω ∂P, Z ω ≤ c) :
    Integrable (fun ω ↦ (Z ω : ℝ)) P :=
  (integrable_const (c : ℝ)).mono'
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable hZm).aestronglyMeasurable
    (hZ.mono fun _ h ↦ by rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast h)

private lemma stepPmf_eq_sum_range {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℕ} {m : ℕ} (hXY : IndepFun X Y P) (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hm : ∀ᵐ ω ∂P, Y ω ≤ m) (j : ℤ) :
    stepPmf P X Y j = ∑ k ∈ Finset.range (m + 1), if 0 ≤ j + (k : ℤ) then
      P.real {ω | X ω = (j + (k : ℤ)).toNat} * P.real {ω | Y ω = k} else 0 := by
  let A : ℕ → Set Ω := fun k ↦ {ω | (X ω : ℤ) = j + k} ∩ {ω | Y ω = k}
  have hU : {ω | (X ω : ℤ) - (Y ω : ℤ) = j} =ᵐ[P] ⋃ k ∈ Finset.range (m + 1), A k := by
    rw [eventuallyEqSet_iff]; filter_upwards [hm] with ω hYm
    simp only [A, Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨Y ω, by omega, by omega, rfl⟩, fun ⟨k, _, h1, h2⟩ ↦ by omega⟩
  rw [stepPmf_def, measureReal_congr hU, measureReal_def, measure_biUnion_finset₀ (f := A)
    (fun _ _ _ _ hab ↦ (Set.disjoint_left.2 fun _ h1 h2 ↦ by
      dsimp only [A] at h1 h2; exact hab (h1.2.symm.trans h2.2)).aedisjoint)
    (fun k _ ↦ (((measurable_of_countable (Nat.cast : ℕ → ℤ)).comp_aemeasurable
      hX).nullMeasurable (measurableSet_singleton _)).inter (hY.nullMeasurable
      (measurableSet_singleton _))), ENNReal.toReal_sum fun k _ ↦ measure_ne_top P (A k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs
  · exact (show A k = {ω | X ω = (j + (k : ℤ)).toNat} ∩ {ω | Y ω = k} by
      ext ω; simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq]; omega) ▸
      (congrArg ENNReal.toReal (hXY.measure_inter_preimage_eq_mul _ _
        (measurableSet_singleton _) (measurableSet_singleton _))).trans ENNReal.toReal_mul
  · simp [show A k = ∅ by ext ω; simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false]; omega]

private lemma survGenFun_mul_cleared_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℕ → Ω → ℕ} {m : ℕ} (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P)
    (hidX : ∀ k, IdentDistrib (X k) (X 0) P P) (hidY : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ m) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P) {s : ℂ} (hs : ‖s‖ < 1) :
    survGenFun P X Y s * (clearedStepGenFun P (X 0) (Y 0) m s - s ^ m) =
      ∑ i ∈ Finset.range m, (walkMaxPmf P X Y i : ℂ) * ∑ j ∈ Finset.range (m - i),
        s ^ (j + i) * (stepCdf P (X 0) (Y 0) (-(m : ℤ) + j) : ℂ) := by
  have := hX.isProbabilityMeasure
  rw [survGenFun_eq_walkMaxPgf_div P (fun k ↦ (hidX k).aemeasurable_fst)
    (fun k ↦ (hidY k).aemeasurable_fst) hs, div_mul_eq_mul_div,
    div_eq_iff (sub_ne_zero.2 fun h1 ↦ hs.ne (by rw [← h1, norm_one]))]
  linear_combination -(mul_one_sub_survNum_eq (m := m) hX hY hXY hidX hidY hm hintX hnet hs.le)
end Helpers

/-! ### 1. Example 1: Symmetric Bernoulli Claims and Two-Unit Premiums (`m = 2, c = 2`) -/
section Example1
private lemma ex1_half_add_half : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
  rw [← ENNReal.add_div]; norm_num; exact ENNReal.div_self (by norm_num) (by norm_num)
/-- Two-point uniform PMF on `{0, 1}` with weights `1 / 2`. -/
@[nolint defsWithUnderscore]
def ex1Pmf : PMF ℕ := twoPointNatPmf 0 1 (by decide) (1 / 2) (1 / 2) ex1_half_add_half
/-- Evaluation formula for `ex1Pmf`. -/
@[simp] theorem ex1Pmf_apply (k : ℕ) :
    ex1Pmf k = if k = 0 then (1 / 2 : ℝ≥0∞) else if k = 1 then 1 / 2 else 0 := by rfl
/-- Canonical product probability measure for Ex. 1 (`X_n, θ_n` i.i.d. uniform `{0, 1}`). -/
@[nolint defsWithUnderscore]
def ex1Measure : Measure ((ℕ → ℕ) × (ℕ → ℕ)) :=
  (Measure.infinitePi fun _ : ℕ ↦ ex1Pmf.toMeasure).prod
    (Measure.infinitePi fun _ : ℕ ↦ ex1Pmf.toMeasure)
/-- Definitional expansion of `ex1Measure`. -/
theorem ex1Measure_def : ex1Measure = (Measure.infinitePi fun _ : ℕ ↦ ex1Pmf.toMeasure).prod
    (Measure.infinitePi fun _ : ℕ ↦ ex1Pmf.toMeasure) := by rfl
/-- `ex1Measure` is a probability measure. -/
instance instIsProbabilityMeasureEx1Measure : IsProbabilityMeasure ex1Measure := by
  rw [ex1Measure_def]; infer_instance
/-- Claim sequence `X_n` in Example 1. -/
@[nolint defsWithUnderscore]
def ex1ClaimSeq (n : ℕ) (ω : (ℕ → ℕ) × (ℕ → ℕ)) : ℕ := ω.1 n
/-- Definitional expansion of `ex1ClaimSeq`. -/
theorem ex1ClaimSeq_def : ex1ClaimSeq = fun n ω ↦ ω.1 n := by rfl
/-- Evaluation formula for `ex1ClaimSeq`. -/
@[simp] theorem ex1ClaimSeq_apply (n : ℕ) (ω : (ℕ → ℕ) × (ℕ → ℕ)) :
    ex1ClaimSeq n ω = ω.1 n := by rfl
/-- Inter-arrival sequence `θ_n` in Example 1. -/
@[nolint defsWithUnderscore]
def ex1ThetaSeq (n : ℕ) (ω : (ℕ → ℕ) × (ℕ → ℕ)) : ℕ := ω.2 n
/-- Definitional expansion of `ex1ThetaSeq`. -/
theorem ex1ThetaSeq_def : ex1ThetaSeq = fun n ω ↦ ω.2 n := by rfl
/-- Evaluation formula for `ex1ThetaSeq`. -/
@[simp] theorem ex1ThetaSeq_apply (n : ℕ) (ω : (ℕ → ℕ) × (ℕ → ℕ)) :
    ex1ThetaSeq n ω = ω.2 n := by rfl
/-- Integer premium step sequence `Y_n = 2 θ_n` in Example 1. -/
@[nolint defsWithUnderscore]
def ex1PremSeq (n : ℕ) (ω : (ℕ → ℕ) × (ℕ → ℕ)) : ℕ := 2 * ω.2 n
/-- Definitional expansion of `ex1PremSeq`. -/
theorem ex1PremSeq_def : ex1PremSeq = fun n ω ↦ 2 * ω.2 n := by rfl
/-- Evaluation formula for `ex1PremSeq`. -/
@[simp] theorem ex1PremSeq_apply (n : ℕ) (ω : (ℕ → ℕ) × (ℕ → ℕ)) :
    ex1PremSeq n ω = 2 * ω.2 n := by rfl

/-- Independence, identical distribution, support bounds, and claim integrability in Example 1. -/
theorem ex1_model_laws :
    iIndepFun ex1ClaimSeq ex1Measure ∧ iIndepFun ex1PremSeq ex1Measure ∧
      IndepFun (fun ω k ↦ ex1ClaimSeq k ω) (fun ω k ↦ ex1PremSeq k ω) ex1Measure ∧
      (∀ k, IdentDistrib (ex1ClaimSeq k) (ex1ClaimSeq 0) ex1Measure ex1Measure) ∧
      (∀ k, IdentDistrib (ex1PremSeq k) (ex1PremSeq 0) ex1Measure ex1Measure) ∧
      (∀ k, ∀ᵐ ω ∂ex1Measure, ex1ClaimSeq k ω = 0 ∨ ex1ClaimSeq k ω = 1) ∧
      (∀ k, ∀ᵐ ω ∂ex1Measure, ex1ThetaSeq k ω = 0 ∨ ex1ThetaSeq k ω = 1) ∧
      (∀ᵐ ω ∂ex1Measure, ex1PremSeq 0 ω ≤ 2) ∧
      Integrable (fun ω ↦ (ex1ClaimSeq 0 ω : ℝ)) ex1Measure := by
  let μ := Measure.infinitePi fun _ : ℕ ↦ ex1Pmf.toMeasure
  obtain ⟨_, _, hiX, hiθ, hXYθ, hidX, hidθ⟩ :=
    prod_infinitePi_laws (μ₁ := ex1Pmf.toMeasure) (μ₂ := ex1Pmf.toMeasure)
  have hm := ae_mem_twoPoint_infinitePi (a := 0) (b := 1) (by decide) ex1_half_add_half
  have hX k : ∀ᵐ ω ∂ex1Measure, ex1ClaimSeq k ω = 0 ∨ ex1ClaimSeq k ω = 1 :=
    ex1Measure_def ▸ (measurePreserving_fst (μ := μ) (ν := μ)).quasiMeasurePreserving.ae (hm k)
  have hθ k : ∀ᵐ ω ∂ex1Measure, ex1ThetaSeq k ω = 0 ∨ ex1ThetaSeq k ω = 1 :=
    ex1Measure_def ▸ (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae (hm k)
  exact ⟨ex1Measure_def ▸ hiX, ex1Measure_def ▸ hiθ.comp (fun _ k ↦ 2 * k)
    fun _ ↦ measurable_of_countable _, ex1Measure_def ▸ hXYθ.comp measurable_id
    (measurable_pi_iff.2 fun k ↦ (measurable_of_countable _).comp (measurable_pi_apply k)),
    ex1Measure_def ▸ hidX, fun k ↦ ex1Measure_def ▸ (hidθ k).comp (measurable_of_countable _),
    hX, hθ, (hθ 0).mono fun _ h ↦ by simp only [ex1PremSeq_apply, ex1ThetaSeq_apply] at h ⊢; omega,
    integrable_natCast_le (c := 1) ((measurable_pi_apply 0).comp measurable_fst).aemeasurable
      ((hX 0).mono fun _ h ↦ by rcases h with h | h <;> omega)⟩

private lemma ex1_pmf_real :
    (∀ k, ex1Measure.real {ω | ex1ClaimSeq 0 ω = k} = if k = 0 ∨ k = 1 then 1 / 2 else 0) ∧
    (∀ k, ex1Measure.real {ω | ex1PremSeq 0 ω = k} = if k = 0 ∨ k = 2 then 1 / 2 else 0) := by
  have hc {f : (ℕ → ℕ) × (ℕ → ℕ) → ℕ} (hf : HasLaw f ex1Pmf.toMeasure ex1Measure) (k : ℕ) :
      ex1Measure.real {ω | f ω = k} = if k = 0 ∨ k = 1 then 1 / 2 else 0 := by
    rw [hf.measureReal_eq (measurableSet_singleton k), show {x : ℕ | x = k} = {k} from rfl,
      measureReal_def, PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k), ex1Pmf_apply]
    rcases eq_or_ne k 0 with rfl | h0; · norm_num
    rcases eq_or_ne k 1 with rfl | h1; · norm_num
    simp [h0, h1]
  refine ⟨fun k ↦ hc ((ex1Measure_def ▸ prod_infinitePi_laws).1 0) k, fun k ↦ ?_⟩
  have hθ := hc ((ex1Measure_def ▸ prod_infinitePi_laws).2.1 0)
  rcases eq_or_ne k 0 with rfl | h0
  · simpa [show {ω | ex1PremSeq 0 ω = 0} = {ω | ex1ThetaSeq 0 ω = 0} by ext; simp] using hθ 0
  rcases eq_or_ne k 2 with rfl | h2
  · simpa [show {ω | ex1PremSeq 0 ω = 2} = {ω | ex1ThetaSeq 0 ω = 1} by ext; simp] using hθ 1
  rw [measureReal_congr (eventuallyEqSet_iff.2 ((ex1_model_laws.2.2.2.2.2.2.1 0).mono fun _ h ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, ex1PremSeq_apply,
      ex1ThetaSeq_apply] at h ⊢; omega) : {ω | ex1PremSeq 0 ω = k} =ᵐ[ex1Measure] (∅ : Set _)),
    measureReal_empty]; simp [h0, h2]

/-- Exact claim, premium, and strict net-profit expectations in Example 1. -/
theorem ex1_expectations :
    ∫ ω, (ex1ClaimSeq 0 ω : ℝ) ∂ex1Measure = 1 / 2 ∧
      ∫ ω, (ex1PremSeq 0 ω : ℝ) ∂ex1Measure = 1 ∧
      ∫ ω, ((ex1PremSeq 0 ω : ℝ) - (ex1ClaimSeq 0 ω : ℝ)) ∂ex1Measure = 1 / 2 := by
  have hcoord {f : (ℕ → ℕ) × (ℕ → ℕ) → ℕ → ℕ}
      (hf : MeasurePreserving f ex1Measure (Measure.infinitePi fun _ : ℕ ↦ ex1Pmf.toMeasure)) :
      ∫ ω, (f ω 0 : ℝ) ∂ex1Measure = 1 / 2 := by
    have hm0 : Measurable (fun x : ℕ → ℕ ↦ (x 0 : ℝ)) :=
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_pi_apply 0)
    have hmap := hf.map_eq ▸ integral_map (μ := ex1Measure) hf.measurable.aemeasurable
      hm0.aestronglyMeasurable
    rw [← hmap]; change ∫ x, (x 0 : ℝ) ∂(Measure.infinitePi fun _ : ℕ ↦
      (twoPointNatPmf 0 1 (by decide) (1 / 2) (1 / 2) ex1_half_add_half).toMeasure) = 1 / 2
    rw [(twoPointNatPmf_integral_cast (a := 0) (b := 1) (by decide) ex1_half_add_half).2]
    norm_num [ENNReal.toReal_div]
  have hX : ∫ ω, (ex1ClaimSeq 0 ω : ℝ) ∂ex1Measure = 1 / 2 :=
    hcoord (ex1Measure_def ▸ measurePreserving_fst)
  have hY : ∫ ω, (ex1PremSeq 0 ω : ℝ) ∂ex1Measure = 1 := by
    rw [show (fun ω ↦ (ex1PremSeq 0 ω : ℝ)) = fun ω : (ℕ → ℕ) × (ℕ → ℕ) ↦ 2 * (ω.2 0 : ℝ) from
      funext fun _ ↦ by simp, integral_const_mul,
      hcoord (ex1Measure_def ▸ measurePreserving_snd)]; norm_num
  have hdiff : ∫ ω, ((ex1PremSeq 0 ω : ℝ) - (ex1ClaimSeq 0 ω : ℝ)) ∂ex1Measure = 1 / 2 := by
    rw [integral_sub (integrable_natCast_le (ex1_model_laws.2.2.2.2.1 0).aemeasurable_fst
      ex1_model_laws.2.2.2.2.2.2.2.1) ex1_model_laws.2.2.2.2.2.2.2.2, hY, hX]
    norm_num
  exact ⟨hX, hY, hdiff⟩

/-- Exact step masses `f(-2)..f(1)` and step cdfs `F(-2), F(-1)` in Example 1. -/
theorem ex1_step_vals :
    stepPmf ex1Measure (ex1ClaimSeq 0) (ex1PremSeq 0) (-2) = 1 / 4 ∧
      stepPmf ex1Measure (ex1ClaimSeq 0) (ex1PremSeq 0) (-1) = 1 / 4 ∧
      stepPmf ex1Measure (ex1ClaimSeq 0) (ex1PremSeq 0) 0 = 1 / 4 ∧
      stepPmf ex1Measure (ex1ClaimSeq 0) (ex1PremSeq 0) 1 = 1 / 4 ∧
      stepCdf ex1Measure (ex1ClaimSeq 0) (ex1PremSeq 0) (-2) = 1 / 4 ∧
      stepCdf ex1Measure (ex1ClaimSeq 0) (ex1PremSeq 0) (-1) = 1 / 2 := by
  have hXY : IndepFun (ex1ClaimSeq 0) (ex1PremSeq 0) ex1Measure :=
    ex1_model_laws.2.2.1.comp (measurable_pi_apply 0) (measurable_pi_apply 0)
  have hp {j : ℤ} (hj : j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 1) :
      stepPmf ex1Measure (ex1ClaimSeq 0) (ex1PremSeq 0) j = 1 / 4 := by
    rw [stepPmf_eq_sum_range hXY (ex1_model_laws.2.2.2.1 0).aemeasurable_fst
      (ex1_model_laws.2.2.2.2.1 0).aemeasurable_fst ex1_model_laws.2.2.2.2.2.2.2.1 j]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ex1_pmf_real.1, ex1_pmf_real.2]
    rcases hj with rfl | rfl | rfl | rfl <;> norm_num
  have f2 := hp (.inl rfl); have f1 := hp (.inr (.inl rfl))
  have hcdf j := stepCdf_eq_sum_stepPmf (ex1_model_laws.2.2.2.1 0).aemeasurable_fst
    (ex1_model_laws.2.2.2.2.1 0).aemeasurable_fst ex1_model_laws.2.2.2.2.2.2.2.1 j
  refine ⟨f2, f1, hp (.inr (.inr (.inl rfl))), hp (.inr (.inr (.inr rfl))),
    by rw [hcdf (-2), show (-((2 : ℕ) : ℤ)) = -2 by norm_num]; simp [f2],
    by rw [hcdf (-1), show (-((2 : ℕ) : ℤ)) = -2 by norm_num,
      show Finset.Icc (-2 : ℤ) (-1) = {-2, -1} by decide]; simp [f2, f1]; norm_num⟩

/-- Unique interior step-equation root `α = 1 - √2` in Example 1. -/
@[nolint defsWithUnderscore]
def ex1Root : ℂ := ((1 - Real.sqrt 2 : ℝ) : ℂ)
/-- Definitional expansion of `ex1Root`. -/
theorem ex1Root_def : ex1Root = ((1 - Real.sqrt 2 : ℝ) : ℂ) := by rfl
private lemma ex1_sqrt_two_bounds : (1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 2 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-- Explicit polynomial factorization of `clearedStepGenFun ... 2 s - s ^ 2` in Example 1. -/
theorem ex1_clearedStepGenFun_eq (s : ℂ) :
    clearedStepGenFun ex1Measure (ex1ClaimSeq 0) (ex1PremSeq 0) 2 s - s ^ 2 =
      ((s - 1) * (s ^ 2 - 2 * s - 1)) / 4 := by
  rw [clearedStepGenFun_def, natPgf_eq_sum_of_ae_le ((ex1_model_laws.2.2.2.2.2.1 0).mono fun _ h ↦
    by rcases h with h | h <;> omega : ∀ᵐ ω ∂ex1Measure, ex1ClaimSeq 0 ω ≤ 1) s]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, ex1_pmf_real.1,
    ex1_pmf_real.2]; norm_num; ring

private lemma ex1_quad_fact (s : ℂ) :
    s ^ 2 - 2 * s - 1 = (s - ex1Root) * (s - ((1 + Real.sqrt 2 : ℝ) : ℂ)) := by
  rw [ex1Root_def]; push_cast; linear_combination
    (by exact_mod_cast Real.sq_sqrt (by norm_num) : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2)

/-- Disk localization, nonvanishing, step-equation satisfaction, and uniqueness of `ex1Root`
inside `{s : ℂ | ‖s‖ ≤ 1 ∧ s ≠ 0 ∧ s ≠ 1}`. -/
theorem ex1Root_spec :
    ‖ex1Root‖ < 1 ∧ ex1Root ≠ 0 ∧ ex1Root ≠ 1 ∧
      natPgf ex1Measure (ex1ClaimSeq 0) ex1Root * natPgf ex1Measure (ex1PremSeq 0) ex1Root⁻¹ = 1 ∧
      ∀ s : ℂ, ‖s‖ ≤ 1 → s ≠ 0 → s ≠ 1 →
        natPgf ex1Measure (ex1ClaimSeq 0) s * natPgf ex1Measure (ex1PremSeq 0) s⁻¹ = 1 →
        s = ex1Root := by
  obtain ⟨h1, h2⟩ := ex1_sqrt_two_bounds
  have hn : ‖ex1Root‖ < 1 := by
    rw [ex1Root_def, Complex.norm_real, Real.norm_of_nonpos (by linarith)]; linarith
  have hne0 : ex1Root ≠ 0 := by rw [ex1Root_def]; exact Complex.ofReal_ne_zero.2 (by linarith)
  have hne1 : ex1Root ≠ 1 := by
    rw [ex1Root_def, ← Complex.ofReal_one, ne_eq, Complex.ofReal_inj]; linarith
  refine ⟨hn, hne0, hne1, (mul_natPgf_inv_eq_one_iff ex1_model_laws.2.2.2.2.2.2.2.1 hne0).2
      (sub_eq_zero.1 (by rw [ex1_clearedStepGenFun_eq, ex1_quad_fact, sub_self]; ring)),
    fun s hs hs0 hs1 hroot ↦ ?_⟩
  have hcl :=
    sub_eq_zero.2 ((mul_natPgf_inv_eq_one_iff ex1_model_laws.2.2.2.2.2.2.2.1 hs0).1 hroot)
  rw [ex1_clearedStepGenFun_eq, div_eq_zero_iff] at hcl
  have hq := (mul_eq_zero.1 (hcl.resolve_right (by norm_num))).resolve_left (sub_ne_zero.2 hs1)
  rw [ex1_quad_fact, mul_eq_zero] at hq
  exact sub_eq_zero.1 (hq.resolve_right fun hother ↦
    by linarith [real_le_one_of_norm_le ((sub_eq_zero.1 hother) ▸ hs)])

private lemma ex1_phi_eq (u : ℕ) (hu : u ≤ 2) :
    (intSurvProb ex1Measure ex1ClaimSeq ex1PremSeq u : ℂ) = ((1 / 2 : ℝ) : ℂ) * exactPhiRec
      (fun k : ℤ ↦ (stepPmf ex1Measure (ex1ClaimSeq 0) (ex1PremSeq 0) k : ℂ))
      (fun k : ℤ ↦ (stepCdf ex1Measure (ex1ClaimSeq 0) (ex1PremSeq 0) k : ℂ)) ![ex1Root] u := by
  obtain ⟨hX, hY, hXY, hidX, hidY, _, _, hle, hint⟩ := ex1_model_laws
  obtain ⟨hn, hne0, hne1, hstep, _⟩ := ex1Root_spec
  simpa only [ex1_expectations.2.2] using thm_exact_intSurvProb (n := 1) hX hY hXY hidX hidY hle
    hint (by rw [ex1_expectations.2.2]; norm_num) (α := ![ex1Root])
    (fun i ↦ by fin_cases i; exact hn.le) (fun i ↦ by fin_cases i; exact hne0)
    (fun i ↦ by fin_cases i; exact hne1) (fun i ↦ by fin_cases i; exact hstep)
    (fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd rfl hij)
    (by rw [show (-((1 : ℕ) + 1 : ℤ)) = -2 by norm_num, ex1_step_vals.1]; norm_num) hu

/-- Exact survival probability `φ(0) = √2 / 4` in Example 1. -/
theorem ex1_survProb_zero :
    intSurvProb ex1Measure ex1ClaimSeq ex1PremSeq 0 = Real.sqrt 2 / 4 := by
  have hC := ex1_phi_eq 0 (by decide)
  rw [exactPhiRec_zero, Fin.prod_univ_one, Matrix.cons_val_zero, ex1Root_def] at hC
  exact Complex.ofReal_inj.1 (hC.trans (by exact_mod_cast (by
    field_simp [Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] :
    (1 / 2 : ℝ) * ((-1 : ℝ) ^ 1 / ((1 - Real.sqrt 2) - 1)) = Real.sqrt 2 / 4)))

/-- Discrete-skeleton equivalence `ultSurvProb ... 2 0 = √2 / 4` in Example 1. -/
theorem ex1_ultSurvProb_zero : ultSurvProb ex1Measure (fun n ω ↦ (ex1ClaimSeq n ω : ℝ))
    (fun n ω ↦ (ex1ThetaSeq n ω : ℝ)) 2 0 = Real.sqrt 2 / 4 := by
  simpa only [Nat.cast_zero, ex1_survProb_zero] using (intSurvProb_eq_ultSurvProb_of_ae_eq
    ex1Measure (X := ex1ClaimSeq) (Y := ex1PremSeq) (θ := fun n ω ↦ (ex1ThetaSeq n ω : ℝ))
    (c := 2) (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp) 0).symm

/-- Exact survival probability `φ(1) = 2 - √2` in Example 1. -/
theorem ex1_survProb_one : intSurvProb ex1Measure ex1ClaimSeq ex1PremSeq 1 = 2 - Real.sqrt 2 := by
  have hC := ex1_phi_eq 1 (by decide)
  rw [exactPhiRec_one, show (-((1 : ℕ) + 1 : ℤ)) = -2 by norm_num, ex1_step_vals.1,
    Fin.prod_univ_one, Matrix.cons_val_zero, ex1Root_def] at hC
  exact Complex.ofReal_inj.1 (hC.trans (by exact_mod_cast (by
    field_simp [Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] :
    (1 / 2 : ℝ) * ((1 / (1 / 4 : ℝ)) * ((1 - Real.sqrt 2) / ((1 - Real.sqrt 2) - 1))) =
      2 - Real.sqrt 2)))

/-- Exact survival probability `φ(2) = 2 (√2 - 1)` in Example 1. -/
theorem ex1_survProb_two :
    intSurvProb ex1Measure ex1ClaimSeq ex1PremSeq 2 = 2 * (Real.sqrt 2 - 1) := by
  have hC := ex1_phi_eq 2 (by decide)
  have h1 := (ex1_phi_eq 1 (by decide)).symm.trans (by rw [ex1_survProb_one])
  rw [exactPhiRec_two le_rfl, show (-((1 : ℕ) + 1 : ℤ)) = -2 by norm_num, show (-2 + 1 : ℤ) = -1
    by norm_num, ex1_step_vals.1, ex1_step_vals.2.2.2.2.2, Nat.sub_self, Multiset.esymm_zero]
    at hC
  simp_rw [Fin.prod_univ_one, Matrix.cons_val_zero] at hC
  refine Complex.ofReal_inj.1 (hC.trans ?_)
  rw [mul_add, ← mul_assoc, mul_comm ((1 / 2 : ℝ) : ℂ) (-(((1 / 2 : ℝ) : ℂ) / ((1 / 4 : ℝ) : ℂ))),
    mul_assoc, h1]; push_cast; field_simp [sub_ne_zero.2 ex1Root_spec.2.2.1]; ring

/-- Forward survival recurrence for `u ≥ 2` in Example 1. -/
theorem ex1_survProb_rec {u : ℕ} (hu : 2 ≤ u) :
    intSurvProb ex1Measure ex1ClaimSeq ex1PremSeq u = 4 *
      (intSurvProb ex1Measure ex1ClaimSeq ex1PremSeq (u - 2) -
        ∑ i ∈ Finset.Icc 1 (u - 1), intSurvProb ex1Measure ex1ClaimSeq ex1PremSeq i *
          stepPmf ex1Measure (ex1ClaimSeq 0) (ex1PremSeq 0) ((u : ℤ) - 2 - (i : ℤ))) := by
  obtain ⟨hX, hY, hXY, hidX, hidY, _, _, hle, _⟩ := ex1_model_laws
  simpa only [show (1 : ℕ) + 1 = 2 by rfl, show (-((1 : ℕ) + 1 : ℤ)) = -2 by norm_num,
    show ((1 : ℕ) + 1 : ℤ) = 2 by norm_num, ex1_step_vals.1, one_div, inv_inv] using
    thm_exact_intSurvProb_recurrence (n := 1) hX hY hXY hidX hidY hle
      (by rw [show (-((1 : ℕ) + 1 : ℤ)) = -2 by norm_num, ex1_step_vals.1]; norm_num) hu

/-- Exact survival probability `φ(3) = 8 - 5 √2` in Example 1 via the forward recurrence. -/
theorem ex1_survProb_three :
    intSurvProb ex1Measure ex1ClaimSeq ex1PremSeq 3 = 8 - 5 * Real.sqrt 2 := by
  rw [ex1_survProb_rec (by decide), show Finset.Icc 1 (3 - 1) = {1, 2} by decide,
    Finset.sum_pair (by decide)]
  norm_num [ex1_survProb_one, ex1_survProb_two, ex1_step_vals.2.2.1, ex1_step_vals.2.1]; ring

/-- Cleared-denominator rational generating-function identity on `‖s‖ < 1` in Example 1. -/
theorem ex1_survGenFun_mul_eq {s : ℂ} (hs : ‖s‖ < 1) :
    survGenFun ex1Measure ex1ClaimSeq ex1PremSeq s * (1 + s - 3 * s ^ 2 + s ^ 3) =
      2 - Real.sqrt 2 + Real.sqrt 2 * s := by
  obtain ⟨hX, hY, hXY, hidX, hidY, _, _, hle, hint⟩ := ex1_model_laws
  have hcan := survGenFun_mul_cleared_eq hX hY hXY hidX hidY hle hint
    (by rw [ex1_expectations.2.2]; norm_num) hs
  have hpi0 : walkMaxPmf ex1Measure ex1ClaimSeq ex1PremSeq 0 = 2 - Real.sqrt 2 :=
    (walkMaxPmf_zero_eq ex1Measure ex1ClaimSeq ex1PremSeq).trans ex1_survProb_one
  have hpi1 : walkMaxPmf ex1Measure ex1ClaimSeq ex1PremSeq 1 = 3 * Real.sqrt 2 - 4 := by
    rw [walkMaxPmf_succ_eq_sub ex1Measure (fun k ↦ (hidX k).aemeasurable_fst)
      (fun k ↦ (hidY k).aemeasurable_fst) 0, ex1_survProb_two, ex1_survProb_one]; ring
  rw [ex1_clearedStepGenFun_eq, Finset.sum_range_succ, Finset.sum_range_one] at hcan
  simp only [Nat.sub_zero, show (2 : ℕ) - 1 = 1 by rfl, Finset.sum_range_succ, pow_zero, one_mul,
    zero_add, Nat.cast_ofNat, Nat.cast_zero, add_zero, show (-2 + (1 : ℕ) : ℤ) = -1 by norm_num,
    ex1_step_vals.2.2.2.2.1, ex1_step_vals.2.2.2.2.2, hpi0, hpi1] at hcan
  push_cast at hcan; linear_combination 4 * hcan

/-- Rational survival probability generating function `Ξ(s)` on `‖s‖ < 1` away from `ex1Root`. -/
theorem ex1_survGenFun_eq {s : ℂ} (hs : ‖s‖ < 1) (hne : s ≠ ex1Root) :
    survGenFun ex1Measure ex1ClaimSeq ex1PremSeq s =
      (2 - Real.sqrt 2 + Real.sqrt 2 * s) / (1 + s - 3 * s ^ 2 + s ^ 3) := by
  refine (eq_div_iff ?_).2 (ex1_survGenFun_mul_eq hs)
  rw [show 1 + s - 3 * s ^ 2 + s ^ 3 = (s - 1) * (s ^ 2 - 2 * s - 1) by ring, ex1_quad_fact]
  exact mul_ne_zero (sub_ne_zero.2 fun h ↦ hs.ne (by rw [h, norm_one]))
    (mul_ne_zero (sub_ne_zero.2 hne) (sub_ne_zero.2 fun hother ↦
      by linarith [real_lt_one_of_norm_lt (hother ▸ hs), ex1_sqrt_two_bounds.1]))

/-- Taylor coefficient recovery `φ(u + 1) = (u!)⁻¹ d^u/ds^u Ξ(0)` in Example 1. -/
theorem ex1_iteratedDeriv_survGenFun_zero (u : ℕ) :
    ((u.factorial : ℂ))⁻¹ * iteratedDeriv u (survGenFun ex1Measure ex1ClaimSeq ex1PremSeq) 0 =
      (intSurvProb ex1Measure ex1ClaimSeq ex1PremSeq (u + 1) : ℂ) := by
  rw [iteratedDeriv_survGenFun_zero,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 u.factorial_ne_zero)]
end Example1

/-! ### 2. Example 2: Geometric Claims and Binomial Premiums (`p = 1/2, m = 4`) -/
section Example2
/-- Parameter `p = 1 / 2` in `unitInterval` for Example 2. -/
@[nolint defsWithUnderscore]
def ex2Half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
/-- Definitional expansion of `ex2Half`. -/
theorem ex2Half_def : ex2Half = ⟨1 / 2, by norm_num, by norm_num⟩ := by rfl
/-- Real coercion of `ex2Half`. -/
@[simp] theorem ex2Half_coe : (ex2Half : ℝ) = 1 / 2 := by rfl
private lemma ex2Half_ne_zero : ex2Half ≠ 0 := fun h ↦ by
  have h0 := congrArg Subtype.val h; rw [ex2Half_coe] at h0; norm_num at h0
/-- Canonical product probability measure for Ex. 2 (`Geometric(1/2)` and `Binomial(4,1/2)`). -/
@[nolint defsWithUnderscore]
def ex2Measure : Measure ((ℕ → ℕ) × (ℕ → ℕ)) :=
  (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure ex2Half).prod
    (Measure.infinitePi fun _ : ℕ ↦ binomial 4 ex2Half)
/-- Definitional expansion of `ex2Measure`. -/
theorem ex2Measure_def : ex2Measure =
    (Measure.infinitePi fun _ : ℕ ↦ geometricMeasure ex2Half).prod
      (Measure.infinitePi fun _ : ℕ ↦ binomial 4 ex2Half) := by rfl
/-- `ex2Measure` is a probability measure. -/
instance instIsProbabilityMeasureEx2Measure : IsProbabilityMeasure ex2Measure := by
  rw [ex2Measure_def]; infer_instance
/-- Claim sequence `X_n` in Example 2. -/
@[nolint defsWithUnderscore]
def ex2ClaimSeq (n : ℕ) (ω : (ℕ → ℕ) × (ℕ → ℕ)) : ℕ := ω.1 n
/-- Definitional expansion of `ex2ClaimSeq`. -/
theorem ex2ClaimSeq_def : ex2ClaimSeq = fun n ω ↦ ω.1 n := by rfl
/-- Evaluation formula for `ex2ClaimSeq`. -/
@[simp] theorem ex2ClaimSeq_apply (n : ℕ) (ω : (ℕ → ℕ) × (ℕ → ℕ)) :
    ex2ClaimSeq n ω = ω.1 n := by rfl
/-- Premium sequence `Y_n ~ Binomial(4, 1 / 2)` in Example 2. -/
@[nolint defsWithUnderscore]
def ex2PremSeq (n : ℕ) (ω : (ℕ → ℕ) × (ℕ → ℕ)) : ℕ := ω.2 n
/-- Definitional expansion of `ex2PremSeq`. -/
theorem ex2PremSeq_def : ex2PremSeq = fun n ω ↦ ω.2 n := by rfl
/-- Evaluation formula for `ex2PremSeq`. -/
@[simp] theorem ex2PremSeq_apply (n : ℕ) (ω : (ℕ → ℕ) × (ℕ → ℕ)) :
    ex2PremSeq n ω = ω.2 n := by rfl

/-- Laws, independence, identical distribution, support bound, and integrability in Ex. 2. -/
theorem ex2_model_laws :
    (∀ n, HasLaw (ex2ClaimSeq n) (geometricMeasure ex2Half) ex2Measure) ∧
      (∀ n, HasLaw (ex2PremSeq n) (binomial 4 ex2Half) ex2Measure) ∧
      iIndepFun ex2ClaimSeq ex2Measure ∧ iIndepFun ex2PremSeq ex2Measure ∧
      IndepFun (fun ω k ↦ ex2ClaimSeq k ω) (fun ω k ↦ ex2PremSeq k ω) ex2Measure ∧
      (∀ k, IdentDistrib (ex2ClaimSeq k) (ex2ClaimSeq 0) ex2Measure ex2Measure) ∧
      (∀ k, IdentDistrib (ex2PremSeq k) (ex2PremSeq 0) ex2Measure ex2Measure) ∧
      (∀ᵐ ω ∂ex2Measure, ex2PremSeq 0 ω ≤ 4) ∧
      Integrable (fun ω ↦ (ex2ClaimSeq 0 ω : ℝ)) ex2Measure := by
  obtain ⟨hlX, hlY, hiX, hiY, hXY, hidX, hidY⟩ :=
    prod_infinitePi_laws (μ₁ := geometricMeasure ex2Half) (μ₂ := binomial 4 ex2Half)
  exact ⟨ex2Measure_def ▸ hlX, ex2Measure_def ▸ hlY, ex2Measure_def ▸ hiX, ex2Measure_def ▸ hiY,
    ex2Measure_def ▸ hXY, ex2Measure_def ▸ hidX, ex2Measure_def ▸ hidY,
    ae_le_of_hasLaw_binomial (ex2Measure_def ▸ hlY 0),
    (ex2Measure_def ▸ hlX 0).integrable_fun_comp
      TauCeti.Probability.integrable_cast_geometricMeasure⟩

/-- Exact claim, premium, and strict net-profit expectations in Example 2. -/
theorem ex2_expectations :
    ∫ ω, (ex2ClaimSeq 0 ω : ℝ) ∂ex2Measure = 1 ∧
      ∫ ω, (ex2PremSeq 0 ω : ℝ) ∂ex2Measure = 2 ∧
      ∫ ω, ((ex2PremSeq 0 ω : ℝ) - (ex2ClaimSeq 0 ω : ℝ)) ∂ex2Measure = 1 := by
  have hm : Measurable (Nat.cast : ℕ → ℝ) := measurable_of_countable _
  have hX : ∫ ω, (ex2ClaimSeq 0 ω : ℝ) ∂ex2Measure = 1 := by
    rw [TauCeti.Probability.integral_of_hasLaw_map_cast_geometricMeasure
      ((hasLaw_map hm.aemeasurable).fun_comp (ex2_model_laws.1 0)), ex2Half_coe]; norm_num
  have hY : ∫ ω, (ex2PremSeq 0 ω : ℝ) ∂ex2Measure = 2 := by
    rw [ProbabilityTheory.integral_of_hasLaw_binomial
      ((hasLaw_map hm.aemeasurable).fun_comp (ex2_model_laws.2.1 0)), ex2Half_coe]; norm_num
  exact ⟨hX, hY, by rw [integral_sub ((ex2_model_laws.2.1 0).integrable_fun_comp
    (integrable_binomial _)) ex2_model_laws.2.2.2.2.2.2.2.2, hY, hX]; norm_num⟩

/-- Marginal claim probabilities `P(X_0 = k) = (1 / 2)^(k + 1)` in Example 2. -/
theorem ex2_claim_real (k : ℕ) :
    ex2Measure.real {ω | ex2ClaimSeq 0 ω = k} = (1 / 2 : ℝ) ^ (k + 1) := by
  rw [(ex2_model_laws.1 0).measureReal_eq (measurableSet_singleton k),
    show {x : ℕ | x = k} = {k} from rfl, geometricMeasure_real_singleton ex2Half_ne_zero k,
    ex2Half_coe]; ring

/-- Marginal premium probabilities `P(Y_0 = k) = (4.choose k) / 16` in Example 2. -/
theorem ex2_prem_real (k : ℕ) :
    ex2Measure.real {ω | ex2PremSeq 0 ω = k} = (Nat.choose 4 k : ℝ) / 16 := by
  rw [(ex2_model_laws.2.1 0).measureReal_eq (measurableSet_singleton k),
    show {x : ℕ | x = k} = {k} from rfl, binomial_real_singleton 4 k ex2Half, ex2Half_coe]
  by_cases hk : k ≤ 4
  · rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, mul_assoc, ← pow_add,
      Nat.add_sub_of_le hk]; norm_num; ring
  · rw [Nat.choose_eq_zero_of_lt (not_le.1 hk)]; simp

/-- Exact step masses `f(-4)..f(-1)` and step cdfs `F(-4)..F(-1)` in Example 2. -/
theorem ex2_step_vals :
    stepPmf ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) (-4) = 1 / 32 ∧
      stepPmf ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) (-3) = 9 / 64 ∧
      stepPmf ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) (-2) = 33 / 128 ∧
      stepPmf ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) (-1) = 65 / 256 ∧
      stepCdf ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) (-4) = 1 / 32 ∧
      stepCdf ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) (-3) = 11 / 64 ∧
      stepCdf ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) (-2) = 55 / 128 ∧
      stepCdf ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) (-1) = 175 / 256 := by
  have hXY : IndepFun (ex2ClaimSeq 0) (ex2PremSeq 0) ex2Measure :=
    ex2_model_laws.2.2.2.2.1.comp (measurable_pi_apply 0) (measurable_pi_apply 0)
  have hmX := (ex2_model_laws.1 0).aemeasurable; have hmY := (ex2_model_laws.2.1 0).aemeasurable
  have hle := ex2_model_laws.2.2.2.2.2.2.2.1
  have hp j v (hv : (∑ k ∈ Finset.range 5, if 0 ≤ j + (k : ℤ) then (1 / 2 : ℝ) ^
      ((j + (k : ℤ)).toNat + 1) * ((Nat.choose 4 k : ℝ) / 16) else 0) = v) :
      stepPmf ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) j = v := by
    rw [stepPmf_eq_sum_range hXY hmX hmY hle j]; simpa only [ex2_claim_real, ex2_prem_real]
  have h4 := hp (-4) (1 / 32) (by norm_num [Finset.sum_range_succ, Nat.choose])
  have h3 := hp (-3) (9 / 64) (by norm_num [Finset.sum_range_succ, Nat.choose])
  have h2 := hp (-2) (33 / 128) (by norm_num [Finset.sum_range_succ, Nat.choose])
  have h1 := hp (-1) (65 / 256) (by norm_num [Finset.sum_range_succ, Nat.choose])
  have hF j s (hs : Finset.Icc (-4 : ℤ) j = s) v
      (hv : (∑ k ∈ s, stepPmf ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) k) = v) :
      stepCdf ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) j = v := by
    rw [stepCdf_eq_sum_stepPmf hmX hmY hle j, show (-((4 : ℕ) : ℤ)) = -4 by norm_num, hs]; exact hv
  exact ⟨h4, h3, h2, h1, hF (-4) {-4} (by decide) (1 / 32) (by simpa using h4),
    hF (-3) {-4, -3} (by decide) (11 / 64) (by simp [h4, h3]; norm_num),
    hF (-2) {-4, -3, -2} (by decide) (55 / 128) (by simp [h4, h3, h2]; norm_num),
    hF (-1) {-4, -3, -2, -1} (by decide) (175 / 256) (by simp [h4, h3, h2, h1]; norm_num)⟩

/-- Complex PGF of geometric claims `G_X(s) = 1 / (2 - s)` on `‖s‖ < 2` in Example 2. -/
theorem ex2_natPgf_claim {s : ℂ} (hs : ‖s‖ < 2) :
    natPgf ex2Measure (ex2ClaimSeq 0) s = 1 / (2 - s) := by
  have hnorm : ‖s / 2‖ < 1 := by rw [norm_div, Complex.norm_ofNat]; linarith
  have h2s : 2 - s ≠ 0 := sub_ne_zero.2 fun h ↦ hs.ne (by rw [← h, Complex.norm_ofNat])
  rw [natPgf_def, show (fun k : ℕ ↦ (ex2Measure.real {ω | ex2ClaimSeq 0 ω = k} : ℂ) * s ^ k) =
      fun k : ℕ ↦ (1 / 2 : ℂ) * (s / 2) ^ k from funext fun k ↦ by
    rw [ex2_claim_real]; push_cast; simp [pow_succ, div_pow]; ring,
    tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm]; field_simp [h2s]

/-- Complex PGF of binomial premiums `G_Y(s⁻¹) = (1 / 2 + 1 / (2 s)) ^ 4` for `s ≠ 0` in Ex. 2. -/
theorem ex2_natPgf_prem_inv {s : ℂ} (hs : s ≠ 0) :
    natPgf ex2Measure (ex2PremSeq 0) s⁻¹ = (1 / 2 + 1 / (2 * s)) ^ 4 := by
  rw [natPgf_eq_sum_of_ae_le ex2_model_laws.2.2.2.2.2.2.2.1 s⁻¹]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, ex2_prem_real]
  norm_num [Nat.choose]; field_simp [hs]; ring

/-- Cleared-denominator step equation on `‖s‖ < 2` in Example 2. -/
theorem ex2_clearedStepGenFun_eq {s : ℂ} (hs : ‖s‖ < 2) :
    clearedStepGenFun ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) 4 s - s ^ 4 =
      ((s - 1) * (16 * s ^ 4 - 15 * s ^ 3 - 11 * s ^ 2 - 5 * s - 1)) / (16 * (2 - s)) := by
  have h2s : 2 - s ≠ 0 := sub_ne_zero.2 fun h ↦ hs.ne (by rw [← h, Complex.norm_ofNat])
  rw [clearedStepGenFun_def, ex2_natPgf_claim hs]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, ex2_prem_real]
  norm_num [Nat.choose]; field_simp [h2s]; ring

/-- Exact root count in Example 2: `stepPeriod = 1`, total root multiplicity `3` inside
`Metric.ball 0 1`, and zero roots on `Metric.sphere 0 1 \ {1}`. -/
theorem ex2_roots_count :
    stepPeriod ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) 4 = 1 ∧
      (∑ᶠ s ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt
        (fun z ↦ clearedStepGenFun ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) 4 z - z ^ 4) s) = 3 ∧
      (∀ s ∈ Metric.sphere (0 : ℂ) 1, s ≠ 1 →
        clearedStepGenFun ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) 4 s ≠ s ^ 4) := by
  have hXY : IndepFun (ex2ClaimSeq 0) (ex2PremSeq 0) ex2Measure :=
    ex2_model_laws.2.2.2.2.1.comp (measurable_pi_apply 0) (measurable_pi_apply 0)
  have h1_pos : 0 < ex2Measure.real {ω | ex2ClaimSeq 0 ω + (4 - ex2PremSeq 0 ω) = 1} := by
    rw [measureReal_congr (eventuallyEqSet_iff.2 (ex2_model_laws.2.2.2.2.2.2.2.1.mono fun ω h ↦
      by simp only [Set.mem_ofPred_eq]; omega) : {ω | ex2ClaimSeq 0 ω + (4 - ex2PremSeq 0 ω) = 1}
        =ᵐ[ex2Measure] {ω | (ex2ClaimSeq 0 ω : ℤ) - (ex2PremSeq 0 ω : ℤ) = -3}), ← stepPmf_def,
      ex2_step_vals.2.1]; norm_num
  simpa only [show (4 : ℕ) - 1 = 3 by rfl] using
    lem_roots_number_ball_of_prob_one_pos hXY (ex2_model_laws.1 0).aemeasurable
      (ex2_model_laws.2.1 0).aemeasurable (by decide) ex2_model_laws.2.2.2.2.2.2.2.1
      (by rw [ex2_claim_real]; norm_num) (by rw [ex2_prem_real]; norm_num)
      ex2_model_laws.2.2.2.2.2.2.2.2 (by rw [ex2_expectations.2.2]; norm_num) h1_pos

/-- The quartic polynomial `16 X^4 - 15 X^3 - 11 X^2 - 5 X - 1` in Example 2. -/
@[nolint defsWithUnderscore]
def ex2Quartic : Polynomial ℝ :=
  16 * Polynomial.X ^ 4 - 15 * Polynomial.X ^ 3 - 11 * Polynomial.X ^ 2 - 5 * Polynomial.X - 1
/-- Definitional expansion of `ex2Quartic`. -/
theorem ex2Quartic_def : ex2Quartic = 16 * Polynomial.X ^ 4 - 15 * Polynomial.X ^ 3 -
    11 * Polynomial.X ^ 2 - 5 * Polynomial.X - 1 := by rfl
/-- Evaluation formula for `ex2Quartic`. -/
@[simp] theorem ex2Quartic_eval (x : ℝ) :
    ex2Quartic.eval x = 16 * x ^ 4 - 15 * x ^ 3 - 11 * x ^ 2 - 5 * x - 1 := by
  rw [ex2Quartic_def]; simp

/-- Existence, unit-disk localization, step-equation satisfaction, simple multiplicity, and
numerical bounds for the 3 interior roots `α : Fin 3 → ℂ` and unique exterior real root `α₄ > 1`
of `ex2Quartic` in Example 2. -/
theorem ex2_quartic_roots :
    ∃ (α : Fin 3 → ℂ) (α₄ : ℝ),
      α 1 = starRingEnd ℂ (α 0) ∧ 0 < (α 0).im ∧ (α 2).im = 0 ∧
      (α 2).re ∈ Set.Ioo (-290 / 1000 : ℝ) (-288 / 1000) ∧
      α₄ ∈ Set.Ioo (1535193 / 1000000 : ℝ) (1535195 / 1000000) ∧
      α₄ ∈ Set.Ioo (1535193943 / 10 ^ 9 : ℝ) (1535193944 / 10 ^ 9) ∧
      (∀ z : ℂ, 16 * z ^ 4 - 15 * z ^ 3 - 11 * z ^ 2 - 5 * z - 1 =
        16 * (z - α 0) * (z - α 1) * (z - α 2) * (z - (α₄ : ℂ))) ∧
      (∀ i : Fin 3, ‖α i‖ < 1 ∧ α i ≠ 0 ∧ α i ≠ 1) ∧ (Pairwise fun i j ↦ α i ≠ α j) ∧
      (∀ i : Fin 3, natPgf ex2Measure (ex2ClaimSeq 0) (α i) *
        natPgf ex2Measure (ex2PremSeq 0) (α i)⁻¹ = 1) ∧
      (∀ i : Fin 3, analyticOrderNatAt (fun z ↦ clearedStepGenFun ex2Measure (ex2ClaimSeq 0)
        (ex2PremSeq 0) 4 z - z ^ 4) (α i) = 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        clearedStepGenFun ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) 4 z = z ^ 4 →
        ∃ i : Fin 3, z = α i) ∧
      |(α 2).re - (-0.289014 : ℝ)| < (10 : ℝ) ^ (-5 : ℤ) ∧
      ‖α 0 - (-0.15434 + 0.342115 * Complex.I)‖ < (10 : ℝ) ^ (-4 : ℤ) := by
  obtain ⟨α₃, hα₃m, hα₃_e⟩ := intermediate_value_Icc' (a := -289014029 / 10 ^ 9)
    (b := -289014028 / 10 ^ 9) (by norm_num) ex2Quartic.continuous.continuousOn
    (show (0 : ℝ) ∈ _ by simp only [Set.mem_Icc, ex2Quartic_eval]; norm_num)
  obtain ⟨α₄, hα₄m, hα₄_e⟩ := intermediate_value_Icc (a := 1535193943 / 10 ^ 9)
    (b := 1535193944 / 10 ^ 9) (by norm_num) ex2Quartic.continuous.continuousOn
    (show (0 : ℝ) ∈ _ by simp only [Set.mem_Icc, ex2Quartic_eval]; norm_num)
  dsimp only at hα₃_e hα₄_e; rw [ex2Quartic_eval] at hα₃_e hα₄_e
  have hα₃_lt : -289014029 / 10 ^ 9 < α₃ ∧ α₃ < -289014028 / 10 ^ 9 :=
    ⟨lt_of_le_of_ne hα₃m.1 (by rintro rfl; norm_num at hα₃_e),
     lt_of_le_of_ne hα₃m.2 (by rintro rfl; norm_num at hα₃_e)⟩
  have hα₄_lt : 1535193943 / 10 ^ 9 < α₄ ∧ α₄ < 1535193944 / 10 ^ 9 :=
    ⟨lt_of_le_of_ne hα₄m.1 (by rintro rfl; norm_num at hα₄_e),
     lt_of_le_of_ne hα₄m.2 (by rintro rfl; norm_num at hα₄_e)⟩
  let b := 16 * (α₃ + α₄) - 15; let c := 16 * (α₃ + α₄) ^ 2 - 15 * (α₃ + α₄) - 16 * (α₃ * α₄) - 11
  let A := c * (α₃ + α₄) - b * (α₃ * α₄) - 5; let B := -1 - c * (α₃ * α₄)
  have hremR x : 16 * x ^ 4 - 15 * x ^ 3 - 11 * x ^ 2 - 5 * x - 1 -
      (16 * x ^ 2 + b * x + c) * (x - α₃) * (x - α₄) = A * x + B := by dsimp [b, c, A, B]; ring
  have hA0 : A = 0 := mul_right_cancel₀ (by linarith [hα₃_lt.2, hα₄_lt.1]) (by
    have h1 := hremR α₃; have h2 := hremR α₄; rw [hα₃_e, zero_sub] at h1
    rw [hα₄_e, zero_sub] at h2; linear_combination -h1 + h2 : A * (α₃ - α₄) = 0 * (α₃ - α₄))
  have hB0 : B = 0 := by
    have h1 := hremR α₃; rw [hα₃_e, zero_sub] at h1; linear_combination -h1 - α₃ * hA0
  have hb : (4938878 / 10 ^ 6 : ℝ) < b ∧ b < 4938879 / 10 ^ 6 :=
    ⟨by dsimp [b]; linarith [hα₃_lt.1, hα₄_lt.1], by dsimp [b]; linarith [hα₃_lt.2, hα₄_lt.2]⟩
  have hprod : (44369258 / 10 ^ 8 : ℝ) < -(α₃ * α₄) ∧ -(α₃ * α₄) < 44369259 / 10 ^ 8 :=
    ⟨by nlinarith [hα₃_lt.1, hα₃_lt.2, hα₄_lt.1, hα₄_lt.2],
     by nlinarith [hα₃_lt.1, hα₃_lt.2, hα₄_lt.1, hα₄_lt.2]⟩
  have hc1 : c * -(α₃ * α₄) = 1 := by linear_combination hB0
  have hc : (2253812 / 10 ^ 6 : ℝ) < c ∧ c < 2253813 / 10 ^ 6 :=
    ⟨lt_of_mul_lt_mul_right (by linarith [hc1, hprod.2] : (2253812 / 10 ^ 6) * -(α₃ * α₄) <
      c * -(α₃ * α₄)) (by linarith [hprod.1]), lt_of_mul_lt_mul_right
      (by linarith [hc1, hprod.1] : c * -(α₃ * α₄) < (2253813 / 10 ^ 6) * -(α₃ * α₄))
      (by linarith [hprod.1])⟩
  let Δ := 64 * c - b ^ 2
  have hΔ : (11985 / 100 : ℝ) < Δ ∧ Δ < 11986 / 100 :=
    ⟨by dsimp [Δ]; nlinarith [hb.1, hb.2, hc.1, hc.2],
     by dsimp [Δ]; nlinarith [hb.1, hb.2, hc.1, hc.2]⟩
  have hΔ_pos : 0 < Δ := by linarith [hΔ.1]
  let α₁ : ℂ := (-(b : ℂ) + Complex.I * ((Real.sqrt Δ : ℝ) : ℂ)) / 32
  let α₂ : ℂ := starRingEnd ℂ α₁; let α : Fin 3 → ℂ := ![α₁, α₂, (α₃ : ℂ)]
  have hfact z : 16 * z ^ 4 - 15 * z ^ 3 - 11 * z ^ 2 - 5 * z - 1 =
      16 * (z - α 0) * (z - α 1) * (z - α 2) * (z - (α₄ : ℂ)) := by
    have hI2 : (Complex.I * ((Real.sqrt Δ : ℝ) : ℂ)) ^ 2 = -(64 * (c : ℂ) - (b : ℂ) ^ 2) := by
      rw [mul_pow, Complex.I_sq, (by exact_mod_cast Real.sq_sqrt hΔ_pos.le :
        ((Real.sqrt Δ : ℝ) : ℂ) ^ 2 = (Δ : ℂ))]; dsimp [Δ]; push_cast; ring
    have hqC : 16 * (z - α₁) * (z - α₂) - (16 * z ^ 2 + (b : ℂ) * z + (c : ℂ)) = 0 := by
      rw [(by dsimp [α₂, α₁]; simp [map_div₀, map_ofNat, Complex.conj_ofReal]; ring :
        α₂ = (-(b : ℂ) - Complex.I * ((Real.sqrt Δ : ℝ) : ℂ)) / 32)]
      dsimp only [α₁]; linear_combination -hI2 / 64
    have hAC : (A : ℂ) = 0 := by exact_mod_cast hA0
    have hBC : (B : ℂ) = 0 := by exact_mod_cast hB0
    dsimp [α]; linear_combination (by dsimp [b, c, A, B]; push_cast; ring :
      16 * z ^ 4 - 15 * z ^ 3 - 11 * z ^ 2 - 5 * z - 1 - (16 * z ^ 2 + (b : ℂ) * z + (c : ℂ)) *
        (z - (α₃ : ℂ)) * (z - (α₄ : ℂ)) = (A : ℂ) * z + (B : ℂ)) +
      hAC * z + hBC - (z - (α₃ : ℂ)) * (z - (α₄ : ℂ)) * hqC
  have hα₁_im : α₁.im = Real.sqrt Δ / 32 := by dsimp [α₁]; simp [Complex.add_im, Complex.mul_im]
  have hα₁_re : α₁.re = -b / 32 := by dsimp [α₁]; simp [Complex.add_re, Complex.mul_re]
  have hnorm₁ : ‖α₁‖ < 1 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hα₁_re, hα₁_im, ← pow_two, ← pow_two,
      div_pow, div_pow, Real.sq_sqrt hΔ_pos.le]; dsimp [Δ]; linarith [hc.2])
  have hdist₁ : ‖α₁ - (-0.15434 + 0.342115 * Complex.I)‖ < (10 : ℝ) ^ (-4 : ℤ) := by
    have h1 := Real.lt_sqrt_of_sq_lt (by linarith [hΔ.1] : (32 * 0.342105 : ℝ) ^ 2 < Δ)
    have h2 := (Real.sqrt_lt' (by norm_num)).2 (by linarith [hΔ.2] : Δ < (32 * 0.342125 : ℝ) ^ 2)
    have hle := Complex.norm_le_abs_re_add_abs_im (α₁ - (-0.15434 + 0.342115 * Complex.I))
    rw [Complex.sub_re, Complex.sub_im, hα₁_re, hα₁_im, show (-0.15434 + 0.342115 * Complex.I :
      ℂ).re = -0.15434 by norm_num, show (-0.15434 + 0.342115 * Complex.I : ℂ).im = 0.342115 by
      norm_num] at hle
    have := (abs_lt.2 ⟨by linarith [hb.2], by linarith [hb.1]⟩ :
      |-b / 32 - (-0.15434 : ℝ)| < 1 / 100000)
    have := (abs_lt.2 ⟨by linarith, by linarith⟩ : |Real.sqrt Δ / 32 - 0.342115| < 1 / 100000)
    rw [show (10 : ℝ) ^ (-4 : ℤ) = 1 / 10000 by norm_num]; linarith
  have hre (i : Fin 3) : (α i).re < 0 := by
    fin_cases i <;> simp [α, α₂, hα₁_re] <;> linarith [hb.1, hα₃_lt.2]
  have hprops (i : Fin 3) : ‖α i‖ < 1 ∧ α i ≠ 0 ∧ α i ≠ 1 := by
    refine ⟨?_, fun h ↦ by have := h ▸ hre i; simp at this,
      fun h ↦ by have := h ▸ hre i; simp at this; linarith⟩
    fin_cases i
    · exact hnorm₁
    · simpa [α, α₂] using hnorm₁
    · dsimp [α]
      rw [Complex.norm_real, Real.norm_of_nonpos (by linarith [hα₃_lt.2])]
      linarith [hα₃_lt.1]
  have hpair : Pairwise fun i j ↦ α i ≠ α j := fun i j hij ↦ by
    have him1 : 0 < α₁.im := by rw [hα₁_im]; positivity
    fin_cases i <;> fin_cases j <;> dsimp [α] <;> first | exact absurd rfl hij |
      exact fun h ↦ by have hi := congrArg Complex.im h; simp [α₂] at hi; linarith
  have h2ne {z : ℂ} (hz : ‖z‖ < 2) : 2 - z ≠ 0 := sub_ne_zero.2 fun h ↦ by
    have : ‖z‖ = 2 := by rw [← h, Complex.norm_ofNat]
    linarith
  have hball_eq {z : ℂ} (hz : ‖z‖ < 2) :
      clearedStepGenFun ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) 4 z - z ^ 4 =
        ((z - 1) * (z - α 0) * (z - α 1) * (z - α 2) * (z - (α₄ : ℂ))) / (2 - z) := by
    rw [ex2_clearedStepGenFun_eq hz, hfact z]; field_simp [h2ne hz]
  have hα2_re : (α 2).re = α₃ := by simp [α]
  have hroot_ex2 (i : Fin 3) : natPgf ex2Measure (ex2ClaimSeq 0) (α i) *
      natPgf ex2Measure (ex2PremSeq 0) (α i)⁻¹ = 1 := by
    refine (mul_natPgf_inv_eq_one_iff ex2_model_laws.2.2.2.2.2.2.2.1 (hprops i).2.1).2
      (sub_eq_zero.1 ?_)
    rw [ex2_clearedStepGenFun_eq ((hprops i).1.trans (by norm_num)), hfact (α i)]
    fin_cases i <;> simp
  refine ⟨α, α₄, rfl, by dsimp [α]; rw [hα₁_im]; positivity, by simp [α],
    ⟨by linarith [hα2_re, hα₃_lt.1], by linarith [hα2_re, hα₃_lt.2]⟩,
    ⟨by linarith [hα₄_lt.1], by linarith [hα₄_lt.2]⟩, hα₄_lt, hfact, hprops, hpair, hroot_ex2,
    fun i ↦ ?_, fun z hz hzeq ↦ ?_, by
      rw [hα2_re, abs_lt, show (10 : ℝ) ^ (-5 : ℤ) = 1 / 100000 by norm_num]
      constructor <;> linarith [hα₃_lt.1, hα₃_lt.2], hdist₁⟩
  · let g : ℂ → ℂ := fun z ↦
      ((z - 1) * (∏ j ∈ Finset.univ.erase i, (z - α j)) * (z - (α₄ : ℂ))) / (2 - z)
    have h2i := h2ne ((hprops i).1.trans (by norm_num))
    have hA : AnalyticAt ℂ (fun z ↦ clearedStepGenFun ex2Measure (ex2ClaimSeq 0)
        (ex2PremSeq 0) 4 z - z ^ 4) (α i) := (analyticOnNhd_clearedStepGenFun_ball ex2Measure
      (ex2ClaimSeq 0) (ex2PremSeq 0) 4 (α i) (mem_ball_zero_iff.2 (hprops i).1)).sub
      (analyticAt_id.pow 4)
    have hg_an : AnalyticAt ℂ g (α i) :=
      (((analyticAt_id.sub analyticAt_const).mul (Finset.analyticAt_fun_prod _ fun _ _ ↦
        analyticAt_id.sub analyticAt_const)).mul (analyticAt_id.sub analyticAt_const)).div
        (analyticAt_const.sub analyticAt_id) h2i
    have hne_a4 : α i - (α₄ : ℂ) ≠ 0 := sub_ne_zero.2 fun h ↦ by
      linarith [real_lt_one_of_norm_lt (h ▸ (hprops i).1), hα₄_lt.1]
    have hg_ne : g (α i) ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 (hprops i).2.2)
        (Finset.prod_ne_zero_iff.2 fun j hj ↦
          sub_ne_zero.2 (hpair (Finset.mem_erase.1 hj).1.symm))) hne_a4) h2i
    have hlt2 : ‖α i‖ < 2 := by linarith [(hprops i).1]
    have hg_eq : ∀ᶠ z in 𝓝 (α i),
        clearedStepGenFun ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) 4 z - z ^ 4 =
          (z - α i) ^ 1 • g z := by
      refine Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt2))
        fun z hz ↦ ?_
      rw [hball_eq (mem_ball_zero_iff.1 hz),
        show (z - 1) * (z - α 0) * (z - α 1) * (z - α 2) * (z - (α₄ : ℂ)) =
          (z - 1) * (∏ j : Fin 3, (z - α j)) * (z - (α₄ : ℂ)) by
          rw [Fin.prod_univ_three]; ring,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), pow_one, smul_eq_mul]
      dsimp [g]; ring
    rw [analyticOrderNatAt, hA.analyticOrderAt_eq_natCast.2 ⟨g, hg_an, hg_ne, hg_eq⟩]; rfl
  · have hor := (div_eq_zero_iff.1 ((hball_eq ((mem_ball_zero_iff.1 hz).trans
        (by norm_num))).symm.trans (sub_eq_zero.2 hzeq))).resolve_right
      (h2ne ((mem_ball_zero_iff.1 hz).trans (by norm_num)))
    simp only [mul_eq_zero, sub_eq_zero] at hor
    rcases hor with (((rfl | rfl) | rfl) | rfl) | rfl
    · exact absurd norm_one (by linarith [mem_ball_zero_iff.1 hz])
    all_goals first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ |
      exact absurd (real_lt_one_of_norm_lt (mem_ball_zero_iff.1 hz)) (by linarith [hα₄_lt.1])

/-- Uniqueness of the interior root triple `α : Fin 3 → ℂ` and exterior real root `α₄ > 1`. -/
theorem ex2_quartic_roots_unique {α α' : Fin 3 → ℂ} {α₄ α₄' : ℝ}
    (hconj : α 1 = starRingEnd ℂ (α 0)) (him0 : 0 < (α 0).im) (him2 : (α 2).im = 0)
    (hnorm : ∀ i, ‖α i‖ < 1) (hα₄ : 1 < α₄)
    (hfact : ∀ z : ℂ, 16 * z ^ 4 - 15 * z ^ 3 - 11 * z ^ 2 - 5 * z - 1 =
      16 * (z - α 0) * (z - α 1) * (z - α 2) * (z - (α₄ : ℂ)))
    (hconj' : α' 1 = starRingEnd ℂ (α' 0)) (him0' : 0 < (α' 0).im) (him2' : (α' 2).im = 0)
    (hnorm2' : ‖α' 2‖ < 1) (hα₄' : 1 < α₄')
    (hroots' : (∀ i : Fin 3, 16 * α' i ^ 4 - 15 * α' i ^ 3 - 11 * α' i ^ 2 - 5 * α' i - 1 = 0) ∧
      16 * α₄' ^ 4 - 15 * α₄' ^ 3 - 11 * α₄' ^ 2 - 5 * α₄' - 1 = 0) :
    α' = α ∧ α₄' = α₄ := by
  have hmem z (hz : 16 * z ^ 4 - 15 * z ^ 3 - 11 * z ^ 2 - 5 * z - 1 = 0) :
      z = α 0 ∨ z = α 1 ∨ z = α 2 ∨ z = (α₄ : ℂ) := by
    rw [hfact z] at hz
    simpa only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero, or_assoc] using hz
  have h0_eq : α' 0 = α 0 := by
    rcases hmem (α' 0) (hroots'.1 0) with h | h | h | h; · exact h
    all_goals exfalso; have hi := congrArg Complex.im h; simp [hconj, him2] at hi; linarith
  have h2_eq : α' 2 = α 2 := by
    rcases hmem (α' 2) (hroots'.1 2) with h | h | h | h
    · exact absurd (congrArg Complex.im h) (by rw [him2']; linarith)
    · exact absurd (congrArg Complex.im h) (by simp [him2', hconj]; linarith)
    · exact h
    · exact absurd (real_lt_one_of_norm_lt (h ▸ hnorm2')) (by linarith)
  have h4C : (α₄' : ℂ) = (α₄ : ℂ) := by
    rcases hmem (α₄' : ℂ) (by exact_mod_cast hroots'.2) with h | h | h | h
    · exact absurd (real_lt_one_of_norm_lt (h ▸ hnorm 0)) (by linarith)
    · exact absurd (real_lt_one_of_norm_lt (h ▸ hnorm 1)) (by linarith)
    · exact absurd (real_lt_one_of_norm_lt (h ▸ hnorm 2)) (by linarith)
    · exact h
  exact ⟨funext fun i ↦ by fin_cases i <;> [exact h0_eq;
    (dsimp; rw [hconj', h0_eq, hconj]); exact h2_eq], Complex.ofReal_inj.1 h4C⟩

private lemma ex2_vieta_of_fact {α : Fin 3 → ℂ} {α₄ : ℝ} (hα₄ : 1 < α₄)
    (hfact : ∀ z : ℂ, 16 * z ^ 4 - 15 * z ^ 3 - 11 * z ^ 2 - 5 * z - 1 =
      16 * (z - α 0) * (z - α 1) * (z - α 2) * (z - (α₄ : ℂ))) :
    (∏ j : Fin 3, (α j - 1)) = -1 / ((α₄ : ℂ) - 1) ∧
      (∏ j : Fin 3, α j) = -1 / (16 * (α₄ : ℂ)) ∧
      (Finset.univ.val.map α).esymm 1 = 15 / 16 - (α₄ : ℂ) ∧
      (Finset.univ.val.map α).esymm 2 = (α₄ : ℂ) ^ 2 - 15 / 16 * (α₄ : ℂ) - 11 / 16 ∧
      16 * (α₄ : ℂ) ^ 4 - 15 * (α₄ : ℂ) ^ 3 - 11 * (α₄ : ℂ) ^ 2 - 5 * (α₄ : ℂ) - 1 = 0 := by
  have he1 : α 0 + α 1 + α 2 = 15 / 16 - (α₄ : ℂ) := by
    linear_combination (hfact 2 - 3 * hfact 1 - hfact (-1) + 3 * hfact 0) / 96
  refine ⟨?_, ?_, ?_, ?_, by rw [hfact (α₄ : ℂ)]; simp⟩
  · rw [Fin.prod_univ_three, eq_div_iff (sub_ne_zero.2 (Complex.ofReal_ne_one.2 hα₄.ne'))]
    linear_combination -(hfact 1) / 16
  · rw [Fin.prod_univ_three, eq_div_iff (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.2 (by linarith)))]; linear_combination -(hfact 0)
  · rw [Finset.esymm_map_val, show (Finset.univ : Finset (Fin 3)).powersetCard 1 =
      {{0}, {1}, {2}} by decide]; simp [Finset.sum_insert]; linear_combination he1
  · rw [Finset.esymm_map_val, show (Finset.univ : Finset (Fin 3)).powersetCard 2 =
      {{0, 1}, {0, 2}, {1, 2}} by decide, Finset.sum_insert (by decide), Finset.sum_pair
      (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair
      (by decide)]
    linear_combination -(hfact 1 + hfact (-1) - 2 * hfact 0) / 32 - (α₄ : ℂ) * he1

private lemma ex2_exact_pi_phi {α : Fin 3 → ℂ} (hnorm : ∀ i, ‖α i‖ < 1) (h0 : ∀ i, α i ≠ 0)
    (h1 : ∀ i, α i ≠ 1) (hpair : Pairwise fun i j ↦ α i ≠ α j)
    (hroot : ∀ i : Fin 3, natPgf ex2Measure (ex2ClaimSeq 0) (α i) *
      natPgf ex2Measure (ex2PremSeq 0) (α i)⁻¹ = 1) :
    let fC : ℤ → ℂ := fun k ↦ (stepPmf ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) k : ℂ)
    let FC : ℤ → ℂ := fun k ↦ (stepCdf ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) k : ℂ)
    (∀ c : Fin 4, (walkMaxPmf ex2Measure ex2ClaimSeq ex2PremSeq c : ℂ) = exactPiRec fC FC α c) ∧
      (∀ u ≤ 4, (intSurvProb ex2Measure ex2ClaimSeq ex2PremSeq u : ℂ) =
        exactPhiRec fC FC α u) := by
  obtain ⟨_, _, hX, hY, hXY, hidX, hidY, hle, hint⟩ := ex2_model_laws
  have hf : stepPmf ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) (-((3 : ℕ) + 1 : ℤ)) ≠ 0 := by
    rw [show (-((3 : ℕ) + 1 : ℤ)) = -4 by norm_num, ex2_step_vals.1]; norm_num
  have hnet : 0 < ∫ ω, ((ex2PremSeq 0 ω : ℝ) - (ex2ClaimSeq 0 ω : ℝ)) ∂ex2Measure := by
    rw [ex2_expectations.2.2]; norm_num
  refine ⟨fun c ↦ ?_, fun u hu ↦ ?_⟩
  · simpa only [ex2_expectations.2.2, Complex.ofReal_one, one_mul] using
      thm_exact_walkMaxPmf (n := 3) hX hY hXY hidX hidY hle hint hnet (fun i ↦ (hnorm i).le) h0 h1
        hroot hpair hf c
  · simpa only [ex2_expectations.2.2, Complex.ofReal_one, one_mul] using
      thm_exact_intSurvProb (n := 3) hX hY hXY hidX hidY hle hint hnet (fun i ↦ (hnorm i).le)
        h0 h1 hroot hpair hf hu

/-- Forward survival recurrence for `u ≥ 4` in Example 2. -/
theorem ex2_survProb_rec {u : ℕ} (hu : 4 ≤ u) :
    intSurvProb ex2Measure ex2ClaimSeq ex2PremSeq u = 32 *
      (intSurvProb ex2Measure ex2ClaimSeq ex2PremSeq (u - 4) -
        ∑ i ∈ Finset.Icc 1 (u - 1), intSurvProb ex2Measure ex2ClaimSeq ex2PremSeq i *
          stepPmf ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) ((u : ℤ) - 4 - (i : ℤ))) := by
  obtain ⟨_, _, hX, hY, hXY, hidX, hidY, hle, _⟩ := ex2_model_laws
  simpa only [show (3 : ℕ) + 1 = 4 by rfl, show (-((3 : ℕ) + 1 : ℤ)) = -4 by norm_num,
    show ((3 : ℕ) + 1 : ℤ) = 4 by norm_num, ex2_step_vals.1, one_div, inv_inv] using
    thm_exact_intSurvProb_recurrence (n := 3) hX hY hXY hidX hidY hle
      (by rw [show (-((3 : ℕ) + 1 : ℤ)) = -4 by norm_num, ex2_step_vals.1]; norm_num) hu

/-- Exact survival probabilities `φ(0)..φ(4)` in Example 2 in root-product and Vieta forms. -/
theorem ex2_survProb_of_roots {α : Fin 3 → ℂ} {α₄ : ℝ} (hnorm : ∀ i, ‖α i‖ < 1)
    (h0 : ∀ i, α i ≠ 0) (h1 : ∀ i, α i ≠ 1) (hpair : Pairwise fun i j ↦ α i ≠ α j)
    (hα₄ : 1 < α₄) (hfact : ∀ z : ℂ, 16 * z ^ 4 - 15 * z ^ 3 - 11 * z ^ 2 - 5 * z - 1 =
      16 * (z - α 0) * (z - α 1) * (z - α 2) * (z - (α₄ : ℂ))) :
    let φ := intSurvProb ex2Measure ex2ClaimSeq ex2PremSeq
    ((φ 0 : ℂ) = -(1 / ∏ j : Fin 3, (α j - 1))) ∧ (φ 0 = α₄ - 1) ∧
    ((φ 1 : ℂ) = 32 * ∏ j : Fin 3, (α j / (α j - 1))) ∧ (φ 1 = 2 * (α₄ - 1) / α₄) ∧
    (φ 2 = -32 * α₄ ^ 2 + 30 * α₄ + 23 + 11 / α₄) ∧
    (φ 3 = 176 * α₄ ^ 2 - 197 * α₄ - 90 - 33 / α₄) ∧
    (φ 4 = 32 * (φ 0 - φ 1 * (65 / 256) - φ 2 * (33 / 128) - φ 3 * (9 / 64))) ∧
    (φ 4 = -528 * α₄ ^ 2 + 671 * α₄ + 167 + 74 / α₄) := by
  intro φ; have hα₄0 : (α₄ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hα₄1 : (α₄ : ℂ) - 1 ≠ 0 := sub_ne_zero.2 (Complex.ofReal_ne_one.2 hα₄.ne')
  have hm4 : (-((3 : ℕ) + 1 : ℤ)) = -4 := by norm_num
  have hroot (i : Fin 3) : natPgf ex2Measure (ex2ClaimSeq 0) (α i) *
      natPgf ex2Measure (ex2PremSeq 0) (α i)⁻¹ = 1 :=
    (mul_natPgf_inv_eq_one_iff ex2_model_laws.2.2.2.2.2.2.2.1 (h0 i)).2 (sub_eq_zero.1 (by
      rw [ex2_clearedStepGenFun_eq ((hnorm i).trans (by norm_num)), hfact (α i)]
      fin_cases i <;> simp))
  obtain ⟨hprod1, hprod0, he1, he2, hq4⟩ := ex2_vieta_of_fact hα₄ hfact
  obtain ⟨_, hphi⟩ := ex2_exact_pi_phi hnorm h0 h1 hpair hroot
  have hphi' : ∀ u ≤ 4, (φ u : ℂ) = _ := hphi
  have hφ0C : (φ 0 : ℂ) = -(1 / ∏ j : Fin 3, (α j - 1)) := by
    rw [hphi' 0 (by decide), exactPhiRec_zero]; ring
  have hφ0 : φ 0 = α₄ - 1 :=
    Complex.ofReal_inj.1 (by rw [hφ0C, hprod1]; push_cast; field_simp [hα₄1])
  have hφ1C : (φ 1 : ℂ) = 32 * ∏ j : Fin 3, (α j / (α j - 1)) := by
    simpa [one_div, hm4, ex2_step_vals.1] using (hphi' 1 (by decide)).trans (exactPhiRec_one _ _ α)
  have hφ1 : φ 1 = 2 * (α₄ - 1) / α₄ := Complex.ofReal_inj.1 (by
    rw [hφ1C, Finset.prod_div_distrib, hprod0, hprod1]; push_cast; field_simp [hα₄0, hα₄1]; ring)
  have hφ2 : φ 2 = -32 * α₄ ^ 2 + 30 * α₄ + 23 + 11 / α₄ := Complex.ofReal_inj.1 <| by
    have h := hphi' 2 (by decide)
    rw [exactPhiRec_two (by decide), hm4, show (-4 + 1 : ℤ) = -3 by norm_num, ex2_step_vals.1,
      ex2_step_vals.2.2.2.2.2.1, ← hphi' 1 (by decide), hφ1, hprod0, hprod1,
      show (3 : ℕ) - 1 = 2 by rfl, he2] at h
    rw [h]; push_cast; field_simp [hα₄0, hα₄1]; linear_combination 2048 * hq4
  have hφ3 : φ 3 = 176 * α₄ ^ 2 - 197 * α₄ - 90 - 33 / α₄ := Complex.ofReal_inj.1 <| by
    have h := hphi' 3 (by decide)
    rw [exactPhiRec_three (by decide), hm4, show (-4 + 1 : ℤ) = -3 by norm_num,
      show (-4 + 2 : ℤ) = -2 by norm_num, ex2_step_vals.1, ex2_step_vals.2.2.2.2.2.1,
      ex2_step_vals.2.2.2.2.2.2.1, ← hphi' 2 (by decide), ← hphi' 1 (by decide), hφ2, hφ1, hprod0,
      hprod1, show (3 : ℕ) - 1 = 2 by rfl, show (3 : ℕ) - 2 = 1 by rfl, he2, he1] at h
    rw [h]; push_cast; field_simp [hα₄0, hα₄1]; linear_combination 262144 * hq4
  have hφ4 : φ 4 = 32 * (φ 0 - φ 1 * (65 / 256) - φ 2 * (33 / 128) - φ 3 * (9 / 64)) := by
    dsimp [φ]; rw [ex2_survProb_rec (by decide), show Finset.Icc 1 (4 - 1) = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num [ex2_step_vals.2.1, ex2_step_vals.2.2.1, ex2_step_vals.2.2.2.1]; ring
  exact ⟨hφ0C, hφ0, hφ1C, hφ1, hφ2, hφ3, hφ4, by
    rw [hφ4, hφ0, hφ1, hφ2, hφ3]; field_simp [(by linarith : α₄ ≠ 0)]; ring⟩

/-- Numerical bounds for `φ(0)..φ(4)` matching `sn-article.tex` lines 766–780 to `< 10⁻⁵`. -/
theorem ex2_survProb_approx :
    let φ := intSurvProb ex2Measure ex2ClaimSeq ex2PremSeq
    |φ 0 - 0.535194| < (10 : ℝ) ^ (-5 : ℤ) ∧ |φ 1 - 0.697233| < (10 : ℝ) ^ (-5 : ℤ) ∧
    |φ 2 - 0.802783| < (10 : ℝ) ^ (-5 : ℤ) ∧ |φ 3 - 0.871536| < (10 : ℝ) ^ (-5 : ℤ) ∧
    |φ 4 - 0.916321| < (10 : ℝ) ^ (-5 : ℤ) := by
  obtain ⟨α, α₄, _, _, _, _, _, hα₄, hfact, hprops, hpair, _, _, _, _, _⟩ := ex2_quartic_roots
  obtain ⟨_, h0, _, h1, h2, h3, _, h4⟩ := ex2_survProb_of_roots (fun i ↦ (hprops i).1)
    (fun i ↦ (hprops i).2.1) (fun i ↦ (hprops i).2.2) hpair (by linarith [hα₄.1]) hfact
  have hα₄0 : 0 < α₄ := by linarith [hα₄.1]
  have hinv1 : (10 ^ 9 / 1535193944 : ℝ) < α₄⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ hα₄0]; linarith [hα₄.2]
  have hinv2 : α₄⁻¹ < (10 ^ 9 / 1535193943 : ℝ) := by
    rw [inv_eq_one_div, div_lt_iff₀ hα₄0]; linarith [hα₄.1]
  have hsq1 : (1535193943 / 10 ^ 9 : ℝ) ^ 2 < α₄ ^ 2 := by nlinarith [hα₄.1]
  have hsq2 : α₄ ^ 2 < (1535193944 / 10 ^ 9 : ℝ) ^ 2 := by nlinarith [hα₄.1, hα₄.2]
  rw [show (10 : ℝ) ^ (-5 : ℤ) = 1 / 100000 by norm_num]
  refine ⟨by rw [h0, abs_lt]; constructor <;> linarith [hα₄.1, hα₄.2],
    by rw [h1, show 2 * (α₄ - 1) / α₄ = 2 - 2 * α₄⁻¹ by field_simp [hα₄0.ne'], abs_lt]
       constructor <;> linarith,
    by rw [h2, div_eq_mul_inv, abs_lt]; constructor <;> linarith [hα₄.1, hα₄.2],
    by rw [h3, div_eq_mul_inv, abs_lt]; constructor <;> linarith [hα₄.1, hα₄.2],
    by rw [h4, div_eq_mul_inv, abs_lt]; constructor <;> linarith [hα₄.1, hα₄.2]⟩

/-- Cleared-denominator rational generating-function identity on `‖s‖ < 1` in Example 2. -/
theorem ex2_survGenFun_mul_eq {s : ℂ} (hs : ‖s‖ < 1) :
    survGenFun ex2Measure ex2ClaimSeq ex2PremSeq s *
        (1 / 16 + s / 4 + 3 / 8 * s ^ 2 + s ^ 3 / 4 - 31 / 16 * s ^ 4 + s ^ 5) =
      (2 - s) * ∑ i ∈ Finset.range 4, (walkMaxPmf ex2Measure ex2ClaimSeq ex2PremSeq i : ℂ) *
        ∑ j ∈ Finset.range (4 - i), s ^ (j + i) *
          (stepCdf ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) (-4 + (j : ℤ)) : ℂ) := by
  obtain ⟨_, _, hX, hY, hXY, hidX, hidY, hle, hint⟩ := ex2_model_laws
  have h2s : 2 - s ≠ 0 := sub_ne_zero.2 fun h ↦ by
    have : ‖s‖ = 2 := by rw [← h, Complex.norm_ofNat]
    linarith
  have hcan := survGenFun_mul_cleared_eq hX hY hXY hidX hidY hle hint
    (by rw [ex2_expectations.2.2]; norm_num) hs
  simp only [Nat.cast_ofNat] at hcan
  have hcl : clearedStepGenFun ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) 4 s - s ^ 4 =
      (1 / 16 + s / 4 + 3 / 8 * s ^ 2 + s ^ 3 / 4 - 31 / 16 * s ^ 4 + s ^ 5) / (2 - s) := by
    rw [ex2_clearedStepGenFun_eq (hs.trans (by norm_num))]; field_simp [h2s]; ring
  rw [show (1 / 16 + s / 4 + 3 / 8 * s ^ 2 + s ^ 3 / 4 - 31 / 16 * s ^ 4 + s ^ 5 : ℂ) =
      (2 - s) * (clearedStepGenFun ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) 4 s - s ^ 4) by
    rw [hcl]; field_simp [h2s], ← mul_assoc, mul_comm _ (2 - s), mul_assoc, hcan]

/-- Rational generating function `Ξ(s)` on `‖s‖ < 1` away from the 3 interior roots `α`. -/
theorem ex2_survGenFun_eq {α : Fin 3 → ℂ} {α₄ : ℝ} (hα₄ : 1 < α₄)
    (hfact : ∀ z : ℂ, 16 * z ^ 4 - 15 * z ^ 3 - 11 * z ^ 2 - 5 * z - 1 =
      16 * (z - α 0) * (z - α 1) * (z - α 2) * (z - (α₄ : ℂ)))
    {s : ℂ} (hs : ‖s‖ < 1) (hne : ∀ i : Fin 3, s ≠ α i) :
    survGenFun ex2Measure ex2ClaimSeq ex2PremSeq s =
      ((2 - s) * ∑ i ∈ Finset.range 4, (walkMaxPmf ex2Measure ex2ClaimSeq ex2PremSeq i : ℂ) *
        ∑ j ∈ Finset.range (4 - i), s ^ (j + i) *
          (stepCdf ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) (-4 + (j : ℤ)) : ℂ)) /
        (1 / 16 + s / 4 + 3 / 8 * s ^ 2 + s ^ 3 / 4 - 31 / 16 * s ^ 4 + s ^ 5) := by
  refine (eq_div_iff ?_).2 (ex2_survGenFun_mul_eq hs)
  rw [show 1 / 16 + s / 4 + 3 / 8 * s ^ 2 + s ^ 3 / 4 - 31 / 16 * s ^ 4 + s ^ 5 =
    (s - 1) * (s - α 0) * (s - α 1) * (s - α 2) * (s - (α₄ : ℂ)) by
    linear_combination (s - 1) * hfact s / 16]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (sub_ne_zero.2 fun h ↦ hs.ne (by rw [h, norm_one]))
    (sub_ne_zero.2 (hne 0))) (sub_ne_zero.2 (hne 1))) (sub_ne_zero.2 (hne 2)))
    (sub_ne_zero.2 fun h ↦ by linarith [real_lt_one_of_norm_lt (h ▸ hs)])

/-- Numerator polynomial of the rational generating function `Ξ(s)` in Example 2. -/
@[nolint defsWithUnderscore]
def ex2SurvNumPoly : Polynomial ℂ :=
  (Polynomial.C 2 - Polynomial.X) *
    ∑ i ∈ Finset.range 4, Polynomial.C (walkMaxPmf ex2Measure ex2ClaimSeq ex2PremSeq i : ℂ) *
      ∑ j ∈ Finset.range (4 - i), Polynomial.X ^ (j + i) *
        Polynomial.C (stepCdf ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) (-4 + (j : ℤ)) : ℂ)
/-- Definitional expansion of `ex2SurvNumPoly`. -/
theorem ex2SurvNumPoly_def :
    ex2SurvNumPoly = (Polynomial.C 2 - Polynomial.X) *
      ∑ i ∈ Finset.range 4, Polynomial.C (walkMaxPmf ex2Measure ex2ClaimSeq ex2PremSeq i : ℂ) *
        ∑ j ∈ Finset.range (4 - i), Polynomial.X ^ (j + i) * Polynomial.C
          (stepCdf ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) (-4 + (j : ℤ)) : ℂ) := by rfl
/-- Evaluation of `ex2SurvNumPoly` recovers the RHS numerator of `ex2_survGenFun_eq`. -/
@[simp] theorem ex2SurvNumPoly_eval (s : ℂ) :
    ex2SurvNumPoly.eval s = (2 - s) *
      ∑ i ∈ Finset.range 4, (walkMaxPmf ex2Measure ex2ClaimSeq ex2PremSeq i : ℂ) *
        ∑ j ∈ Finset.range (4 - i), s ^ (j + i) *
          (stepCdf ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0) (-4 + (j : ℤ)) : ℂ) := by
  rw [ex2SurvNumPoly_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Polynomial.eval_pow]

/-- The `s ^ 4` coefficient of `ex2SurvNumPoly` equals `-φ(0)` (`sn-article.tex` line 783). -/
theorem ex2SurvNumPoly_coeff_four :
    ex2SurvNumPoly.coeff 4 = -(intSurvProb ex2Measure ex2ClaimSeq ex2PremSeq 0 : ℂ) := by
  let w := walkMaxPmf ex2Measure ex2ClaimSeq ex2PremSeq
  let F := stepCdf ex2Measure (ex2ClaimSeq 0) (ex2PremSeq 0)
  let P : Polynomial ℂ := ∑ i ∈ Finset.range 4, Polynomial.C (w i : ℂ) *
    ∑ j ∈ Finset.range (4 - i), Polynomial.X ^ (j + i) * Polynomial.C (F (-4 + (j : ℤ)) : ℂ)
  have hsc (s : Finset ℕ) (f : ℕ → Polynomial ℂ) (k : ℕ) :
      (∑ x ∈ s, f x).coeff k = ∑ x ∈ s, (f x).coeff k := map_sum (Polynomial.lcoeff ℂ k) f s
  have hPc k : P.coeff k = ∑ i ∈ Finset.range 4, (w i : ℂ) * ∑ j ∈ Finset.range (4 - i),
      if j + i = k then (F (-4 + (j : ℤ)) : ℂ) else 0 := by
    dsimp [P]
    simp only [hsc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_C]
    exact Finset.sum_congr rfl fun i _ ↦ congr_arg _ (Finset.sum_congr rfl
      fun j _ ↦ by split_ifs <;> first | omega | rfl)
  have hdeg : P.coeff 4 = 0 := by
    rw [hPc]; exact Finset.sum_eq_zero fun i hi ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero
      fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ by rw [Finset.mem_range] at hi hj; omega)
  have h3 : P.coeff 3 = ∑ i : Fin 4, (w i : ℂ) * (F (-1 - (i : ℤ)) : ℂ) := by
    rw [hPc, ← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun i _ ↦ congr_arg _ ?_
    rw [Finset.sum_eq_single (3 - (i : ℕ)) (fun j _ hne ↦ ite_eq_right_iff.mpr fun h ↦
      absurd h (by omega)) (fun hn ↦ absurd (Finset.mem_range.2 (by omega)) hn),
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]; congr 2; omega
  obtain ⟨α, _, _, _, _, _, _, _, _, hprops, hpair, hroot, _, _, _, _⟩ := ex2_quartic_roots
  obtain ⟨hpi, hphi⟩ := ex2_exact_pi_phi (fun i ↦ (hprops i).1) (fun i ↦ (hprops i).2.1)
    (fun i ↦ (hprops i).2.2) hpair hroot
  have hm4 : (-((3 : ℕ) + 1 : ℤ)) = -4 := by norm_num
  rw [ex2SurvNumPoly_def]; change ((Polynomial.C 2 - Polynomial.X) * P).coeff 4 = _
  rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, hdeg,
    mul_zero, zero_sub, h3, hphi 0 (by decide), exactPhiRec_zero_eq_sum α
      (by rw [hm4, ex2_step_vals.2.2.2.2.1, ex2_step_vals.1])
      (by rw [hm4, ex2_step_vals.1]; norm_num)]
  exact congr_arg Neg.neg (Finset.sum_congr rfl fun c _ ↦ by rw [hpi c])
end Example2

end Papers.arxiv_2306_16897
