module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitrios Los and Thomas Sauerwald, "Balanced Allocations in Batches: The Tower of Two Choices",
arXiv:2302.04399 (v1), https://arxiv.org/abs/2302.04399 (SPAA 2023,
https://doi.org/10.1145/3558481.3591088). Original paper copyright (c) 2023 Dimitrios Los and
Thomas Sauerwald, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2302_04399.BatchedProcess

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi

/-!
# Fubini Disintegration and Exponential Moments for Batched Allocations

This module establishes adaptedness of batched load trajectories and Markov policies, independence
and Fubini disintegration of upcoming batch draws over the natural filtration `allocFiltration`,
conditional expectation and event-probability bridges, the exact single-batch exponential moment
identity, and exponential integrability of batched loads for Dimitrios Los and Thomas Sauerwald,
*Balanced Allocations in Batches: The Tower of Two Choices* (`arXiv:2302.04399`, Sections 3–5).

## Main declarations

* `Papers.«arxiv-2302.04399».measurable_batchSortedLoad`,
  `Papers.«arxiv-2302.04399».measurable_stepRawLoad`,
  `Papers.«arxiv-2302.04399».measurable_stepSortedLoad`,
  `Papers.«arxiv-2302.04399».measurable_stepGap`,
  `Papers.«arxiv-2302.04399».isAdaptiveBatchPolicy_mkMarkovPolicy`,
  `Papers.«arxiv-2302.04399».isAdaptiveBatchPolicy_tieBrokenPolicy`: filtration measurability of
  load processes and Markov / random tie-breaking batch policies.
* `Papers.«arxiv-2302.04399».hasLaw_windowDraw`,
  `Papers.«arxiv-2302.04399».hasLaw_batchDraw`,
  `Papers.«arxiv-2302.04399».indep_windowDraw_filtration`,
  `Papers.«arxiv-2302.04399».indep_batchDraw_filtration`,
  `Papers.«arxiv-2302.04399».condExp_windowDraw_eq_integral`,
  `Papers.«arxiv-2302.04399».condExp_batch_eq_integral`,
  `Papers.«arxiv-2302.04399».setIntegral_windowDraw_eq_integral`,
  `Papers.«arxiv-2302.04399».setIntegral_batch_eq_integral`,
  `Papers.«arxiv-2302.04399».measureReal_windowDraw_inter_eq_integral`,
  `Papers.«arxiv-2302.04399».measureReal_batch_inter_eq_integral`,
  `Papers.«arxiv-2302.04399».measureReal_windowDraw_inter_le_mul`,
  `Papers.«arxiv-2302.04399».measureReal_batch_inter_le_mul`,
  `Papers.«arxiv-2302.04399».le_measureReal_batch_inter`,
  `Papers.«arxiv-2302.04399».le_condExp_indicator_batch`: Fubini disintegration and conditional
  probability bounds over upcoming batch draws.
* `Papers.«arxiv-2302.04399».integral_batch_exp_bin_update`,
  `Papers.«arxiv-2302.04399».integrable_exp_mul_batchSortedLoad`,
  `Papers.«arxiv-2302.04399».integrable_exp_mul_stepSortedLoad`: exact single-batch exponential
  moment factorization and exponential integrability of batched loads.
-/

public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2302_04399

/-! ### 1. Filtration Measurability of Loads and Markov Policies -/

private def histRestrict (t : ℕ) (ω : AllocTraj) : ↥(Finset.range t) → BatchStepSpace :=
  (Finset.range t).restrict ω

private lemma measurable_histRestrict (t : ℕ) :
    Measurable[allocFiltration t] (histRestrict t) :=
  comap_measurable _

private def extendZero (t : ℕ) (h : ↥(Finset.range t) → BatchStepSpace) : AllocTraj :=
  fun n ↦ if hn : n ∈ Finset.range t then h ⟨n, hn⟩ else (0, 0)

private lemma histRestrict_extendZero (t : ℕ) (h : ↥(Finset.range t) → BatchStepSpace) :
    histRestrict t (extendZero t h) = h := by
  funext ⟨n, hn⟩
  change (if h' : n ∈ Finset.range t then h ⟨n, h'⟩ else (0, 0)) = h ⟨n, hn⟩
  exact dite_eq_left_of_eq_true (eq_true hn)

private lemma measurable_extendZero (t : ℕ) :
    Measurable[inferInstance, allocFiltration t] (extendZero t) := by
  change Measurable[inferInstance,
    MeasurableSpace.pi.comap (Finset.range t).restrict] (extendZero t)
  rw [measurable_iff_comap_le, MeasurableSpace.comap_comp]
  have hcomp : ((Finset.range t).restrict ∘ extendZero t) = id := by
    funext h
    exact histRestrict_extendZero t h
  rw [hcomp, MeasurableSpace.comap_id]

private lemma eq_comp_histRestrict_of_measurable {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {t : ℕ} {f : AllocTraj → α}
    (hf : Measurable[allocFiltration t] f) :
    f = (f ∘ extendZero t) ∘ histRestrict t := by
  ext ω
  simp only [Function.comp_apply]
  have hs : MeasurableSet[allocFiltration t] (f ⁻¹' {f (extendZero t (histRestrict t ω))}) :=
    hf (measurableSet_singleton _)
  rcases hs with ⟨S, _, hS⟩
  have h1 : histRestrict t (extendZero t (histRestrict t ω)) ∈ S := by
    change extendZero t (histRestrict t ω) ∈ (Finset.range t).restrict ⁻¹' S
    rw [hS]
    rfl
  rw [histRestrict_extendZero] at h1
  have h2 : ω ∈ f ⁻¹' {f (extendZero t (histRestrict t ω))} := by
    rw [← hS]
    exact h1
  exact h2

private lemma measurable_comp_of {α β γ : Type*} {mα : MeasurableSpace α}
    [MeasurableSpace β] [MeasurableSpace γ] {g : β → γ} {f : α → β}
    (hg : Measurable g) (hf : Measurable[mα] f) :
    Measurable[mα] (g ∘ f) :=
  fun _ hs ↦ hf (hg hs)

private lemma measurable_comp_fun {α β γ : Type*} {mα : MeasurableSpace α}
    [MeasurableSpace β] [MeasurableSpace γ] {g : β → γ} {f : α → β}
    (hg : Measurable g) (hf : Measurable[mα] f) :
    Measurable[mα] (fun a ↦ g (f a)) :=
  fun _ hs ↦ hf (hg hs)

private lemma measurable_pi_of {α ι : Type*} {β : ι → Type*} {mα : MeasurableSpace α}
    [∀ i, MeasurableSpace (β i)] {f : α → ∀ i, β i}
    (hf : ∀ i, Measurable[mα] (fun a ↦ f a i)) :
    Measurable[mα] f :=
  @measurable_pi_iff α ι β mα _ f |>.mpr hf

private lemma measurable_batchRawUpdate_apply_aux {n b : ℕ}
    {m : MeasurableSpace AllocTraj}
    {Y : AllocTraj → Fin n → ℝ} (hY : Measurable[m] Y)
    {P : AllocTraj → Fin n → ℝ} (hP : Measurable[m] P)
    {B : AllocTraj → Fin b → BatchStepSpace} (hB : Measurable[m] B)
    (hn : 0 < n) (r : ℕ) :
    Measurable[m] (fun ω ↦
      batchRawUpdate (Y ω)
        (fun j : Fin b ↦ sampleBin hn (P ω) (B ω j).1)
        (fun j : Fin b ↦ (B ω j).2)
        r) := by
  refine measurable_pi_of fun i ↦ ?_
  have h_eq : (fun ω ↦
      batchRawUpdate (Y ω)
        (fun j : Fin b ↦ sampleBin hn (P ω) (B ω j).1)
        (fun j : Fin b ↦ (B ω j).2)
        r i) =
      fun ω ↦ Y ω i + ∑ j ∈ Finset.univ.filter (fun j : Fin b ↦ j.val < r),
        ((if sampleBin hn (P ω) (B ω j).1 = i then (B ω j).2 else 0) -
          (B ω j).2 / (n : ℝ)) := by
    ext ω; simp [batchRawUpdate_apply]
  rw [h_eq]
  have hYi : Measurable[m] (fun ω ↦ Y ω i) := measurable_comp_of (measurable_pi_apply i) hY
  refine hYi.add (Finset.measurable_sum _ fun j _ ↦ ?_)
  have hBj : Measurable[m] (fun ω ↦ B ω j) := measurable_comp_of (measurable_pi_apply j) hB
  have hu : Measurable[m] (fun ω ↦ (B ω j).1) := measurable_comp_of measurable_fst hBj
  have hw : Measurable[m] (fun ω ↦ (B ω j).2) := measurable_comp_of measurable_snd hBj
  have hbin : Measurable[m] (fun ω ↦ sampleBin hn (P ω) (B ω j).1) :=
    measurable_comp_of (measurable_uncurry_sampleBin hn) (hP.prodMk hu)
  exact (Measurable.ite (hbin (measurableSet_singleton i)) hw measurable_const).sub
    (hw.div_const _)

private lemma measurable_batchDraw_filtration {b k t : ℕ} (ht : (k + 1) * b ≤ t) :
    Measurable[allocFiltration t] (batchDraw b k) := by
  refine measurable_pi_of fun j ↦ ?_
  have hlt : k * b + j.val < t := by
    have h1 : k * b + j.val < k * b + b := Nat.add_lt_add_left j.isLt (k * b)
    have h2 : k * b + b = (k + 1) * b := by ring
    omega
  exact (measurable_stepUniform_filtration hlt).prodMk (measurable_stepWeight_filtration hlt)

theorem measurable_batchSortedLoad {n : ℕ} (hn : 0 < n) (b : ℕ)
    {policy : ℕ → AllocTraj → Fin n → ℝ}
    (hmeas : ∀ k : ℕ, Measurable[allocFiltration (k * b)] (policy k)) (k : ℕ) :
    Measurable[allocFiltration (k * b)] (batchSortedLoad hn b policy k) := by
  induction k with
  | zero =>
    have h0 : batchSortedLoad hn b policy 0 = fun _ ↦ 0 :=
      funext (batchSortedLoad_zero hn b policy)
    rw [h0]
    exact measurable_const
  | succ k ih =>
    have hle : k * b ≤ (k + 1) * b := Nat.mul_le_mul_right b (Nat.le_succ k)
    have hraw := measurable_batchRawUpdate_apply_aux
      (ih.mono (allocFiltration.mono hle) le_rfl)
      ((hmeas k).mono (allocFiltration.mono hle) le_rfl)
      (measurable_batchDraw_filtration le_rfl) hn b
    have hcomp : batchSortedLoad hn b policy (k + 1) =
        sortDesc ∘ (fun ω ↦ batchRawUpdate (batchSortedLoad hn b policy k ω)
          (fun j : Fin b ↦ sampleBin hn (policy k ω) (batchDraw b k ω j).1)
          (fun j : Fin b ↦ (batchDraw b k ω j).2) b) := by
      ext ω
      rw [Function.comp_apply, batchSortedLoad_succ, batchSortedUpdate_def]
    rw [hcomp]
    exact measurable_comp_of (measurable_sortDesc n) hraw

theorem measurable_stepRawLoad {n : ℕ} (hn : 0 < n) (b : ℕ)
    {policy : ℕ → AllocTraj → Fin n → ℝ}
    (hmeas : ∀ k : ℕ, Measurable[allocFiltration (k * b)] (policy k)) (t : ℕ) :
    Measurable[allocFiltration t] (stepRawLoad hn b policy t) := by
  have hdiv_le : (t / b) * b ≤ t := Nat.div_mul_le_self t b
  have hY : Measurable[allocFiltration t] (batchSortedLoad hn b policy (t / b)) :=
    (measurable_batchSortedLoad hn b hmeas (t / b)).mono (allocFiltration.mono hdiv_le) le_rfl
  have hP : Measurable[allocFiltration t] (policy (t / b)) :=
    (hmeas (t / b)).mono (allocFiltration.mono hdiv_le) le_rfl
  refine measurable_pi_of fun i ↦ ?_
  have h_eq : (fun ω ↦ stepRawLoad hn b policy t ω i) =
      fun ω ↦ batchSortedLoad hn b policy (t / b) ω i +
        ∑ j ∈ (Finset.univ.filter (fun j : Fin b ↦ j.val < t % b)).attach,
          ((if sampleBin hn (policy (t / b) ω) (batchDraw b (t / b) ω j.1).1 = i
              then (batchDraw b (t / b) ω j.1).2 else 0) -
            (batchDraw b (t / b) ω j.1).2 / (n : ℝ)) := by
    ext ω
    rw [stepRawLoad_def, batchRawUpdate_apply,
      ← Finset.sum_attach (Finset.univ.filter (fun j : Fin b ↦ j.val < t % b))]
  rw [h_eq]
  have hYi : Measurable[allocFiltration t] (fun ω ↦ batchSortedLoad hn b policy (t / b) ω i) :=
    measurable_comp_of (measurable_pi_apply i) hY
  refine hYi.add (Finset.measurable_sum _ fun j _ ↦ ?_)
  have hj_lt_mod : j.1.val < t % b := (Finset.mem_filter.mp j.2).2
  have hj_lt_t : (t / b) * b + j.1.val < t := by
    have hdivmod := Nat.div_add_mod t b
    have hmul : (t / b) * b = b * (t / b) := Nat.mul_comm _ _
    omega
  have hu : Measurable[allocFiltration t] (fun ω ↦ (batchDraw b (t / b) ω j.1).1) :=
    measurable_stepUniform_filtration hj_lt_t
  have hw : Measurable[allocFiltration t] (fun ω ↦ (batchDraw b (t / b) ω j.1).2) :=
    measurable_stepWeight_filtration hj_lt_t
  have hbin : Measurable[allocFiltration t]
      (fun ω ↦ sampleBin hn (policy (t / b) ω) (batchDraw b (t / b) ω j.1).1) :=
    measurable_comp_of (measurable_uncurry_sampleBin hn) (hP.prodMk hu)
  exact (Measurable.ite (hbin (measurableSet_singleton i)) hw measurable_const).sub
    (hw.div_const _)

theorem measurable_stepSortedLoad {n : ℕ} (hn : 0 < n) (b : ℕ)
    {policy : ℕ → AllocTraj → Fin n → ℝ}
    (hmeas : ∀ k : ℕ, Measurable[allocFiltration (k * b)] (policy k)) (t : ℕ) :
    Measurable[allocFiltration t] (stepSortedLoad hn b policy t) := by
  have hcomp : stepSortedLoad hn b policy t = sortDesc ∘ stepRawLoad hn b policy t := by
    ext ω; rw [Function.comp_apply, stepSortedLoad_def]
  rw [hcomp]
  exact measurable_comp_of (measurable_sortDesc n) (measurable_stepRawLoad hn b hmeas t)

theorem measurable_stepGap {n : ℕ} (hn : 0 < n) (b : ℕ)
    {policy : ℕ → AllocTraj → Fin n → ℝ}
    (hmeas : ∀ k : ℕ, Measurable[allocFiltration (k * b)] (policy k)) (t : ℕ) :
    Measurable[allocFiltration t] (stepGap hn b policy t) := by
  have hcomp : stepGap hn b policy t =
      (fun y : Fin n → ℝ ↦ y ⟨0, hn⟩) ∘ stepSortedLoad hn b policy t := by
    ext ω; rw [Function.comp_apply, stepGap_eq_stepSortedLoad_zero]
  rw [hcomp]
  exact measurable_comp_of (measurable_pi_apply (⟨0, hn⟩ : Fin n))
    (measurable_stepSortedLoad hn b hmeas t)

theorem isAdaptiveBatchPolicy_mkMarkovPolicy {n : ℕ} (hn : 0 < n) (b : ℕ)
    {stepRule : ℕ → (Fin n → ℝ) → Fin n → ℝ}
    (hmeas : ∀ k : ℕ, Measurable (stepRule k))
    (hprob : ∀ k : ℕ, ∀ y : Fin n → ℝ, IsSortedNormalized y → IsProbVec (stepRule k y)) :
    IsAdaptiveBatchPolicy b (mkMarkovPolicy hn b stepRule) := by
  have hboth : ∀ k : ℕ,
      Measurable[allocFiltration (k * b)] (mkMarkovPolicy hn b stepRule k) ∧
      Measurable[allocFiltration (k * b)]
        (batchSortedLoad hn b (mkMarkovPolicy hn b stepRule) k) := by
    intro k
    induction k with
    | zero =>
      have hp0 : mkMarkovPolicy hn b stepRule 0 = fun _ ↦ stepRule 0 0 :=
        funext (mkMarkovPolicy_zero hn b stepRule)
      have hy0 : batchSortedLoad hn b (mkMarkovPolicy hn b stepRule) 0 = fun _ ↦ 0 :=
        funext (batchSortedLoad_zero hn b _)
      rw [hp0, hy0]
      exact ⟨measurable_const, measurable_const⟩
    | succ k ih =>
      have hle : k * b ≤ (k + 1) * b := Nat.mul_le_mul_right b (Nat.le_succ k)
      have hraw := measurable_batchRawUpdate_apply_aux
        (ih.2.mono (allocFiltration.mono hle) le_rfl)
        (ih.1.mono (allocFiltration.mono hle) le_rfl)
        (measurable_batchDraw_filtration le_rfl) hn b
      have hy : Measurable[allocFiltration ((k + 1) * b)]
          (batchSortedLoad hn b (mkMarkovPolicy hn b stepRule) (k + 1)) := by
        have hcomp : batchSortedLoad hn b (mkMarkovPolicy hn b stepRule) (k + 1) =
            sortDesc ∘ (fun ω ↦ batchRawUpdate
              (batchSortedLoad hn b (mkMarkovPolicy hn b stepRule) k ω)
              (fun j : Fin b ↦ sampleBin hn (mkMarkovPolicy hn b stepRule k ω)
                (batchDraw b k ω j).1)
              (fun j : Fin b ↦ (batchDraw b k ω j).2) b) := by
          ext ω; rw [Function.comp_apply, batchSortedLoad_succ, batchSortedUpdate_def]
        rw [hcomp]
        exact measurable_comp_of (measurable_sortDesc n) hraw
      have hp : Measurable[allocFiltration ((k + 1) * b)]
          (mkMarkovPolicy hn b stepRule (k + 1)) := by
        have hcomp : mkMarkovPolicy hn b stepRule (k + 1) =
            stepRule (k + 1) ∘
              batchSortedLoad hn b (mkMarkovPolicy hn b stepRule) (k + 1) :=
          funext (mkMarkovPolicy_succ hn b stepRule k)
        rw [hcomp]
        exact measurable_comp_of (hmeas (k + 1)) hy
      exact ⟨hp, hy⟩
  refine ⟨fun k ↦ (hboth k).1, fun k ω ↦ ?_⟩
  rw [mkMarkovPolicy_eq]
  exact hprob k _ (isSortedNormalized_batchSortedLoad hn b _ k ω)

theorem isAdaptiveBatchPolicy_tieBrokenPolicy {n : ℕ} (hn : 0 < n) (b : ℕ)
    {p : Fin n → ℝ} (hp : IsProbVec p) :
    IsAdaptiveBatchPolicy b (tieBrokenPolicy hn b p) :=
  isAdaptiveBatchPolicy_mkMarkovPolicy hn b (fun _ ↦ measurable_tieBrokenProbVec p)
    (fun _ y _ ↦ isProbVec_tieBrokenProbVec hp y)

/-! ### 2. Joint Measure-Preserving Structure and Conditional Expectation Disintegration -/

private lemma measurePreserving_histRestrict_prod_windowDraw (r t : ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    MeasurePreserving (fun ω : AllocTraj ↦ (histRestrict t ω, windowDraw r t ω))
      (allocMeasure μ)
      ((Measure.pi (fun _ : ↥(Finset.range t) ↦ allocStepMeasure μ)).prod (batchMeasure r μ)) := by
  let idx : ↥(Finset.range t) ⊕ (Fin r) → ℕ
    | .inl i => i.1
    | .inr j => t + j.val
  have hidx_inj : Function.Injective idx := by
    rintro (⟨i₁, hi₁⟩ | ⟨j₁, hj₁⟩) (⟨i₂, hi₂⟩ | ⟨j₂, hj₂⟩) h
    · simp only [idx] at h
      subst h
      rfl
    · simp only [idx, Finset.mem_range] at h hi₁
      omega
    · simp only [idx, Finset.mem_range] at h hi₂
      omega
    · simp only [idx] at h
      have hj : j₁ = j₂ := by omega
      subst hj
      rfl
  rw [allocMeasure_def, batchMeasure_def]
  have hmp1 : MeasurePreserving
      (fun ω : AllocTraj ↦ fun x : ↥(Finset.range t) ⊕ (Fin r) ↦ ω (idx x))
      (Measure.infinitePi (fun _ : ℕ ↦ allocStepMeasure μ))
      (Measure.pi (fun _ : ↥(Finset.range t) ⊕ (Fin r) ↦ allocStepMeasure μ)) := by
    refine ⟨Measurable.of_eval fun x ↦ measurable_pi_apply (idx x), ?_⟩
    rw [Measure.map_infinitePi_infinitePi_of_inj hidx_inj, Measure.infinitePi_eq_pi]
  have hmp2 := MeasureTheory.measurePreserving_sumPiEquivProdPi
    (X := fun _ : ↥(Finset.range t) ⊕ (Fin r) ↦ BatchStepSpace)
    (fun _ : ↥(Finset.range t) ⊕ (Fin r) ↦ allocStepMeasure μ)
  have hcomp : (fun ω : AllocTraj ↦ (histRestrict t ω, windowDraw r t ω)) =
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : ↥(Finset.range t) ⊕ (Fin r) ↦ BatchStepSpace)) ∘
        (fun ω : AllocTraj ↦ fun x : ↥(Finset.range t) ⊕ (Fin r) ↦ ω (idx x)) := by
    ext ω <;> rfl
  rw [hcomp]
  exact hmp2.comp hmp1

theorem hasLaw_windowDraw (r t : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    HasLaw (windowDraw r t) (batchMeasure r μ) (allocMeasure μ) :=
  (measurePreserving_snd.comp (measurePreserving_histRestrict_prod_windowDraw r t μ)).hasLaw

theorem hasLaw_batchDraw (b k : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    HasLaw (batchDraw b k) (batchMeasure b μ) (allocMeasure μ) :=
  hasLaw_windowDraw b (k * b) μ

private lemma measurableSet_filtration_eq_preimage {t : ℕ} {s : Set AllocTraj}
    (hs : MeasurableSet[allocFiltration t] s) :
    s = histRestrict t ⁻¹' (extendZero t ⁻¹' s) := by
  classical
  ext ω
  simp only [Set.mem_preimage]
  have hconst : (Set.indicator s (fun _ ↦ (1 : ℕ)) : AllocTraj → ℕ) =
      ((Set.indicator s (fun _ ↦ (1 : ℕ))) ∘ extendZero t) ∘ histRestrict t :=
    eq_comp_histRestrict_of_measurable (Measurable.ite hs measurable_const measurable_const)
  have hval := congrFun hconst ω
  simp only [Function.comp_apply] at hval
  by_cases h1 : ω ∈ s <;> by_cases h2 : extendZero t (histRestrict t ω) ∈ s <;>
    simp [Set.indicator, h1, h2] at hval ⊢

theorem indep_windowDraw_filtration (r t : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Indep (MeasurableSpace.comap (windowDraw r t) inferInstance)
      (allocFiltration t) (allocMeasure μ) := by
  rw [Indep_iff]
  rintro S₁ S₂ ⟨U, hU, rfl⟩ hS₂
  have hmp := measurePreserving_histRestrict_prod_windowDraw r t μ
  have hS₂_eq := measurableSet_filtration_eq_preimage hS₂
  have hV : MeasurableSet (extendZero t ⁻¹' S₂) := measurable_extendZero t hS₂
  have hpre_inter : (windowDraw r t ⁻¹' U) ∩ S₂ =
      (fun ω : AllocTraj ↦ (histRestrict t ω, windowDraw r t ω)) ⁻¹'
        ((extendZero t ⁻¹' S₂) ×ˢ U) := by
    conv_lhs => rw [hS₂_eq]
    ext ω
    simp [Set.mem_inter_iff, Set.mem_prod, and_comm]
  have hpre_S₂ : S₂ =
      (fun ω : AllocTraj ↦ (histRestrict t ω, windowDraw r t ω)) ⁻¹'
        ((extendZero t ⁻¹' S₂) ×ˢ Set.univ) := by
    conv_lhs => rw [hS₂_eq]
    ext ω
    simp
  have hpre_U : windowDraw r t ⁻¹' U =
      (fun ω : AllocTraj ↦ (histRestrict t ω, windowDraw r t ω)) ⁻¹' (Set.univ ×ˢ U) := by
    ext ω; simp
  conv_lhs => rw [hpre_inter]
  conv_rhs => rw [hpre_U, hpre_S₂]
  rw [← Measure.map_apply hmp.measurable (hV.prod hU),
    ← Measure.map_apply hmp.measurable (MeasurableSet.univ.prod hU),
    ← Measure.map_apply hmp.measurable (hV.prod MeasurableSet.univ),
    hmp.map_eq, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, one_mul, mul_one, mul_comm]

theorem indep_batchDraw_filtration (b k : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Indep (MeasurableSpace.comap (batchDraw b k) inferInstance)
      (allocFiltration (k * b)) (allocMeasure μ) :=
  indep_windowDraw_filtration b (k * b) μ

private lemma factor_joint_filtration_measurable {t : ℕ} {Y : Type*} [MeasurableSpace Y]
    {F : AllocTraj → Y → ℝ}
    (hF_meas : Measurable[(allocFiltration t).prod inferInstance] (Function.uncurry F))
    (ω : AllocTraj) (z : Y) :
    F ω z = F (extendZero t (histRestrict t ω)) z := by
  let y₀ := F (extendZero t (histRestrict t ω)) z
  let E := (Function.uncurry F) ⁻¹' {y₀}
  have hE : MeasurableSet[(allocFiltration t).prod inferInstance] E :=
    hF_meas (measurableSet_singleton y₀)
  have hprod_eq : ((allocFiltration t).prod (inferInstance : MeasurableSpace Y)) =
      MeasurableSpace.comap (Prod.map (histRestrict t) (id : Y → Y)) inferInstance := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · change (MeasurableSpace.comap (histRestrict t) inferInstance).comap Prod.fst ≤ _
      rw [MeasurableSpace.comap_comp]
      have h1 : histRestrict t ∘ (Prod.fst : AllocTraj × Y → AllocTraj) =
          Prod.fst ∘ Prod.map (histRestrict t) (id : Y → Y) := rfl
      rw [h1, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_fst.comap_le
    · have h2 : (Prod.snd : AllocTraj × Y → Y) =
          Prod.snd ∘ Prod.map (histRestrict t) (id : Y → Y) := rfl
      conv_lhs => rw [h2, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_snd.comap_le
    · have h1_meas :
          Measurable[(allocFiltration t).prod (inferInstance : MeasurableSpace Y), inferInstance]
            (fun p : AllocTraj × Y ↦ histRestrict t p.1) :=
        fun _ hs ↦ (@measurable_fst AllocTraj Y (allocFiltration t) _)
          ((measurable_histRestrict t) hs)
      have hmap_meas :
          Measurable[(allocFiltration t).prod (inferInstance : MeasurableSpace Y), inferInstance]
            (Prod.map (histRestrict t) (id : Y → Y)) :=
        h1_meas.prodMk (@measurable_snd AllocTraj Y (allocFiltration t) _)
      exact hmap_meas.comap_le
  rw [hprod_eq] at hE
  rcases hE with ⟨S, _, hS⟩
  have hS1 : (histRestrict t (extendZero t (histRestrict t ω)), z) ∈ S := by
    change (extendZero t (histRestrict t ω), z) ∈ Prod.map (histRestrict t) id ⁻¹' S
    rw [hS]; rfl
  rw [histRestrict_extendZero] at hS1
  have hS2 : (ω, z) ∈ E := by
    rw [← hS]
    exact hS1
  exact hS2

/-- Fubini disintegration of a jointly measurable function `F ω (windowDraw r t ω)` conditioned on
`allocFiltration t` (Section 3, Section 4, Section 5). -/
theorem condExp_windowDraw_eq_integral {r t : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {F : AllocTraj → (Fin r → BatchStepSpace) → ℝ}
    (hF_meas : Measurable[(allocFiltration t).prod inferInstance] (Function.uncurry F))
    (hF_int : Integrable (fun ω ↦ F ω (windowDraw r t ω)) (allocMeasure μ)) :
    (allocMeasure μ)[fun ω ↦ F ω (windowDraw r t ω) | allocFiltration t] =ᵐ[allocMeasure μ]
      fun ω ↦ ∫ z, F ω z ∂batchMeasure r μ := by
  classical
  let μ_hist := Measure.pi (fun _ : ↥(Finset.range t) ↦ allocStepMeasure μ)
  let F₀ : (↥(Finset.range t) → BatchStepSpace) × (Fin r → BatchStepSpace) → ℝ :=
    fun p ↦ F (extendZero t p.1) p.2
  have hF₀_meas : Measurable F₀ :=
    hF_meas.comp ((measurable_extendZero t).prodMap measurable_id)
  have hmp := measurePreserving_histRestrict_prod_windowDraw r t μ
  have hmp_hist : MeasurePreserving (histRestrict t) (allocMeasure μ) μ_hist :=
    measurePreserving_fst.comp hmp
  have hF₀_int : Integrable F₀ (μ_hist.prod (batchMeasure r μ)) := by
    rw [← hmp.map_eq,
      integrable_map_measure hF₀_meas.aestronglyMeasurable hmp.measurable.aemeasurable]
    have hcomp : F₀ ∘ (fun ω : AllocTraj ↦ (histRestrict t ω, windowDraw r t ω)) =
        fun ω ↦ F ω (windowDraw r t ω) :=
      funext fun ω ↦ (factor_joint_filtration_measurable hF_meas ω (windowDraw r t ω)).symm
    rwa [hcomp]
  let g₀ : (↥(Finset.range t) → BatchStepSpace) → ℝ := fun h ↦ ∫ z, F₀ (h, z) ∂batchMeasure r μ
  have hg₀_sm : StronglyMeasurable g₀ :=
    hF₀_meas.stronglyMeasurable.integral_prod_right'
  have hg_eq : (fun ω ↦ ∫ z, F ω z ∂batchMeasure r μ) = g₀ ∘ histRestrict t := by
    ext ω; simp only [Function.comp_apply, g₀]
    exact integral_congr_ae (Filter.Eventually.of_forall
      fun z ↦ factor_joint_filtration_measurable hF_meas ω z)
  have hg_sm : StronglyMeasurable[allocFiltration t] (fun ω ↦ ∫ z, F ω z ∂batchMeasure r μ) := by
    rw [hg_eq]; exact hg₀_sm.comp_measurable (measurable_histRestrict t)
  have hg_int : Integrable (fun ω ↦ ∫ z, F ω z ∂batchMeasure r μ) (allocMeasure μ) := by
    rw [hg_eq]
    exact hmp_hist.hasLaw.integrable_comp hF₀_int.integral_prod_left
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (allocFiltration.le t) hF_int
    (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_sm.aestronglyMeasurable
  have hs_eq := measurableSet_filtration_eq_preimage hs
  let s₀ := extendZero t ⁻¹' s
  have hs₀ : MeasurableSet s₀ := measurable_extendZero t hs
  have hmem_iff : ∀ ω, ω ∈ s ↔ histRestrict t ω ∈ s₀ := fun ω ↦ by
    conv_lhs => rw [hs_eq]
    rfl
  have lhs_eq : (∫ ω in s, (∫ z, F ω z ∂batchMeasure r μ) ∂allocMeasure μ) =
      ∫ h in s₀, g₀ h ∂μ_hist := by
    have hind_lhs : s.indicator (fun ω ↦ ∫ z, F ω z ∂batchMeasure r μ) =
        (s₀.indicator g₀) ∘ histRestrict t := by
      ext ω
      by_cases h1 : ω ∈ s
      · have h2 : histRestrict t ω ∈ s₀ := (hmem_iff ω).mp h1
        simp only [Function.comp_apply, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        exact congrFun hg_eq ω
      · have h2 : histRestrict t ω ∉ s₀ := mt (hmem_iff ω).mpr h1
        simp [h1, h2]
    rw [← integral_indicator (allocFiltration.le t s hs), hind_lhs,
      hmp_hist.hasLaw.integral_comp (hg₀_sm.indicator hs₀).aestronglyMeasurable,
      integral_indicator hs₀]
  have rhs_eq : (∫ ω in s, F ω (windowDraw r t ω) ∂allocMeasure μ) =
      ∫ h in s₀, g₀ h ∂μ_hist := by
    have hind_rhs : s.indicator (fun ω ↦ F ω (windowDraw r t ω)) =
        ((s₀ ×ˢ Set.univ).indicator F₀) ∘
          (fun ω : AllocTraj ↦ (histRestrict t ω, windowDraw r t ω)) := by
      ext ω
      by_cases h1 : ω ∈ s
      · have h2 : (histRestrict t ω, windowDraw r t ω) ∈ s₀ ×ˢ Set.univ :=
          ⟨(hmem_iff ω).mp h1, trivial⟩
        simp only [Function.comp_apply, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        exact factor_joint_filtration_measurable hF_meas ω (windowDraw r t ω)
      · have h2 : (histRestrict t ω, windowDraw r t ω) ∉ s₀ ×ˢ Set.univ :=
          fun h ↦ h1 ((hmem_iff ω).mpr h.1)
        simp [h1, h2]
    rw [← integral_indicator (allocFiltration.le t s hs), hind_rhs,
      hmp.hasLaw.integral_comp
        (hF₀_meas.stronglyMeasurable.indicator (hs₀.prod MeasurableSet.univ)).aestronglyMeasurable,
      integral_indicator (hs₀.prod MeasurableSet.univ),
      setIntegral_prod F₀ hF₀_int.integrableOn]
    exact setIntegral_congr_fun hs₀ fun h _ ↦ by simp [g₀]
  rw [lhs_eq, rhs_eq]

/-- Fubini disintegration of a jointly measurable function `F ω (batchDraw b k ω)` conditioned on
`allocFiltration (k * b)` (Section 3, Section 4, Section 5). -/
theorem condExp_batch_eq_integral {b k : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {F : AllocTraj → (Fin b → BatchStepSpace) → ℝ}
    (hF_meas : Measurable[(allocFiltration (k * b)).prod inferInstance] (Function.uncurry F))
    (hF_int : Integrable (fun ω ↦ F ω (batchDraw b k ω)) (allocMeasure μ)) :
    (allocMeasure μ)[fun ω ↦ F ω (batchDraw b k ω) | allocFiltration (k * b)] =ᵐ[allocMeasure μ]
      fun ω ↦ ∫ z, F ω z ∂batchMeasure b μ :=
  condExp_windowDraw_eq_integral hF_meas hF_int

/-- Set-integral disintegration over `A ∈ allocFiltration t` for `windowDraw r t`. -/
theorem setIntegral_windowDraw_eq_integral {r t : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {F : AllocTraj → (Fin r → BatchStepSpace) → ℝ}
    (hF_meas : Measurable[(allocFiltration t).prod inferInstance] (Function.uncurry F))
    (hF_int : Integrable (fun ω ↦ F ω (windowDraw r t ω)) (allocMeasure μ))
    {A : Set AllocTraj} (hA : MeasurableSet[allocFiltration t] A) :
    ∫ ω in A, F ω (windowDraw r t ω) ∂allocMeasure μ =
      ∫ ω in A, (∫ z, F ω z ∂batchMeasure r μ) ∂allocMeasure μ := by
  rw [← setIntegral_condExp (allocFiltration.le t) hF_int hA]
  exact setIntegral_congr_ae (allocFiltration.le t A hA)
    ((condExp_windowDraw_eq_integral hF_meas hF_int).mono fun ω hω _ ↦ hω)

/-- Set-integral disintegration over `A ∈ allocFiltration (k * b)` for `batchDraw b k`. -/
theorem setIntegral_batch_eq_integral {b k : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {F : AllocTraj → (Fin b → BatchStepSpace) → ℝ}
    (hF_meas : Measurable[(allocFiltration (k * b)).prod inferInstance] (Function.uncurry F))
    (hF_int : Integrable (fun ω ↦ F ω (batchDraw b k ω)) (allocMeasure μ))
    {A : Set AllocTraj} (hA : MeasurableSet[allocFiltration (k * b)] A) :
    ∫ ω in A, F ω (batchDraw b k ω) ∂allocMeasure μ =
      ∫ ω in A, (∫ z, F ω z ∂batchMeasure b μ) ∂allocMeasure μ :=
  setIntegral_windowDraw_eq_integral hF_meas hF_int hA

/-- Joint integrability criterion for `ω ↦ F ω (windowDraw r t ω)` via Fubini domination. -/
theorem integrable_windowDraw_of_bound {r t : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {F : AllocTraj → (Fin r → BatchStepSpace) → ℝ}
    (hF_meas : Measurable[(allocFiltration t).prod inferInstance] (Function.uncurry F))
    (hF_int_z : ∀ ω, Integrable (fun z ↦ F ω z) (batchMeasure r μ))
    {G : AllocTraj → ℝ} (hG_int : Integrable G (allocMeasure μ))
    (hbound : ∀ ω, (∫ z, |F ω z| ∂batchMeasure r μ) ≤ G ω) :
    Integrable (fun ω ↦ F ω (windowDraw r t ω)) (allocMeasure μ) := by
  let μ_hist := Measure.pi (fun _ : ↥(Finset.range t) ↦ allocStepMeasure μ)
  let F₀ : (↥(Finset.range t) → BatchStepSpace) × (Fin r → BatchStepSpace) → ℝ :=
    fun p ↦ F (extendZero t p.1) p.2
  have hF₀_meas : Measurable F₀ :=
    hF_meas.comp ((measurable_extendZero t).prodMap measurable_id)
  have hmp := measurePreserving_histRestrict_prod_windowDraw r t μ
  have hmp_hist : MeasurePreserving (histRestrict t) (allocMeasure μ) μ_hist :=
    measurePreserving_fst.comp hmp
  let g_abs : AllocTraj → ℝ := fun ω ↦ ∫ z, |F ω z| ∂batchMeasure r μ
  let g_abs₀ : (↥(Finset.range t) → BatchStepSpace) → ℝ :=
    fun h ↦ ∫ z, ‖F₀ (h, z)‖ ∂batchMeasure r μ
  have hg_eq : g_abs = g_abs₀ ∘ histRestrict t := by
    ext ω
    simp only [Function.comp_apply, g_abs, g_abs₀, Real.norm_eq_abs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [F₀]
    rw [factor_joint_filtration_measurable hF_meas ω z]
  have hg_abs_meas : Measurable g_abs := by
    rw [hg_eq]
    exact ((hF₀_meas.norm.stronglyMeasurable.integral_prod_right').measurable.comp
      (measurable_histRestrict t)).mono (allocFiltration.le t) le_rfl
  have hg_abs_int : Integrable g_abs (allocMeasure μ) :=
    hG_int.mono' hg_abs_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun z ↦ abs_nonneg _)]; exact hbound ω)
  have hg_abs₀_int : Integrable g_abs₀ μ_hist := by
    have hg₀_aem : AEStronglyMeasurable g_abs₀ μ_hist :=
      (hF₀_meas.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    rw [← hmp_hist.map_eq] at hg₀_aem ⊢
    rw [integrable_map_measure hg₀_aem hmp_hist.measurable.aemeasurable, ← hg_eq]
    exact hg_abs_int
  have hF₀_int : Integrable F₀ (μ_hist.prod (batchMeasure r μ)) := by
    rw [integrable_prod_iff hF₀_meas.aestronglyMeasurable]
    exact ⟨Filter.Eventually.of_forall fun h ↦ hF_int_z (extendZero t h), hg_abs₀_int⟩
  have hcomp : (fun ω ↦ F ω (windowDraw r t ω)) =
      F₀ ∘ (fun ω : AllocTraj ↦ (histRestrict t ω, windowDraw r t ω)) :=
    funext fun ω ↦ factor_joint_filtration_measurable hF_meas ω (windowDraw r t ω)
  rw [hcomp]
  exact hmp.hasLaw.integrable_comp hF₀_int

/-- Event-probability disintegration over `A ∈ allocFiltration t` for `windowDraw r t`. -/
theorem measureReal_windowDraw_inter_eq_integral {r t : ℕ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ]
    {A : Set AllocTraj} (hA : MeasurableSet[allocFiltration t] A)
    {E : Set (AllocTraj × (Fin r → BatchStepSpace))}
    (hE : MeasurableSet[(allocFiltration t).prod inferInstance] E) :
    (allocMeasure μ).real (A ∩ {ω | (ω, windowDraw r t ω) ∈ E}) =
      ∫ ω in A, (batchMeasure r μ).real {z | (ω, z) ∈ E} ∂allocMeasure μ := by
  classical
  let F : AllocTraj → (Fin r → BatchStepSpace) → ℝ :=
    fun ω z ↦ E.indicator (fun _ ↦ (1 : ℝ)) (ω, z)
  have hF_meas : Measurable[(allocFiltration t).prod inferInstance] (Function.uncurry F) :=
    Measurable.ite hE measurable_const measurable_const
  have hjoint_meas :
      Measurable[inferInstance, (allocFiltration t).prod inferInstance]
        (fun ω : AllocTraj ↦ (ω, windowDraw r t ω)) :=
    (measurable_id.mono le_rfl (allocFiltration.le t)).prodMk (measurable_windowDraw r t)
  have hF_int : Integrable (fun ω ↦ F ω (windowDraw r t ω)) (allocMeasure μ) := by
    refine (integrable_const (1 : ℝ)).mono'
      (hF_meas.comp hjoint_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases hmem : (ω, windowDraw r t ω) ∈ E <;> simp [F, hmem]
  have hset := setIntegral_windowDraw_eq_integral hF_meas hF_int hA
  have hA_meas : MeasurableSet A := allocFiltration.le t A hA
  have hB_meas : MeasurableSet {ω | (ω, windowDraw r t ω) ∈ E} := hjoint_meas hE
  have hlhs : (∫ ω in A, F ω (windowDraw r t ω) ∂allocMeasure μ) =
      (allocMeasure μ).real (A ∩ {ω | (ω, windowDraw r t ω) ∈ E}) := by
    rw [← integral_indicator hA_meas]
    have hind : A.indicator (fun ω ↦ F ω (windowDraw r t ω)) =
        (A ∩ {ω | (ω, windowDraw r t ω) ∈ E}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases h1 : ω ∈ A <;> by_cases h2 : (ω, windowDraw r t ω) ∈ E <;> simp [F, h1, h2]
    rw [hind, integral_indicator (hA_meas.inter hB_meas), setIntegral_const, smul_eq_mul, mul_one]
  have hrhs : (∫ ω in A, (∫ z, F ω z ∂batchMeasure r μ) ∂allocMeasure μ) =
      ∫ ω in A, (batchMeasure r μ).real {z | (ω, z) ∈ E} ∂allocMeasure μ := by
    refine setIntegral_congr_fun hA_meas fun ω _ ↦ ?_
    have hslice : Measurable[inferInstance, (allocFiltration t).prod inferInstance]
        (fun z : Fin r → BatchStepSpace ↦ (ω, z)) :=
      (@measurable_const AllocTraj (Fin r → BatchStepSpace) (allocFiltration t) _ ω).prodMk
        measurable_id
    have hEω : MeasurableSet {z | (ω, z) ∈ E} := hslice hE
    have h1 : (fun z ↦ F ω z) = {z | (ω, z) ∈ E}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext z
      by_cases hz : (ω, z) ∈ E <;> simp [F, hz]
    rw [h1, integral_indicator hEω, setIntegral_const, smul_eq_mul, mul_one]
  rw [← hlhs, hset, hrhs]

/-- Event-probability disintegration over `A ∈ allocFiltration (k * b)` for `batchDraw b k`. -/
theorem measureReal_batch_inter_eq_integral {b k : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {A : Set AllocTraj} (hA : MeasurableSet[allocFiltration (k * b)] A)
    {E : Set (AllocTraj × (Fin b → BatchStepSpace))}
    (hE : MeasurableSet[(allocFiltration (k * b)).prod inferInstance] E) :
    (allocMeasure μ).real (A ∩ {ω | (ω, batchDraw b k ω) ∈ E}) =
      ∫ ω in A, (batchMeasure b μ).real {z | (ω, z) ∈ E} ∂allocMeasure μ :=
  measureReal_windowDraw_inter_eq_integral hA hE

/-- Upper bound on `(allocMeasure μ).real (A ∩ {ω | (ω, windowDraw r t ω) ∈ E})` from a
pointwise upper bound on `(batchMeasure r μ).real {z | (ω, z) ∈ E}` for `ω ∈ A`. -/
theorem measureReal_windowDraw_inter_le_mul {r t : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {A : Set AllocTraj} (hA : MeasurableSet[allocFiltration t] A)
    {E : Set (AllocTraj × (Fin r → BatchStepSpace))}
    (hE : MeasurableSet[(allocFiltration t).prod inferInstance] E)
    {α : ℝ} (hbound : ∀ ω ∈ A, (batchMeasure r μ).real {z | (ω, z) ∈ E} ≤ α) :
    (allocMeasure μ).real (A ∩ {ω | (ω, windowDraw r t ω) ∈ E}) ≤
      α * (allocMeasure μ).real A := by
  classical
  rw [measureReal_windowDraw_inter_eq_integral hA hE]
  have hA_meas : MeasurableSet A := allocFiltration.le t A hA
  have hint1 :
      IntegrableOn (fun ω ↦ (batchMeasure r μ).real {z | (ω, z) ∈ E}) A (allocMeasure μ) := by
    refine Integrable.integrableOn ((integrable_const (1 : ℝ)).mono' ?_
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one))
    let F : AllocTraj → (Fin r → BatchStepSpace) → ℝ :=
      fun ω z ↦ E.indicator (fun _ ↦ (1 : ℝ)) (ω, z)
    have hF_meas : Measurable[(allocFiltration t).prod inferInstance] (Function.uncurry F) :=
      Measurable.ite hE measurable_const measurable_const
    let F₀ : (↥(Finset.range t) → BatchStepSpace) × (Fin r → BatchStepSpace) → ℝ :=
      fun p ↦ F (extendZero t p.1) p.2
    have hF₀_meas : Measurable F₀ :=
      hF_meas.comp ((measurable_extendZero t).prodMap measurable_id)
    have heq : (fun ω ↦ (batchMeasure r μ).real {z | (ω, z) ∈ E}) =
        (fun h ↦ ∫ z, F₀ (h, z) ∂batchMeasure r μ) ∘ histRestrict t := by
      ext ω; simp only [Function.comp_apply, F₀]
      have hslice : Measurable[inferInstance, (allocFiltration t).prod inferInstance]
          (fun z : Fin r → BatchStepSpace ↦ (ω, z)) :=
        (@measurable_const AllocTraj (Fin r → BatchStepSpace) (allocFiltration t) _ ω).prodMk
          measurable_id
      have hEω : MeasurableSet {z | (ω, z) ∈ E} := hslice hE
      have h1 : (fun z ↦ F (extendZero t (histRestrict t ω)) z) =
          {z | (ω, z) ∈ E}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext z
        rw [← factor_joint_filtration_measurable hF_meas ω z]
        by_cases hz : (ω, z) ∈ E <;> simp [F, hz]
      rw [h1, integral_indicator hEω, setIntegral_const, smul_eq_mul, mul_one]
    rw [heq]
    exact ((hF₀_meas.stronglyMeasurable.integral_prod_right'.comp_measurable
      (measurable_histRestrict t)).mono (allocFiltration.le t)).aestronglyMeasurable
  calc
    ∫ ω in A, (batchMeasure r μ).real {z | (ω, z) ∈ E} ∂allocMeasure μ
      ≤ ∫ _ in A, α ∂allocMeasure μ :=
        setIntegral_mono_on hint1 (integrableOn_const (hs := measure_ne_top _ _)) hA_meas hbound
    _ = α * (allocMeasure μ).real A := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- Upper bound on `(allocMeasure μ).real (A ∩ {ω | (ω, batchDraw b k ω) ∈ E})` from a
pointwise upper bound on `(batchMeasure b μ).real {z | (ω, z) ∈ E}` for `ω ∈ A`. -/
theorem measureReal_batch_inter_le_mul {b k : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {A : Set AllocTraj} (hA : MeasurableSet[allocFiltration (k * b)] A)
    {E : Set (AllocTraj × (Fin b → BatchStepSpace))}
    (hE : MeasurableSet[(allocFiltration (k * b)).prod inferInstance] E)
    {α : ℝ} (hbound : ∀ ω ∈ A, (batchMeasure b μ).real {z | (ω, z) ∈ E} ≤ α) :
    (allocMeasure μ).real (A ∩ {ω | (ω, batchDraw b k ω) ∈ E}) ≤
      α * (allocMeasure μ).real A :=
  measureReal_windowDraw_inter_le_mul hA hE hbound

/-- Lower bound on `(allocMeasure μ).real (A ∩ {ω | (ω, batchDraw b k ω) ∈ E})` from a
pointwise lower bound on `(batchMeasure b μ).real {z | (ω, z) ∈ E}` for `ω ∈ A`
(used in Theorem 5.2). -/
theorem le_measureReal_batch_inter {b k : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {A : Set AllocTraj} (hA : MeasurableSet[allocFiltration (k * b)] A)
    {E : Set (AllocTraj × (Fin b → BatchStepSpace))}
    (hE : MeasurableSet[(allocFiltration (k * b)).prod inferInstance] E)
    {α : ℝ} (hbound : ∀ ω ∈ A, α ≤ (batchMeasure b μ).real {z | (ω, z) ∈ E}) :
    α * (allocMeasure μ).real A ≤
      (allocMeasure μ).real (A ∩ {ω | (ω, batchDraw b k ω) ∈ E}) := by
  have hle := measureReal_batch_inter_le_mul (μ := μ) (b := b) (k := k) hA hE.compl (α := 1 - α)
    fun ω hω ↦ by
      have hslice : Measurable[inferInstance, (allocFiltration (k * b)).prod inferInstance]
          (fun z : Fin b → BatchStepSpace ↦ (ω, z)) :=
        (@measurable_const AllocTraj (Fin b → BatchStepSpace) (allocFiltration (k * b)) _
          ω).prodMk measurable_id
      have hEω : MeasurableSet {z | (ω, z) ∈ E} := hslice hE
      have hset_eq : {z | (ω, z) ∈ Eᶜ} = {z | (ω, z) ∈ E}ᶜ := rfl
      rw [hset_eq, probReal_compl_eq_one_sub hEω]
      linarith [hbound ω hω]
  have hA_meas : MeasurableSet A := allocFiltration.le (k * b) A hA
  have hB_meas : MeasurableSet {ω | (ω, batchDraw b k ω) ∈ E} :=
    ((measurable_id.mono le_rfl (allocFiltration.le (k * b))).prodMk (measurable_batchDraw b k)) hE
  have hunion : A = (A ∩ {ω | (ω, batchDraw b k ω) ∈ E}) ∪
      (A ∩ {ω | (ω, batchDraw b k ω) ∈ Eᶜ}) := by
    ext ω; simp [Set.mem_inter_iff, Set.mem_compl_iff]; tauto
  have hdisj : Disjoint (A ∩ {ω | (ω, batchDraw b k ω) ∈ E})
      (A ∩ {ω | (ω, batchDraw b k ω) ∈ Eᶜ}) := by
    rw [Set.disjoint_left]; intro ω h1 h2; exact h2.2 h1.2
  have hadd : (allocMeasure μ).real A =
      (allocMeasure μ).real (A ∩ {ω | (ω, batchDraw b k ω) ∈ E}) +
        (allocMeasure μ).real (A ∩ {ω | (ω, batchDraw b k ω) ∈ Eᶜ}) := by
    conv_lhs => rw [hunion]
    exact measureReal_union hdisj (hA_meas.inter hB_meas.compl)
  linarith

/-- Conditional probability lower bound for a batch event `E` given `allocFiltration (k * b)`
(Section 5, Theorem 5.2, line 1172). -/
theorem le_condExp_indicator_batch {b k : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {E : Set (AllocTraj × (Fin b → BatchStepSpace))}
    (hE : MeasurableSet[(allocFiltration (k * b)).prod inferInstance] E)
    {α : ℝ} (hbound : ∀ ω, α ≤ (batchMeasure b μ).real {z | (ω, z) ∈ E}) :
    ∀ᵐ ω ∂allocMeasure μ,
      α ≤ (allocMeasure μ)[{ω' | (ω', batchDraw b k ω') ∈ E}.indicator (fun _ ↦ (1 : ℝ)) |
        allocFiltration (k * b)] ω := by
  classical
  let F : AllocTraj → (Fin b → BatchStepSpace) → ℝ :=
    fun ω z ↦ E.indicator (fun _ ↦ (1 : ℝ)) (ω, z)
  have hF_meas : Measurable[(allocFiltration (k * b)).prod inferInstance] (Function.uncurry F) :=
    Measurable.ite hE measurable_const measurable_const
  have hjoint_meas :
      Measurable[inferInstance, (allocFiltration (k * b)).prod inferInstance]
        (fun ω : AllocTraj ↦ (ω, batchDraw b k ω)) :=
    (measurable_id.mono le_rfl (allocFiltration.le (k * b))).prodMk (measurable_batchDraw b k)
  have hF_int : Integrable (fun ω ↦ F ω (batchDraw b k ω)) (allocMeasure μ) := by
    refine (integrable_const (1 : ℝ)).mono'
      (hF_meas.comp hjoint_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases hmem : (ω, batchDraw b k ω) ∈ E <;> simp [F, hmem]
  have hce := condExp_batch_eq_integral hF_meas hF_int
  refine hce.mono fun ω hω ↦ ?_
  dsimp only at hω
  have hind_eq : {ω' | (ω', batchDraw b k ω') ∈ E}.indicator (fun _ ↦ (1 : ℝ)) =
      fun ω' ↦ F ω' (batchDraw b k ω') := by
    ext ω'
    by_cases hmem : (ω', batchDraw b k ω') ∈ E <;> simp [F, hmem]
  rw [hind_eq, hω]
  have hslice : Measurable[inferInstance, (allocFiltration (k * b)).prod inferInstance]
      (fun z : Fin b → BatchStepSpace ↦ (ω, z)) :=
    (@measurable_const AllocTraj (Fin b → BatchStepSpace) (allocFiltration (k * b)) _ ω).prodMk
      measurable_id
  have hEω : MeasurableSet {z | (ω, z) ∈ E} := hslice hE
  have h1 : (fun z ↦ F ω z) = {z | (ω, z) ∈ E}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext z
    by_cases hz : (ω, z) ∈ E <;> simp [F, hz]
  rw [h1, integral_indicator hEω, setIntegral_const, smul_eq_mul, mul_one]
  exact hbound ω

/-! ### 3. Exact Single-Batch Exponential Moment Formula and Load Integrability -/

/-- Exact single-batch exponential moment identity for bin `i` after `r ≤ b` balls under
`batchMeasure b μ` (Section 3, equations (4) and (9); Section 4.1; Section 4.2, line 1058). -/
theorem integral_batch_exp_bin_update {n b : ℕ} (hn : 0 < n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (y : Fin n → ℝ) {p : Fin n → ℝ} (hp : IsProbVec p)
    {r : ℕ} (hr : r ≤ b) (θ : ℝ) (i : Fin n)
    (hint_pos : Integrable (fun w : ℝ ↦ Real.exp (θ * (1 - 1 / (n : ℝ)) * w)) μ)
    (hint_neg : Integrable (fun w : ℝ ↦ Real.exp (-θ / (n : ℝ) * w)) μ) :
    Integrable
      (fun z : Fin b → BatchStepSpace ↦
        Real.exp (θ * batchRawUpdate y
          (fun j : Fin b ↦ sampleBin hn p (z j).1) (fun j : Fin b ↦ (z j).2) r i))
      (batchMeasure b μ) ∧
    (∫ z : Fin b → BatchStepSpace,
      Real.exp (θ * batchRawUpdate y
        (fun j : Fin b ↦ sampleBin hn p (z j).1) (fun j : Fin b ↦ (z j).2) r i)
      ∂batchMeasure b μ) =
      Real.exp (θ * y i) *
        (p i * (∫ w : ℝ, Real.exp (θ * (1 - 1 / (n : ℝ)) * w) ∂μ) +
          (1 - p i) * (∫ w : ℝ, Real.exp (-θ / (n : ℝ) * w) ∂μ)) ^ r := by
  let M_pos := ∫ w : ℝ, Real.exp (θ * (1 - 1 / (n : ℝ)) * w) ∂μ
  let M_neg := ∫ w : ℝ, Real.exp (-θ / (n : ℝ) * w) ∂μ
  let g : Fin b → BatchStepSpace → ℝ := fun j x ↦
    if j.val < r then
      Real.exp (θ * ((if sampleBin hn p x.1 = i then x.2 else 0) - x.2 / (n : ℝ)))
    else 1
  have hdecomp : ∀ z : Fin b → BatchStepSpace,
      Real.exp (θ * batchRawUpdate y
        (fun j : Fin b ↦ sampleBin hn p (z j).1) (fun j : Fin b ↦ (z j).2) r i) =
      Real.exp (θ * y i) * ∏ j : Fin b, g j (z j) := by
    intro z
    rw [batchRawUpdate_apply, mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum,
      ← Finset.prod_filter]
  have hm_hit : MeasurableSet {u : ℝ | sampleBin hn p u = i} :=
    (measurable_sampleBin hn p) (measurableSet_singleton i)
  have hg_split : ∀ (j : Fin b) (hj : j.val < r) (x : BatchStepSpace),
      g j x =
        {u : ℝ | sampleBin hn p u = i}.indicator (fun _ ↦ (1 : ℝ)) x.1 *
          Real.exp (θ * (1 - 1 / (n : ℝ)) * x.2) +
        {u : ℝ | sampleBin hn p u = i}ᶜ.indicator (fun _ ↦ (1 : ℝ)) x.1 *
          Real.exp (-θ / (n : ℝ) * x.2) := by
    intro j hj x
    by_cases hbin : sampleBin hn p x.1 = i
    · have hmem : x.1 ∈ {u : ℝ | sampleBin hn p u = i} := hbin
      have hnot : x.1 ∉ ({u : ℝ | sampleBin hn p u = i})ᶜ := fun hc ↦ hc hmem
      rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot]
      simp only [g, hj, hbin, ↓reduceIte, one_mul, zero_mul, add_zero]
      congr 1; ring
    · have hnot : x.1 ∉ {u : ℝ | sampleBin hn p u = i} := hbin
      have hmem : x.1 ∈ ({u : ℝ | sampleBin hn p u = i})ᶜ := hbin
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem]
      simp only [g, hj, hbin, ↓reduceIte, zero_mul, one_mul, zero_add]
      congr 1; ring
  have hg_int : ∀ j : Fin b, Integrable (g j) (allocStepMeasure μ) := by
    intro j
    by_cases hj : j.val < r
    · rw [funext (hg_split j hj), allocStepMeasure_def]
      have hi1 : Integrable ({u : ℝ | sampleBin hn p u = i}.indicator (fun _ ↦ (1 : ℝ)))
          (TauCeti.Probability.uniformMeasure 0 1) :=
        (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator hm_hit
      have hi2 : Integrable ({u : ℝ | sampleBin hn p u = i}ᶜ.indicator (fun _ ↦ (1 : ℝ)))
          (TauCeti.Probability.uniformMeasure 0 1) :=
        (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator hm_hit.compl
      exact (hi1.mul_prod hint_pos).add (hi2.mul_prod hint_neg)
    · have h_eq : g j = fun _ ↦ (1 : ℝ) := funext fun x ↦ by simp [g, hj]
      rw [h_eq]; exact integrable_const (1 : ℝ)
  have hg_integral : ∀ j : Fin b,
      (∫ x, g j x ∂allocStepMeasure μ) =
        if j.val < r then p i * M_pos + (1 - p i) * M_neg else 1 := by
    intro j
    by_cases hj : j.val < r
    · simp only [hj, ↓reduceIte]
      rw [funext (hg_split j hj), allocStepMeasure_def]
      have hi1 : Integrable ({u : ℝ | sampleBin hn p u = i}.indicator (fun _ ↦ (1 : ℝ)))
          (TauCeti.Probability.uniformMeasure 0 1) :=
        (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator hm_hit
      have hi2 : Integrable ({u : ℝ | sampleBin hn p u = i}ᶜ.indicator (fun _ ↦ (1 : ℝ)))
          (TauCeti.Probability.uniformMeasure 0 1) :=
        (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator hm_hit.compl
      rw [integral_add (hi1.mul_prod hint_pos) (hi2.mul_prod hint_neg),
        integral_prod_mul (f := {u : ℝ | sampleBin hn p u = i}.indicator (fun _ ↦ (1 : ℝ)))
          (g := fun w : ℝ ↦ Real.exp (θ * (1 - 1 / (n : ℝ)) * w)),
        integral_prod_mul (f := {u : ℝ | sampleBin hn p u = i}ᶜ.indicator (fun _ ↦ (1 : ℝ)))
          (g := fun w : ℝ ↦ Real.exp (-θ / (n : ℝ) * w)),
        integral_indicator hm_hit, integral_indicator hm_hit.compl,
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        uniformMeasure_real_sampleBin_eq hn hp i, probReal_compl_eq_one_sub hm_hit,
        uniformMeasure_real_sampleBin_eq hn hp i]
    · simp only [hj, ↓reduceIte]
      have h_eq : g j = fun _ ↦ (1 : ℝ) := funext fun x ↦ by simp [g, hj]
      rw [h_eq, integral_const, probReal_univ, one_smul]
  have hprod_int : Integrable (fun z : Fin b → BatchStepSpace ↦ ∏ j : Fin b, g j (z j))
      (batchMeasure b μ) := by
    rw [batchMeasure_def]; exact Integrable.fintype_prod hg_int
  have hprod_eval : (∫ z : Fin b → BatchStepSpace, ∏ j : Fin b, g j (z j) ∂batchMeasure b μ) =
      (p i * M_pos + (1 - p i) * M_neg) ^ r := by
    rw [batchMeasure_def, integral_fintype_prod_eq_prod]
    simp_rw [hg_integral]
    rw [← Finset.prod_filter, Finset.prod_const]
    have hcard : (Finset.univ.filter (fun j : Fin b ↦ j.val < r)).card = r := by
      have hmap : Finset.map ⟨Fin.val, Fin.val_injective⟩
          (Finset.univ.filter (fun j : Fin b ↦ j.val < r)) = Finset.range r := by
        ext m
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Finset.mem_range]
        exact ⟨fun ⟨j, hj, h⟩ ↦ h ▸ hj, fun hm ↦ ⟨⟨m, lt_of_lt_of_le hm hr⟩, hm, rfl⟩⟩
      rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, Finset.card_range]
    rw [hcard]
  rw [funext hdecomp]
  refine ⟨hprod_int.const_mul _, ?_⟩
  rw [integral_const_mul, hprod_eval]

private lemma integrable_exp_mul_batchRawUpdate_of_integrable {n b : ℕ} (hn : 0 < n)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {policy : ℕ → AllocTraj → Fin n → ℝ}
    (hpol : IsAdaptiveBatchPolicy b policy) (θ : ℝ)
    (hint_pos : Integrable (fun w : ℝ ↦ Real.exp (θ * (1 - 1 / (n : ℝ)) * w)) μ)
    (hint_neg : Integrable (fun w : ℝ ↦ Real.exp (-θ / (n : ℝ) * w)) μ)
    (k : ℕ) {r : ℕ} (hr : r ≤ b)
    (hk : ∀ j : Fin n, Integrable (fun ω ↦ Real.exp (θ * batchSortedLoad hn b policy k ω j))
      (allocMeasure μ)) :
    Integrable
      (fun ω ↦ ∑ j : Fin n, Real.exp (θ * batchRawUpdate (batchSortedLoad hn b policy k ω)
        (fun l : Fin b ↦ sampleBin hn (policy k ω) (batchDraw b k ω l).1)
        (fun l : Fin b ↦ (batchDraw b k ω l).2) r j))
      (allocMeasure μ) := by
  let M_pos := ∫ w : ℝ, Real.exp (θ * (1 - 1 / (n : ℝ)) * w) ∂μ
  let M_neg := ∫ w : ℝ, Real.exp (-θ / (n : ℝ) * w) ∂μ
  have hM_pos_nonneg : 0 ≤ M_pos := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hM_neg_nonneg : 0 ≤ M_neg := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  let M := max M_pos M_neg
  let mF :=
    (allocFiltration (k * b)).prod (inferInstance : MeasurableSpace (Fin b → BatchStepSpace))
  let F : AllocTraj → (Fin b → BatchStepSpace) → ℝ := fun ω z ↦
    ∑ j : Fin n, Real.exp (θ * batchRawUpdate (batchSortedLoad hn b policy k ω)
      (fun l : Fin b ↦ sampleBin hn (policy k ω) (z l).1) (fun l : Fin b ↦ (z l).2) r j)
  have hfst : Measurable[mF, allocFiltration (k * b)]
      (Prod.fst : AllocTraj × (Fin b → BatchStepSpace) → AllocTraj) :=
    @measurable_fst _ _ (allocFiltration (k * b)) _
  have hsnd : Measurable[mF, inferInstance]
      (Prod.snd : AllocTraj × (Fin b → BatchStepSpace) → Fin b → BatchStepSpace) :=
    @measurable_snd _ _ (allocFiltration (k * b)) _
  have hF_meas : Measurable[mF] (Function.uncurry F) := by
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    have hY_base : Measurable[allocFiltration (k * b)]
        (fun ω ↦ batchSortedLoad hn b policy k ω j) :=
      measurable_comp_of (measurable_pi_apply j) (measurable_batchSortedLoad hn b hpol.1 k)
    have hY : Measurable[mF]
        (fun p : AllocTraj × (Fin b → BatchStepSpace) ↦ batchSortedLoad hn b policy k p.1 j) :=
      fun _ hs ↦ hfst (hY_base hs)
    have hP : Measurable[mF]
        (fun p : AllocTraj × (Fin b → BatchStepSpace) ↦ policy k p.1) :=
      fun _ hs ↦ hfst ((hpol.1 k) hs)
    have hsum_meas : Measurable[mF]
        (fun p : AllocTraj × (Fin b → BatchStepSpace) ↦
          ∑ l ∈ Finset.univ.filter (fun l : Fin b ↦ l.val < r),
            ((if sampleBin hn (policy k p.1) (p.2 l).1 = j then (p.2 l).2 else 0) -
              (p.2 l).2 / (n : ℝ))) := by
      refine Finset.measurable_sum _ fun l _ ↦ ?_
      have hpl : Measurable[mF] (fun p : AllocTraj × (Fin b → BatchStepSpace) ↦ p.2 l) :=
        measurable_comp_of (measurable_pi_apply l) hsnd
      have hu : Measurable[mF] (fun p : AllocTraj × (Fin b → BatchStepSpace) ↦ (p.2 l).1) :=
        measurable_comp_of measurable_fst hpl
      have hw : Measurable[mF] (fun p : AllocTraj × (Fin b → BatchStepSpace) ↦ (p.2 l).2) :=
        measurable_comp_of measurable_snd hpl
      have hbin : Measurable[mF]
          (fun p : AllocTraj × (Fin b → BatchStepSpace) ↦ sampleBin hn (policy k p.1) (p.2 l).1) :=
        measurable_comp_of (measurable_uncurry_sampleBin hn) (hP.prodMk hu)
      exact (Measurable.ite (hbin (measurableSet_singleton j)) hw measurable_const).sub
        (hw.div_const _)
    have hraw_eq : (fun p : AllocTraj × (Fin b → BatchStepSpace) ↦
        batchRawUpdate (batchSortedLoad hn b policy k p.1)
          (fun l : Fin b ↦ sampleBin hn (policy k p.1) (p.2 l).1) (fun l : Fin b ↦ (p.2 l).2) r j) =
        fun p ↦ batchSortedLoad hn b policy k p.1 j +
          ∑ l ∈ Finset.univ.filter (fun l : Fin b ↦ l.val < r),
            ((if sampleBin hn (policy k p.1) (p.2 l).1 = j then (p.2 l).2 else 0) -
              (p.2 l).2 / (n : ℝ)) := by
      ext p; simp [batchRawUpdate_apply]
    have harg : Measurable[mF]
        (fun p : AllocTraj × (Fin b → BatchStepSpace) ↦
          θ * batchRawUpdate (batchSortedLoad hn b policy k p.1)
            (fun l : Fin b ↦ sampleBin hn (policy k p.1) (p.2 l).1)
            (fun l : Fin b ↦ (p.2 l).2) r j) := by
      change Measurable[mF] (fun p ↦ θ * (fun p' ↦ batchRawUpdate
        (batchSortedLoad hn b policy k p'.1)
        (fun l : Fin b ↦ sampleBin hn (policy k p'.1) (p'.2 l).1)
        (fun l : Fin b ↦ (p'.2 l).2) r j) p)
      rw [hraw_eq]
      exact measurable_const.mul (hY.add hsum_meas)
    exact measurable_comp_fun Real.measurable_exp harg
  have hF_int_z : ∀ ω, Integrable (fun z ↦ F ω z) (batchMeasure b μ) := fun ω ↦
    integrable_finsetSum _ fun j _ ↦
      (integral_batch_exp_bin_update hn (batchSortedLoad hn b policy k ω) (hpol.2 k ω) hr
        θ j hint_pos hint_neg).1
  let G : AllocTraj → ℝ := fun ω ↦
    M ^ r * ∑ j : Fin n, Real.exp (θ * batchSortedLoad hn b policy k ω j)
  have hG_int : Integrable G (allocMeasure μ) :=
    (integrable_finsetSum _ fun j _ ↦ hk j).const_mul _
  have hbound : ∀ ω, (∫ z, |F ω z| ∂batchMeasure b μ) ≤ G ω := by
    intro ω
    have habs_eq : (fun z ↦ |F ω z|) = F ω :=
      funext fun _ ↦ abs_of_pos
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
    rw [habs_eq, integral_finsetSum _ fun j _ ↦
      (integral_batch_exp_bin_update hn (batchSortedLoad hn b policy k ω) (hpol.2 k ω) hr
        θ j hint_pos hint_neg).1]
    simp_rw [(integral_batch_exp_bin_update hn (batchSortedLoad hn b policy k ω) (hpol.2 k ω)
      hr θ _ hint_pos hint_neg).2]
    calc
      ∑ j : Fin n, Real.exp (θ * batchSortedLoad hn b policy k ω j) *
          (policy k ω j * M_pos + (1 - policy k ω j) * M_neg) ^ r
        ≤ ∑ j : Fin n, Real.exp (θ * batchSortedLoad hn b policy k ω j) * M ^ r := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hconv : policy k ω j * M_pos + (1 - policy k ω j) * M_neg ≤ M := by
            have hp0 := (hpol.2 k ω).nonneg j
            have hp1 := (hpol.2 k ω).le_one j
            linarith [mul_le_mul_of_nonneg_left (le_max_left M_pos M_neg) hp0,
              mul_le_mul_of_nonneg_left (le_max_right M_pos M_neg)
                (by linarith : 0 ≤ 1 - policy k ω j)]
          have hbase_nonneg : 0 ≤ policy k ω j * M_pos + (1 - policy k ω j) * M_neg :=
            add_nonneg (mul_nonneg ((hpol.2 k ω).nonneg j) hM_pos_nonneg)
              (mul_nonneg (by linarith [(hpol.2 k ω).le_one j]) hM_neg_nonneg)
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hbase_nonneg hconv r) (Real.exp_pos _).le
      _ = G ω := by simp only [G, ← Finset.sum_mul, mul_comm]
  exact integrable_windowDraw_of_bound hF_meas hF_int_z hG_int hbound

/-- Exponential integrability of `batchSortedLoad` at every batch `k` and every bin `i` whenever
ball weights have finite exponential moments at `θ * (1 - 1 / n)` and `-θ / n`. -/
theorem integrable_exp_mul_batchSortedLoad {n b : ℕ} (hn : 0 < n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {policy : ℕ → AllocTraj → Fin n → ℝ}
    (hpol : IsAdaptiveBatchPolicy b policy) (θ : ℝ)
    (hint_pos : Integrable (fun w : ℝ ↦ Real.exp (θ * (1 - 1 / (n : ℝ)) * w)) μ)
    (hint_neg : Integrable (fun w : ℝ ↦ Real.exp (-θ / (n : ℝ) * w)) μ) (k : ℕ) :
    ∀ i : Fin n, Integrable (fun ω ↦ Real.exp (θ * batchSortedLoad hn b policy k ω i))
      (allocMeasure μ) := by
  induction k with
  | zero =>
    intro i
    simp [batchSortedLoad_zero]
  | succ k ih =>
    have hsum_int := integrable_exp_mul_batchRawUpdate_of_integrable hn hpol θ hint_pos hint_neg k
      le_rfl ih
    intro i
    have hi_filt : Measurable[allocFiltration ((k + 1) * b)]
        (fun ω ↦ Real.exp (θ * batchSortedLoad hn b policy (k + 1) ω i)) :=
      measurable_comp_fun Real.measurable_exp (measurable_const.mul
        (measurable_comp_of (measurable_pi_apply i)
          (measurable_batchSortedLoad hn b hpol.1 (k + 1))))
    have hi_meas : Measurable (fun ω ↦ Real.exp (θ * batchSortedLoad hn b policy (k + 1) ω i)) :=
      hi_filt.mono (allocFiltration.le ((k + 1) * b)) le_rfl
    refine hsum_int.mono' hi_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, batchSortedLoad_succ, batchSortedUpdate_apply,
      sortDesc_apply]
    exact Finset.single_le_sum
      (f := fun j : Fin n ↦ Real.exp (θ * batchRawUpdate (batchSortedLoad hn b policy k ω)
        (fun l : Fin b ↦ sampleBin hn (policy k ω) (batchDraw b k ω l).1)
        (fun l : Fin b ↦ (batchDraw b k ω l).2) b j))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ _)

/-- Exponential integrability of `stepSortedLoad` at every step `t` and every bin `i`. -/
theorem integrable_exp_mul_stepSortedLoad {n b : ℕ} (hn : 0 < n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {policy : ℕ → AllocTraj → Fin n → ℝ}
    (hpol : IsAdaptiveBatchPolicy b policy) (θ : ℝ)
    (hint_pos : Integrable (fun w : ℝ ↦ Real.exp (θ * (1 - 1 / (n : ℝ)) * w)) μ)
    (hint_neg : Integrable (fun w : ℝ ↦ Real.exp (-θ / (n : ℝ) * w)) μ) (t : ℕ) :
    ∀ i : Fin n, Integrable (fun ω ↦ Real.exp (θ * stepSortedLoad hn b policy t ω i))
      (allocMeasure μ) := by
  by_cases hb : b = 0
  · subst hb; intro i
    simp [stepSortedLoad_def, stepRawLoad_def]
  · have hr_le : t % b ≤ b := (Nat.mod_lt t (Nat.pos_of_ne_zero hb)).le
    have hsum_int := integrable_exp_mul_batchRawUpdate_of_integrable hn hpol θ hint_pos hint_neg
      (t / b) hr_le (integrable_exp_mul_batchSortedLoad hn hpol θ hint_pos hint_neg (t / b))
    intro i
    have hi_filt : Measurable[allocFiltration t]
        (fun ω ↦ Real.exp (θ * stepSortedLoad hn b policy t ω i)) :=
      measurable_comp_fun Real.measurable_exp (measurable_const.mul
        (measurable_comp_of (measurable_pi_apply i)
          (measurable_stepSortedLoad hn b hpol.1 t)))
    have hi_meas : Measurable (fun ω ↦ Real.exp (θ * stepSortedLoad hn b policy t ω i)) :=
      hi_filt.mono (allocFiltration.le t) le_rfl
    refine hsum_int.mono' hi_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, stepSortedLoad_def, sortDesc_apply,
      stepRawLoad_def]
    exact Finset.single_le_sum
      (f := fun j : Fin n ↦ Real.exp (θ * batchRawUpdate (batchSortedLoad hn b policy (t / b) ω)
        (fun l : Fin b ↦ sampleBin hn (policy (t / b) ω) (batchDraw b (t / b) ω l).1)
        (fun l : Fin b ↦ (batchDraw b (t / b) ω l).2) (t % b) j))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ _)

end Papers.arxiv_2302_04399
