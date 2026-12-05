module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio D Palomo, Jamol Pender, "Overlap
   Times in the $GI^B/GI/\infty$ Queue", arXiv:2302.07410, https://arxiv.org/abs/2302.07410v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_07410/README.md.
-/

public import Papers.arxiv_2302_07410.Defs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Canonical Queue Witnesses (`arXiv:2302.07410v1`)

This module establishes general product-space inhabitation theorems for the queue specifications
`IsGIBInfQueue`, `IsGIInfQueue`, and `IsSharedBatchGIInfQueue`, together with concrete
non-degenerate witnesses featuring exponential inter-arrival and service laws and deterministic or
two-point batch sizes, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2302_07410.expMeasure_Iio_zero`,
  `Papers.arxiv_2302_07410.isProbabilityMeasure_twoPointBatch`,
  `Papers.arxiv_2302_07410.integral_twoPointBatch`: shared exponential and two-point batch
  measure lemmas.
- `Papers.arxiv_2302_07410.exists_isGIBInfQueue`,
  `Papers.arxiv_2302_07410.exists_isGIInfQueue`,
  `Papers.arxiv_2302_07410.exists_isSharedBatchGIInfQueue`: general product-space inhabitation
  theorems for arbitrary nonnegative inter-arrival and service laws and positive integer batch-size
  laws.
- `Papers.arxiv_2302_07410.exists_isGIBInfQueue_mmInf`,
  `Papers.arxiv_2302_07410.exists_isGIBInfQueue_randomBatch`,
  `Papers.arxiv_2302_07410.exists_isSharedBatchGIInfQueue_randomBatch`,
  `Papers.arxiv_2302_07410.exists_isGIInfQueue_mmInf`: concrete non-degenerate queue witnesses.

## Source correspondence

Inhabitation and non-degenerate witnesses for the probabilistic models of Sections
, , and  of
`main.tex` (`arXiv:2302.07410v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_07410

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal

section Helpers

private lemma map_max_zero_eq_self {μ : Measure ℝ} (h0 : μ (Set.Iio 0) = 0) :
    μ.map (fun x : ℝ ↦ max x 0) = μ := by
  have hae : (fun x : ℝ ↦ max x 0) =ᵐ[μ] id := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {x : ℝ | ¬ max x 0 = id x} ⊆ Set.Iio 0 := fun x hx ↦ by
      by_contra hlt
      exact hx (max_eq_left (not_lt.mp hlt))
    exact measure_mono_null hsub h0
  rw [Measure.map_congr hae, Measure.map_id]

private lemma map_max_one_eq_self {μ : Measure ℕ} (h0 : μ {0} = 0) :
    μ.map (fun b : ℕ ↦ max b 1) = μ := by
  have hae : (fun b : ℕ ↦ max b 1) =ᵐ[μ] id := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {b : ℕ | ¬ max b 1 = id b} ⊆ {0} := fun b hb ↦ by
      simp only [Set.mem_ofPred_eq, id_eq, Set.mem_singleton_iff] at hb ⊢
      omega
    exact measure_mono_null hsub h0
  rw [Measure.map_congr hae, Measure.map_id]

private lemma hasLaw_of_measurePreserving {Ω Ω' α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
    {P : Measure Ω} {ν : Measure Ω'} {π : Ω → Ω'} (hπ : MeasurePreserving π P ν)
    {X : Ω' → α} (hX_meas : Measurable X) {μ : Measure α} (hX_map : ν.map X = μ) :
    HasLaw (fun ω ↦ X (π ω)) μ P :=
  ⟨(hX_meas.comp hπ.measurable).aemeasurable, by
    rw [← Function.comp_def X π, ← Measure.map_map hX_meas hπ.measurable, hπ.map_eq, hX_map]⟩

private lemma measurePreserving_iIndepFun_comp {Ω Ω' ι α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
    {P : Measure Ω} {ν : Measure Ω'} {π : Ω → Ω'} (hπ : MeasurePreserving π P ν)
    {X : ι → Ω' → α} (hX_meas : ∀ i, Measurable (X i)) (hX : iIndepFun X ν) :
    iIndepFun (fun i ω ↦ X i (π ω)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hX ⊢
  intro s E hE
  have hpre : (⋂ i ∈ s, (fun ω ↦ X i (π ω)) ⁻¹' E i) = π ⁻¹' (⋂ i ∈ s, X i ⁻¹' E i) := by
    ext ω; simp
  have hm : MeasurableSet (⋂ i ∈ s, X i ⁻¹' E i) := by
    simpa only [Finset.mem_def] using
      MeasurableSet.biInter s.countable_toSet fun i hi ↦ hX_meas i (hE i hi)
  rw [hpre, hπ.measure_preimage hm.nullMeasurableSet, hX s (sets := E) hE]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  exact (hπ.measure_preimage (hX_meas i (hE i hi)).nullMeasurableSet).symm

private lemma measurePreserving_indepFun_comp {Ω Ω' α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {ν : Measure Ω'} {π : Ω → Ω'} (hπ : MeasurePreserving π P ν)
    {X : Ω' → α} {Y : Ω' → β} (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y ν) :
    IndepFun (fun ω ↦ X (π ω)) (fun ω ↦ Y (π ω)) P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hXY ⊢
  intro s t hs ht
  rw [show (fun ω ↦ X (π ω)) ⁻¹' s = π ⁻¹' (X ⁻¹' s) from rfl,
    show (fun ω ↦ Y (π ω)) ⁻¹' t = π ⁻¹' (Y ⁻¹' t) from rfl,
    ← Set.preimage_inter,
    hπ.measure_preimage ((hX hs).inter (hY ht)).nullMeasurableSet,
    hπ.measure_preimage (hX hs).nullMeasurableSet,
    hπ.measure_preimage (hY ht).nullMeasurableSet]
  exact hXY s t hs ht

end Helpers

/-! ### 1. Shared Exponential and Two-Point Batch Measure Lemmas -/

/-- The exponential distribution with rate `r` assigns zero measure to `Set.Iio 0`. -/
lemma expMeasure_Iio_zero (r : ℝ) : expMeasure r (Set.Iio 0) = 0 :=
  measure_eq_zero_iff_ae_notMem.mpr
    ((TauCeti.Probability.ae_pos_expMeasure r).mono fun _ hx hlt ↦ hx.not_gt hlt)

/-- The symmetric two-point measure on `{1, 2}` is a probability measure. -/
lemma isProbabilityMeasure_twoPointBatch :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℕ) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 2) :=
  ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

/-- Expectation of `f : ℕ → ℝ` under the symmetric two-point batch measure on `{1, 2}`. -/
lemma integral_twoPointBatch (f : ℕ → ℝ) :
    ∫ b : ℕ, f b ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2) =
      (1 / 2 : ℝ) * f 1 + (1 / 2 : ℝ) * f 2 := by
  have h1 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℕ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac (2 : ℕ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num

/-! ### 2. General Product-Space Inhabitation Theorems -/

/-- General product-space inhabitation of `IsGIBInfQueue` for arbitrary nonnegative inter-arrival
and service laws and positive integer batch-size laws. -/
theorem exists_isGIBInfQueue (μA μS : Measure ℝ) [IsProbabilityMeasure μA]
    [IsProbabilityMeasure μS] (μB : Measure ℕ) [IsProbabilityMeasure μB]
    (hA0 : μA (Set.Iio 0) = 0) (hS0 : μS (Set.Iio 0) = 0) (hB0 : μB {0} = 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) (B : ℕ → Ω → ℕ),
      IsGIBInfQueue μA μS μB ξ S B P := by
  let Ω := ((ℕ → ℝ) × (ℕ → ℕ)) × ((ℕ × ℕ) → ℝ)
  let Pξ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ μA
  let PB : Measure (ℕ → ℕ) := Measure.infinitePi fun _ ↦ μB
  let PS : Measure ((ℕ × ℕ) → ℝ) := Measure.infinitePi fun _ ↦ μS
  let P : Measure Ω := (Pξ.prod PB).prod PS
  let ξ : ℕ → Ω → ℝ := fun n ω ↦ max (ω.1.1 n) 0
  let S : ℕ → ℕ → Ω → ℝ := fun n j ω ↦ max (ω.2 (n, j)) 0
  let B : ℕ → Ω → ℕ := fun n ω ↦ max (ω.1.2 n) 1
  have hπ₁ : MeasurePreserving (Prod.fst ∘ Prod.fst : Ω → (ℕ → ℝ)) P Pξ :=
    measurePreserving_fst.comp measurePreserving_fst
  have hπ₃ : MeasurePreserving (Prod.snd ∘ Prod.fst : Ω → (ℕ → ℕ)) P PB :=
    measurePreserving_snd.comp measurePreserving_fst
  have hπ₂ : MeasurePreserving (Prod.snd : Ω → ((ℕ × ℕ) → ℝ)) P PS :=
    measurePreserving_snd
  have hm0 : Measurable (fun x : ℝ ↦ max x 0) := measurable_id.max measurable_const
  have hm1 : Measurable (fun b : ℕ ↦ max b 1) := measurable_id.max measurable_const
  have hξ_meas : Measurable (fun (f : ℕ → ℝ) n ↦ max (f n) 0) :=
    Measurable.of_eval fun n ↦ hm0.comp (measurable_pi_apply n)
  have hS_meas : Measurable (fun (f : (ℕ × ℕ) → ℝ) p ↦ max (f p) 0) :=
    Measurable.of_eval fun p ↦ hm0.comp (measurable_pi_apply p)
  have hB_meas : Measurable (fun (g : ℕ → ℕ) n ↦ max (g n) 1) :=
    Measurable.of_eval fun n ↦ hm1.comp (measurable_pi_apply n)
  refine ⟨Ω, inferInstance, P, inferInstance, ξ, S, B, ?_⟩
  refine
    { measurable_interarrival := fun n ↦ hm0.comp ((measurable_pi_apply n).comp hπ₁.measurable)
      measurable_service := fun n j ↦ hm0.comp ((measurable_pi_apply (n, j)).comp hπ₂.measurable)
      measurable_batch := fun n ↦ hm1.comp ((measurable_pi_apply n).comp hπ₃.measurable)
      hasLaw_interarrival := fun n ↦ ?_
      hasLaw_service := fun n j ↦ ?_
      hasLaw_batch := fun n ↦ ?_
      iIndepFun_interarrival := ?_
      iIndepFun_service := ?_
      iIndepFun_batch := ?_
      indepFun_processes := ?_
      indepFun_interarrival_batch := ?_
      interarrival_nonneg := fun n ω ↦ le_max_right _ _
      service_nonneg := fun n j ω ↦ le_max_right _ _
      batch_pos := fun n ω ↦ le_max_right _ _ }
  · refine hasLaw_of_measurePreserving hπ₁ (hm0.comp (measurable_pi_apply n)) ?_
    rw [← Measure.map_map hm0 (measurable_pi_apply n), Measure.infinitePi_map_eval,
      map_max_zero_eq_self hA0]
  · refine hasLaw_of_measurePreserving hπ₂ (hm0.comp (measurable_pi_apply (n, j))) ?_
    rw [← Measure.map_map hm0 (measurable_pi_apply (n, j)), Measure.infinitePi_map_eval,
      map_max_zero_eq_self hS0]
  · refine hasLaw_of_measurePreserving hπ₃ (hm1.comp (measurable_pi_apply n)) ?_
    rw [← Measure.map_map hm1 (measurable_pi_apply n), Measure.infinitePi_map_eval,
      map_max_one_eq_self hB0]
  · exact measurePreserving_iIndepFun_comp hπ₁ (fun n ↦ hm0.comp (measurable_pi_apply n))
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μA) (X := fun _ x ↦ max x 0) fun _ ↦ hm0)
  · exact measurePreserving_iIndepFun_comp hπ₂ (fun p ↦ hm0.comp (measurable_pi_apply p))
      (iIndepFun_infinitePi (P := fun _ : ℕ × ℕ ↦ μS) (X := fun _ x ↦ max x 0) fun _ ↦ hm0)
  · exact measurePreserving_iIndepFun_comp hπ₃ (fun n ↦ hm1.comp (measurable_pi_apply n))
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μB) (X := fun _ b ↦ max b 1) fun _ ↦ hm1)
  · exact indepFun_prod ((hξ_meas.comp measurable_fst).prodMk (hB_meas.comp measurable_snd))
      hS_meas
  · exact measurePreserving_indepFun_comp measurePreserving_fst
      (hξ_meas.comp measurable_fst) (hB_meas.comp measurable_snd)
      (indepFun_prod hξ_meas hB_meas)

/-- General product-space inhabitation of `IsGIInfQueue` for arbitrary nonnegative inter-arrival
and service laws. -/
theorem exists_isGIInfQueue (μA μS : Measure ℝ) [IsProbabilityMeasure μA]
    [IsProbabilityMeasure μS] (hA0 : μA (Set.Iio 0) = 0) (hS0 : μS (Set.Iio 0) = 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ S : ℕ → Ω → ℝ), IsGIInfQueue μA μS ξ S P := by
  obtain ⟨Ω, _, P, _, ξ, S, B, hQ⟩ :=
    exists_isGIBInfQueue μA μS (Measure.dirac 1) hA0 hS0 (by simp)
  refine ⟨Ω, inferInstance, P, inferInstance, ξ, fun n ω ↦ S n 0 ω, ?_⟩
  refine
    { measurable_interarrival := hQ.measurable_interarrival
      measurable_service := fun n ↦ hQ.measurable_service n 0
      hasLaw_interarrival := hQ.hasLaw_interarrival
      hasLaw_service := fun n ↦ hQ.hasLaw_service n 0
      iIndepFun_interarrival := hQ.iIndepFun_interarrival
      iIndepFun_service := hQ.iIndepFun_service.precomp fun n₁ n₂ h ↦ (Prod.mk.inj h).1
      indepFun_processes := hQ.indepFun_processes.comp measurable_fst
        (Measurable.of_eval fun n ↦ measurable_pi_apply (n, 0))
      interarrival_nonneg := hQ.interarrival_nonneg
      service_nonneg := fun n ω ↦ hQ.service_nonneg n 0 ω }

/-- General product-space inhabitation of `IsSharedBatchGIInfQueue` for arbitrary nonnegative
inter-arrival and service laws and positive integer batch-size laws. -/
theorem exists_isSharedBatchGIInfQueue (μA μS : Measure ℝ) [IsProbabilityMeasure μA]
    [IsProbabilityMeasure μS] (μB : Measure ℕ) [IsProbabilityMeasure μB]
    (hA0 : μA (Set.Iio 0) = 0) (hS0 : μS (Set.Iio 0) = 0) (hB0 : μB {0} = 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) (B : Ω → ℕ),
      IsSharedBatchGIInfQueue μA μS μB ξ S B P := by
  obtain ⟨Ω, _, P, _, ξ, S, B, hQ⟩ := exists_isGIBInfQueue μA μS μB hA0 hS0 hB0
  refine ⟨Ω, inferInstance, P, inferInstance, ξ, S, B 0, ?_⟩
  refine
    { measurable_interarrival := hQ.measurable_interarrival
      measurable_service := hQ.measurable_service
      measurable_batch := hQ.measurable_batch 0
      hasLaw_interarrival := hQ.hasLaw_interarrival
      hasLaw_service := hQ.hasLaw_service
      hasLaw_batch := hQ.hasLaw_batch 0
      iIndepFun_interarrival := hQ.iIndepFun_interarrival
      iIndepFun_service := hQ.iIndepFun_service
      indepFun_processes := hQ.indepFun_processes.comp
        (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)) measurable_id
      indepFun_interarrival_batch :=
        hQ.indepFun_interarrival_batch.comp measurable_id (measurable_pi_apply 0)
      interarrival_nonneg := hQ.interarrival_nonneg
      service_nonneg := hQ.service_nonneg
      batch_pos := fun ω ↦ hQ.batch_pos 0 ω }

/-! ### 3. Concrete Non-Degenerate Queue Witnesses -/

/-- Concrete intended-domain inhabitation of `IsGIBInfQueue (expMeasure 1) (expMeasure 1)
(Measure.dirac 1)` on a canonical product probability space. -/
theorem exists_isGIBInfQueue_mmInf :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) (B : ℕ → Ω → ℕ),
      IsGIBInfQueue (expMeasure 1) (expMeasure 1) (Measure.dirac 1) ξ S B P :=
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exists_isGIBInfQueue (expMeasure 1) (expMeasure 1) (Measure.dirac 1)
    (expMeasure_Iio_zero 1) (expMeasure_Iio_zero 1) (by simp)

/-- Concrete intended-domain inhabitation of `IsGIBInfQueue` with non-degenerate two-point
i.i.d. batch sizes on `{1, 2}`. -/
theorem exists_isGIBInfQueue_randomBatch :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) (B : ℕ → Ω → ℕ),
      IsGIBInfQueue (expMeasure 1) (expMeasure 1)
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2) ξ S B P :=
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ := isProbabilityMeasure_twoPointBatch
  exists_isGIBInfQueue (expMeasure 1) (expMeasure 1) _
    (expMeasure_Iio_zero 1) (expMeasure_Iio_zero 1) (by simp)

/-- Concrete intended-domain inhabitation of `IsSharedBatchGIInfQueue` with non-degenerate
two-point shared batch size on `{1, 2}`. -/
theorem exists_isSharedBatchGIInfQueue_randomBatch :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) (B : Ω → ℕ),
      IsSharedBatchGIInfQueue (expMeasure 1) (expMeasure 1)
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2) ξ S B P :=
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ := isProbabilityMeasure_twoPointBatch
  exists_isSharedBatchGIInfQueue (expMeasure 1) (expMeasure 1) _
    (expMeasure_Iio_zero 1) (expMeasure_Iio_zero 1) (by simp)

/-- Concrete intended-domain inhabitation of `IsGIInfQueue (expMeasure 1) (expMeasure 1)` on a
canonical product probability space. -/
theorem exists_isGIInfQueue_mmInf :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ S : ℕ → Ω → ℝ), IsGIInfQueue (expMeasure 1) (expMeasure 1) ξ S P :=
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exists_isGIInfQueue (expMeasure 1) (expMeasure 1)
    (expMeasure_Iio_zero 1) (expMeasure_Iio_zero 1)

end Papers.arxiv_2302_07410
