module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Mastropietro, Georgios Korpas,
   Vyacheslav Kungurtsev, Jakub Marecek, "Parallel variational quantum algorithms with
   gradient-informed restart to speed up optimisation in the presence of barren plateaus",
   arXiv:2311.18090 (v3), https://arxiv.org/abs/2311.18090, DOI:
   https://doi.org/10.1109/TQE.2026.3663507. Original paper copyright (c) 2024 the author(s);
   Copyright HSBC Group 2023, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or HSBC
   is implied. See README.md.
-/

public import Papers.arxiv_2311_18090.BarrenPlateau
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Tactic.Positivity

/-!
# Fleming-Viot Particle Process and Parallel VQA Algorithm

Formalization of the discrete-time $N$-particle Fleming-Viot stochastic process and the
parallel variational quantum optimization algorithm with gradient-informed particle restart from
Section 2, Section 3 (Figure 2), and Appendix A (Algorithm 1) of Mastropietro, Korpas,
Kungurtsev, and Marecek (`arXiv:2311.18090` v3), formalized in Lean under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2311.18090».killedMeasurableSpace`,
  `Papers.«arxiv-2311.18090».toKilledState`,
  `Papers.«arxiv-2311.18090».measurable_toKilledState`: embedding `S → Option S` (`Λ ∪ {0}`)
  sending the barren region `A` to `none` and `Aᶜ` to `some x`.
* `Papers.«arxiv-2311.18090».survivingParticles`,
  `Papers.«arxiv-2311.18090».measurable_survivingParticles`: active particle index set
  `{j | y j ∉ A}`.
* `Papers.«arxiv-2311.18090».reactivateMeasure`,
  `Papers.«arxiv-2311.18090».regenParticleMeasure`,
  `Papers.«arxiv-2311.18090».fvRegenEnsemble`,
  `Papers.«arxiv-2311.18090».measurable_fvRegenEnsemble`: uniform reactivation at surviving
  particles mixed with exploration rate `ε` against reinitialization law `μ`.
* `Papers.«arxiv-2311.18090».fvRegenKernel`, `Papers.«arxiv-2311.18090».piKernel`,
  `Papers.«arxiv-2311.18090».fvStepKernel`,
  `Papers.«arxiv-2311.18090».isMarkovKernel_fvStepKernel`,
  `Papers.«arxiv-2311.18090».fvStepKernel_active_prob_one`,
  `Papers.«arxiv-2311.18090».fvStepKernel_comp_active_prob_one`,
  `Papers.«arxiv-2311.18090».fvStepKernel_not_killed_prob_one`,
  `Papers.«arxiv-2311.18090».fvStepKernel_reactivate_support`,
  `Papers.«arxiv-2311.18090».fvStepKernel_reinit_eq`: one-step and composed Fleming-Viot Markov
  kernels and regeneration support/decoupling theorems.
* `Papers.«arxiv-2311.18090».burnInRefGradient`,
  `Papers.«arxiv-2311.18090».windowAvgGradient`,
  `Papers.«arxiv-2311.18090».IsParticleAbsorbed`: burn-in reference gradient threshold and
  `W`-step sliding-window absorption predicate.
* `Papers.«arxiv-2311.18090».decayLearningRate`,
  `Papers.«arxiv-2311.18090».isRobbinsMonroStepSize_decayLearningRate`: `1 / (n + 1)`
  learning-rate schedule and Robbins--Monro verification.
* `Papers.«arxiv-2311.18090».ParticleEnsemble`,
  `Papers.«arxiv-2311.18090».shiftWindow`,
  `Papers.«arxiv-2311.18090».optimizeAndRecordStep`,
  `Papers.«arxiv-2311.18090».reinitializeParticle`,
  `Papers.«arxiv-2311.18090».reactivateParticle`,
  `Papers.«arxiv-2311.18090».reactivateParticle_not_absorbed`,
  `Papers.«arxiv-2311.18090».reactivateParticle_lr_eq`,
  `Papers.«arxiv-2311.18090».reinitializeParticle_windowAvgGradient_zero`,
  `Papers.«arxiv-2311.18090».benchmarkEnsemble`,
  `Papers.«arxiv-2311.18090».benchmarkEnsemble_absorption_status`,
  `Papers.«arxiv-2311.18090».benchmarkEnsemble_reactivate_active`,
  `Papers.«arxiv-2311.18090».benchmarkEnsemble_reinitialize_reset`: ensemble state updates and
  concrete 3-particle witness in `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

Anchored to `IEEETQE.tex` (`arXiv:2311.18090` v3):

* Section 2 (Fleming-Viot Process within VQAs) and Section 3 (Figure 2):
  `toKilledState`, `survivingParticles`, `reactivateMeasure`, `regenParticleMeasure`,
  `fvRegenEnsemble`, `fvRegenKernel`, `piKernel`, `fvStepKernel`,
  `isMarkovKernel_fvStepKernel`, `fvStepKernel_active_prob_one`,
  `fvStepKernel_comp_active_prob_one`, `fvStepKernel_not_killed_prob_one`,
  `fvStepKernel_reactivate_support`, `fvStepKernel_reinit_eq`.
* Appendix A (Algorithm 1) and Section 4 learning-rate schedule:
  `burnInRefGradient`, `windowAvgGradient`, `IsParticleAbsorbed`, `decayLearningRate`,
  `isRobbinsMonroStepSize_decayLearningRate`, `ParticleEnsemble`, `shiftWindow`,
  `optimizeAndRecordStep`, `reinitializeParticle`, `reactivateParticle`,
  `reactivateParticle_not_absorbed`, `reactivateParticle_lr_eq`,
  `reinitializeParticle_windowAvgGradient_zero`, `benchmarkEnsemble`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2311_18090

/-! ### State space with absorption and Fleming-Viot Markov kernel -/

section FlemingViotKernel

/-- Canonical measurable-space structure on `Option S` induced by `S ⊕ Unit` (`Λ ∪ {0}`). -/
@[instance_reducible]
def killedMeasurableSpace (S : Type*) [MeasurableSpace S] : MeasurableSpace (Option S) :=
  MeasurableSpace.comap (fun o : Option S ↦ o.elim (Sum.inr ()) Sum.inl) inferInstance

/-- Embeds a parameter space `S` into `Option S` (`Λ ∪ {0}`), mapping points in the absorption
region `A` to `none` and active points in `Aᶜ` to `some x`. -/
def toKilledState {S : Type*} (A : Set S) [DecidablePred (· ∈ A)] (x : S) : Option S :=
  if x ∈ A then none else some x

/-- Definitional expansion of `toKilledState`. -/
lemma toKilledState_def {S : Type*} (A : Set S) [DecidablePred (· ∈ A)] (x : S) :
    toKilledState A x = if x ∈ A then none else some x := by rfl

/-- A state maps to the killed state `none` under `toKilledState A` iff it lies in `A`. -/
@[simp, grind =]
lemma toKilledState_eq_none_iff {S : Type*} (A : Set S) [DecidablePred (· ∈ A)] (x : S) :
    toKilledState A x = none ↔ x ∈ A := by
  rw [toKilledState_def]
  split_ifs with hx <;> simp [hx]

/-- A state maps to `some y` under `toKilledState A` iff `x ∉ A` and `y = x`. -/
@[simp, grind =]
lemma toKilledState_eq_some_iff {S : Type*} (A : Set S) [DecidablePred (· ∈ A)] (x y : S) :
    toKilledState A x = some y ↔ x ∉ A ∧ y = x := by
  rw [toKilledState_def]
  split_ifs with hx <;> simp [hx, eq_comm]

/-- `toKilledState A` is measurable with respect to `killedMeasurableSpace S` whenever `A` is a
measurable subset of `S`. -/
lemma measurable_toKilledState {S : Type*} [MeasurableSpace S] (A : Set S)
    [DecidablePred (· ∈ A)] (hA : MeasurableSet A) :
    @Measurable S (Option S) _ (killedMeasurableSpace S) (toKilledState A) := by
  let _ : MeasurableSpace (Option S) := killedMeasurableSpace S
  rw [killedMeasurableSpace, measurable_comap_iff]
  have hcomp : ((fun o : Option S ↦ o.elim (Sum.inr ()) Sum.inl) ∘ toKilledState A) =
      fun x : S ↦ if x ∈ A then Sum.inr () else Sum.inl x := by
    ext x
    rw [Function.comp_apply, toKilledState_def]
    split_ifs <;> rfl
  rw [hcomp]
  exact Measurable.ite hA measurable_const measurable_inl

/-- Indices of active (non-absorbed) particles in an `N`-particle configuration `y`. -/
def survivingParticles {N : ℕ} {S : Type*} (A : Set S) [DecidablePred (· ∈ A)]
    (y : Fin N → S) : Finset (Fin N) :=
  Finset.univ.filter (fun j ↦ y j ∉ A)

/-- Definitional expansion of `survivingParticles`. -/
lemma survivingParticles_def {N : ℕ} {S : Type*} (A : Set S) [DecidablePred (· ∈ A)]
    (y : Fin N → S) :
    survivingParticles A y = Finset.univ.filter (fun j ↦ y j ∉ A) := by rfl

/-- Membership characterization for `survivingParticles A y`. -/
@[simp, grind =]
lemma mem_survivingParticles_iff {N : ℕ} {S : Type*} (A : Set S) [DecidablePred (· ∈ A)]
    (y : Fin N → S) (j : Fin N) :
    j ∈ survivingParticles A y ↔ y j ∉ A := by
  simp [survivingParticles]

/-- The surviving-particle index map `y ↦ survivingParticles A y` is measurable for any
measurable absorption set `A`. -/
lemma measurable_survivingParticles {N : ℕ} {S : Type*} [MeasurableSpace S]
    (A : Set S) [DecidablePred (· ∈ A)] (hA : MeasurableSet A) :
    Measurable (survivingParticles (N := N) A) := by
  refine measurable_to_countable' fun I ↦ ?_
  have hpre : survivingParticles (N := N) A ⁻¹' {I} =
      (⋂ j ∈ I, (fun y : Fin N → S ↦ y j) ⁻¹' Aᶜ) ∩
        (⋂ j ∈ Finset.univ \ I, (fun y : Fin N → S ↦ y j) ⁻¹' A) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro rfl
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · exact (mem_survivingParticles_iff A y j).mp hj
      · exact by_contra fun hna ↦ hj ((mem_survivingParticles_iff A y j).mpr hna)
    · rintro ⟨hI, hcI⟩
      ext j
      rw [mem_survivingParticles_iff]
      by_cases hj : j ∈ I
      · simp [hj, hI j hj]
      · simp [hj, hcI j hj]
  rw [hpre]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.biInter (Finset.countable_toSet I) fun j _ ↦
      hA.compl.preimage (measurable_pi_apply j)
  · exact MeasurableSet.biInter (Finset.countable_toSet _) fun j _ ↦
      hA.preimage (measurable_pi_apply j)

private lemma sum_inv_card_eq_one {α : Type*} (s : Finset α) (hs : s.Nonempty) :
    ∑ _r ∈ s, ((s.card : ℝ≥0∞)⁻¹) = 1 := by
  rw [Finset.sum_const, nsmul_eq_mul,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.card_ne_zero) (ENNReal.natCast_ne_top _)]

/-- Exploitation (reactivation) measure on `S` induced by uniformly selecting an index `r`
from the nonempty surviving particle set `surv` and jumping to `y r`. -/
noncomputable def reactivateMeasure {N : ℕ} {S : Type*} [MeasurableSpace S]
    (y : Fin N → S) (surv : Finset (Fin N)) (hsurv : surv.Nonempty) :
    MeasureTheory.Measure S :=
  (PMF.ofFinset (fun r ↦ if r ∈ surv then ((surv.card : ℝ≥0∞)⁻¹) else 0) surv
    (by simpa using sum_inv_card_eq_one surv hsurv)
    (fun r hr ↦ by simp [hr])).toMeasure.map y

/-- Evaluation formula for `reactivateMeasure y surv hsurv` on measurable sets. -/
lemma reactivateMeasure_apply {N : ℕ} {S : Type*} [MeasurableSpace S]
    (y : Fin N → S) (surv : Finset (Fin N)) (hsurv : surv.Nonempty)
    {s : Set S} (hs : MeasurableSet s) :
    reactivateMeasure y surv hsurv s =
      ∑ r ∈ surv, s.indicator (fun _ ↦ ((surv.card : ℝ≥0∞)⁻¹)) (y r) := by
  classical
  rw [reactivateMeasure, Measure.map_apply (measurable_of_countable y) hs,
    PMF.toMeasure_ofFinset_apply _ _ (y ⁻¹' s) (measurable_of_countable y hs), tsum_fintype]
  calc
    ∑ r : Fin N, (y ⁻¹' s).indicator
        (fun r ↦ if r ∈ surv then ((surv.card : ℝ≥0∞)⁻¹) else 0) r
      = ∑ r : Fin N, if r ∈ surv then
          s.indicator (fun _ ↦ ((surv.card : ℝ≥0∞)⁻¹)) (y r) else 0 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          by_cases hrs : y r ∈ s <;> by_cases hru : r ∈ surv <;> simp [hrs, hru]
    _ = ∑ r ∈ surv, s.indicator (fun _ ↦ ((surv.card : ℝ≥0∞)⁻¹)) (y r) := by
          rw [← Finset.sum_filter]
          congr 1
          ext r
          simp

/-- `reactivateMeasure y surv hsurv` is a probability measure whenever `surv` is nonempty. -/
instance isProbabilityMeasure_reactivateMeasure {N : ℕ} {S : Type*} [MeasurableSpace S]
    (y : Fin N → S) (surv : Finset (Fin N)) (hsurv : surv.Nonempty) :
    MeasureTheory.IsProbabilityMeasure (reactivateMeasure y surv hsurv) := by
  refine ⟨?_⟩
  rw [reactivateMeasure_apply y surv hsurv MeasurableSet.univ]
  simpa using sum_inv_card_eq_one surv hsurv

/-- Single-particle regeneration distribution given intermediate ensemble positions `y` and
surviving particle indices `surv`: with probability `ε` (exploration) reinitializes from `μ`,
and with probability `1 - ε` (exploitation) reactivates uniformly at a surviving particle `y r`;
if no particle survives, falls back to reinitialization from `μ`. -/
noncomputable def regenParticleMeasure {N : ℕ} {S : Type*} [MeasurableSpace S]
    (ε : unitInterval) (μ : MeasureTheory.Measure S)
    (y : Fin N → S) (surv : Finset (Fin N)) : MeasureTheory.Measure S :=
  if h : surv.Nonempty then
    (ENNReal.ofReal (ε : ℝ)) • μ +
      (ENNReal.ofReal (1 - (ε : ℝ))) • reactivateMeasure y surv h
  else μ

/-- Definitional expansion of `regenParticleMeasure`. -/
lemma regenParticleMeasure_def {N : ℕ} {S : Type*} [MeasurableSpace S]
    (ε : unitInterval) (μ : MeasureTheory.Measure S)
    (y : Fin N → S) (surv : Finset (Fin N)) :
    regenParticleMeasure ε μ y surv =
      if h : surv.Nonempty then
        (ENNReal.ofReal (ε : ℝ)) • μ +
          (ENNReal.ofReal (1 - (ε : ℝ))) • reactivateMeasure y surv h
      else μ := by rfl

/-- Evaluation of `regenParticleMeasure` when at least one particle survives. -/
lemma regenParticleMeasure_of_nonempty {N : ℕ} {S : Type*} [MeasurableSpace S]
    (ε : unitInterval) (μ : MeasureTheory.Measure S)
    (y : Fin N → S) {surv : Finset (Fin N)} (hsurv : surv.Nonempty) :
    regenParticleMeasure ε μ y surv =
      (ENNReal.ofReal (ε : ℝ)) • μ +
        (ENNReal.ofReal (1 - (ε : ℝ))) • reactivateMeasure y surv hsurv := by
  rw [regenParticleMeasure_def, dite_eq_left hsurv]

/-- Evaluation of `regenParticleMeasure` when no particle survives. -/
lemma regenParticleMeasure_of_not_nonempty {N : ℕ} {S : Type*} [MeasurableSpace S]
    (ε : unitInterval) (μ : MeasureTheory.Measure S)
    (y : Fin N → S) {surv : Finset (Fin N)} (hsurv : ¬ surv.Nonempty) :
    regenParticleMeasure ε μ y surv = μ := by
  rw [regenParticleMeasure_def, dite_eq_right hsurv]

/-- Pure-exploitation regeneration (`ε = 0`) coincides with `reactivateMeasure` when `surv`
is nonempty. -/
lemma regenParticleMeasure_zero {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : MeasureTheory.Measure S) (y : Fin N → S) {surv : Finset (Fin N)}
    (hsurv : surv.Nonempty) :
    regenParticleMeasure 0 μ y surv = reactivateMeasure y surv hsurv := by
  rw [regenParticleMeasure_of_nonempty 0 μ y hsurv]
  simp

/-- Pure-exploration regeneration (`ε = 1`) coincides with `μ` regardless of `y` and `surv`. -/
lemma regenParticleMeasure_one {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : MeasureTheory.Measure S) (y : Fin N → S) (surv : Finset (Fin N)) :
    regenParticleMeasure 1 μ y surv = μ := by
  by_cases hsurv : surv.Nonempty
  · rw [regenParticleMeasure_of_nonempty 1 μ y hsurv]
    simp
  · exact regenParticleMeasure_of_not_nonempty 1 μ y hsurv

/-- `regenParticleMeasure ε μ y surv` is a probability measure whenever `μ` is a probability
measure. -/
instance isProbabilityMeasure_regenParticleMeasure {N : ℕ} {S : Type*} [MeasurableSpace S]
    (ε : unitInterval) (μ : MeasureTheory.Measure S) [MeasureTheory.IsProbabilityMeasure μ]
    (y : Fin N → S) (surv : Finset (Fin N)) :
    MeasureTheory.IsProbabilityMeasure (regenParticleMeasure ε μ y surv) := by
  by_cases hsurv : surv.Nonempty
  · rw [regenParticleMeasure_of_nonempty ε μ y hsurv]
    refine ⟨?_⟩
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add ε.2.1 (sub_nonneg.mpr ε.2.2)]
    simp
  · rw [regenParticleMeasure_of_not_nonempty ε μ y hsurv]
    infer_instance

private lemma regenParticleMeasure_eq_zero_of_disjoint {N : ℕ} {S : Type*} [MeasurableSpace S]
    (ε : unitInterval) (μ : MeasureTheory.Measure S) (y : Fin N → S)
    {surv : Finset (Fin N)} {A : Set S} (hA : MeasurableSet A) (hμA : μ A = 0)
    (hsurvA : ∀ r ∈ surv, y r ∉ A) :
    regenParticleMeasure ε μ y surv A = 0 := by
  by_cases hsurv : surv.Nonempty
  · rw [regenParticleMeasure_of_nonempty ε μ y hsurv, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, hμA, mul_zero, zero_add,
      reactivateMeasure_apply y surv hsurv hA]
    have hsum : (∑ r ∈ surv, A.indicator (fun _ ↦ ((surv.card : ℝ≥0∞)⁻¹)) (y r)) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ Set.indicator_of_notMem (hsurvA r hr) _
    rw [hsum, mul_zero]
  · rw [regenParticleMeasure_of_not_nonempty ε μ y hsurv, hμA]

/-- Post-step ensemble regeneration measure on `Fin N → S`: each absorbed particle (`y j ∈ A`)
is independently regenerated according to `regenParticleMeasure ε μ y (survivingParticles A y)`,
while each active particle (`y j ∉ A`) remains at `y j`. -/
noncomputable def fvRegenEnsemble {N : ℕ} {S : Type*} [MeasurableSpace S]
    (A : Set S) [DecidablePred (· ∈ A)] (ε : unitInterval)
    (μ : MeasureTheory.Measure S) (y : Fin N → S) :
    MeasureTheory.Measure (Fin N → S) :=
  MeasureTheory.Measure.pi fun j ↦
    if y j ∈ A then regenParticleMeasure ε μ y (survivingParticles A y)
    else MeasureTheory.Measure.dirac (y j)

/-- Definitional expansion of `fvRegenEnsemble`. -/
lemma fvRegenEnsemble_def {N : ℕ} {S : Type*} [MeasurableSpace S]
    (A : Set S) [DecidablePred (· ∈ A)] (ε : unitInterval)
    (μ : MeasureTheory.Measure S) (y : Fin N → S) :
    fvRegenEnsemble A ε μ y =
      MeasureTheory.Measure.pi fun j ↦
        if y j ∈ A then regenParticleMeasure ε μ y (survivingParticles A y)
        else MeasureTheory.Measure.dirac (y j) := by rfl

/-- `fvRegenEnsemble A ε μ y` is a probability measure on `Fin N → S` whenever `μ` is a
probability measure. -/
instance isProbabilityMeasure_fvRegenEnsemble {N : ℕ} {S : Type*} [MeasurableSpace S]
    (A : Set S) [DecidablePred (· ∈ A)] (ε : unitInterval)
    (μ : MeasureTheory.Measure S) [MeasureTheory.IsProbabilityMeasure μ] (y : Fin N → S) :
    MeasureTheory.IsProbabilityMeasure (fvRegenEnsemble A ε μ y) := by
  rw [fvRegenEnsemble_def]
  have hmarg : ∀ j : Fin N, MeasureTheory.IsProbabilityMeasure
      (if y j ∈ A then regenParticleMeasure ε μ y (survivingParticles A y)
        else MeasureTheory.Measure.dirac (y j)) := fun j ↦ by
    split_ifs <;> infer_instance
  exact Measure.pi.instIsProbabilityMeasure _

private lemma measurable_regenParticleMeasure_fixed {N : ℕ} {S : Type*} [MeasurableSpace S]
    (ε : unitInterval) (μ : MeasureTheory.Measure S) (I : Finset (Fin N))
    {t : Set S} (ht : MeasurableSet t) :
    Measurable fun y : Fin N → S ↦ regenParticleMeasure ε μ y I t := by
  by_cases hI : I.Nonempty
  · have hrw : (fun y : Fin N → S ↦ regenParticleMeasure ε μ y I t) =
        fun y : Fin N → S ↦ (ENNReal.ofReal (ε : ℝ)) * μ t +
          (ENNReal.ofReal (1 - (ε : ℝ))) *
            (∑ r ∈ I, t.indicator (fun _ ↦ ((I.card : ℝ≥0∞)⁻¹)) (y r)) := by
      ext y
      rw [regenParticleMeasure_of_nonempty ε μ y hI, add_apply, smul_apply,
        smul_apply, smul_eq_mul, smul_eq_mul, reactivateMeasure_apply y I hI ht]
    rw [hrw]
    refine Measurable.add measurable_const (Measurable.const_mul ?_ _)
    refine Finset.measurable_fun_sum I fun r _ ↦ ?_
    exact (measurable_const.indicator ht).comp (measurable_pi_apply r)
  · have hrw : (fun y : Fin N → S ↦ regenParticleMeasure ε μ y I t) = fun _ ↦ μ t := by
      ext y
      rw [regenParticleMeasure_of_not_nonempty ε μ y hI]
    rw [hrw]
    exact measurable_const

/-- The ensemble regeneration map `y ↦ fvRegenEnsemble A ε μ y` is Giry-measurable on any
measurable state space `S` whenever `A` is measurable and `μ` is a probability measure. -/
lemma measurable_fvRegenEnsemble {N : ℕ} {S : Type*} [MeasurableSpace S]
    (A : Set S) [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (ε : unitInterval) (μ : MeasureTheory.Measure S)
    [MeasureTheory.IsProbabilityMeasure μ] :
    Measurable (fvRegenEnsemble (N := N) A ε μ) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_pi.symm isPiSystem_pi ?_
  rintro _ ⟨s, hs, rfl⟩
  rw [mem_univ_pi] at hs
  have hpi : (fun y : Fin N → S ↦ fvRegenEnsemble A ε μ y (Set.univ.pi s)) =
      fun y : Fin N → S ↦ ∏ j : Fin N,
        (if y j ∈ A then regenParticleMeasure ε μ y (survivingParticles A y) (s j)
          else MeasureTheory.Measure.dirac (y j) (s j)) := by
    ext y
    rw [fvRegenEnsemble_def, Measure.pi_pi]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    split_ifs <;> rfl
  rw [hpi]
  refine Finset.measurable_fun_prod Finset.univ fun j _ ↦ ?_
  have hsurv_meas : Measurable (survivingParticles (N := N) A) :=
    measurable_survivingParticles A hA
  have hregen_eval : Measurable fun y : Fin N → S ↦
      regenParticleMeasure ε μ y (survivingParticles A y) (s j) := by
    have hsum : (fun y : Fin N → S ↦
        regenParticleMeasure ε μ y (survivingParticles A y) (s j)) =
        fun y : Fin N → S ↦ ∑ I : Finset (Fin N),
          if survivingParticles A y = I then regenParticleMeasure ε μ y I (s j) else 0 := by
      ext y
      simp
    rw [hsum]
    refine Finset.measurable_fun_sum Finset.univ fun I _ ↦ ?_
    exact Measurable.ite (hsurv_meas (measurableSet_singleton I))
      (measurable_regenParticleMeasure_fixed ε μ I (hs j)) measurable_const
  have hdirac_eval : Measurable fun y : Fin N → S ↦
      MeasureTheory.Measure.dirac (y j) (s j) :=
    (Measure.measurable_coe (hs j)).comp (Measure.measurable_dirac.comp (measurable_pi_apply j))
  exact Measurable.ite (hA.preimage (measurable_pi_apply j)) hregen_eval hdirac_eval

/-- Markov transition kernel for the synchronous regeneration step of the discrete-time
`N`-particle Fleming-Viot process. -/
noncomputable def fvRegenKernel {N : ℕ} {S : Type*} [MeasurableSpace S]
    (A : Set S) [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (ε : unitInterval) (μ : MeasureTheory.Measure S)
    [MeasureTheory.IsProbabilityMeasure μ] :
    ProbabilityTheory.Kernel (Fin N → S) (Fin N → S) where
  toFun := fvRegenEnsemble A ε μ
  measurable' := measurable_fvRegenEnsemble A hA ε μ

/-- Evaluation of `fvRegenKernel A hA ε μ`. -/
@[simp, grind =]
lemma fvRegenKernel_apply {N : ℕ} {S : Type*} [MeasurableSpace S]
    (A : Set S) [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (ε : unitInterval) (μ : MeasureTheory.Measure S)
    [MeasureTheory.IsProbabilityMeasure μ] (y : Fin N → S) :
    fvRegenKernel A hA ε μ y = fvRegenEnsemble A ε μ y := by rfl

/-- `fvRegenKernel A hA ε μ` is a Markov kernel. -/
instance isMarkovKernel_fvRegenKernel {N : ℕ} {S : Type*} [MeasurableSpace S]
    (A : Set S) [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (ε : unitInterval) (μ : MeasureTheory.Measure S)
    [MeasureTheory.IsProbabilityMeasure μ] :
    ProbabilityTheory.IsMarkovKernel (fvRegenKernel (N := N) A hA ε μ) :=
  ⟨fun y ↦ by rw [fvRegenKernel_apply]; infer_instance⟩

/-- Product Markov kernel evolving a finite family of coordinates independently according to
coordinate Markov kernels `κs`. -/
noncomputable def piKernel {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (κs : ∀ i, ProbabilityTheory.Kernel (α i) (β i))
    [∀ i, ProbabilityTheory.IsMarkovKernel (κs i)] :
    ProbabilityTheory.Kernel (∀ i, α i) (∀ i, β i) where
  toFun x := MeasureTheory.Measure.pi fun i ↦ κs i (x i)
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [mem_univ_pi] at hs
    have hpi : (fun x : ∀ i, α i ↦ MeasureTheory.Measure.pi (fun i ↦ κs i (x i)) (Set.univ.pi s)) =
        fun x : ∀ i, α i ↦ ∏ i : ι, κs i (x i) (s i) := by
      ext x
      exact Measure.pi_pi _ s
    rw [hpi]
    exact Finset.measurable_fun_prod Finset.univ fun i _ ↦
      (Kernel.measurable_coe (κs i) (hs i)).comp (measurable_pi_apply i)

/-- Evaluation of `piKernel κs`. -/
@[simp, grind =]
lemma piKernel_apply {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (κs : ∀ i, ProbabilityTheory.Kernel (α i) (β i))
    [∀ i, ProbabilityTheory.IsMarkovKernel (κs i)] (x : ∀ i, α i) :
    piKernel κs x = MeasureTheory.Measure.pi fun i ↦ κs i (x i) := by rfl

/-- `piKernel κs` is a Markov kernel whenever each coordinate kernel is a Markov kernel. -/
instance isMarkovKernel_piKernel {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (κs : ∀ i, ProbabilityTheory.Kernel (α i) (β i))
    [∀ i, ProbabilityTheory.IsMarkovKernel (κs i)] :
    ProbabilityTheory.IsMarkovKernel (piKernel κs) :=
  ⟨fun x ↦ by rw [piKernel_apply]; infer_instance⟩

/-- One-step Markov transition kernel of the discrete-time `N`-particle Fleming-Viot process:
evolves all `N` particles independently via `κ`, then regenerates absorbed particles via
`fvRegenKernel A hA ε μ`. -/
noncomputable def fvStepKernel {N : ℕ} {S : Type*} [MeasurableSpace S]
    (κ : ProbabilityTheory.Kernel S S) [ProbabilityTheory.IsMarkovKernel κ]
    (A : Set S) [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (ε : unitInterval) (μ : MeasureTheory.Measure S)
    [MeasureTheory.IsProbabilityMeasure μ] :
    ProbabilityTheory.Kernel (Fin N → S) (Fin N → S) :=
  (fvRegenKernel A hA ε μ) ∘ₖ (piKernel fun _ : Fin N ↦ κ)

/-- Definitional expansion of `fvStepKernel`. -/
lemma fvStepKernel_def {N : ℕ} {S : Type*} [MeasurableSpace S]
    (κ : ProbabilityTheory.Kernel S S) [ProbabilityTheory.IsMarkovKernel κ]
    (A : Set S) [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (ε : unitInterval) (μ : MeasureTheory.Measure S)
    [MeasureTheory.IsProbabilityMeasure μ] :
    fvStepKernel (N := N) κ A hA ε μ =
      (fvRegenKernel A hA ε μ) ∘ₖ (piKernel fun _ : Fin N ↦ κ) := by rfl

/-- The one-step Fleming-Viot transition kernel `fvStepKernel κ A hA ε μ` is a Markov kernel. -/
theorem isMarkovKernel_fvStepKernel {N : ℕ} {S : Type*} [MeasurableSpace S]
    (κ : ProbabilityTheory.Kernel S S) [ProbabilityTheory.IsMarkovKernel κ]
    (A : Set S) [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (ε : unitInterval) (μ : MeasureTheory.Measure S)
    [MeasureTheory.IsProbabilityMeasure μ] :
    ProbabilityTheory.IsMarkovKernel (fvStepKernel (N := N) κ A hA ε μ) := by
  rw [fvStepKernel_def]
  infer_instance

private lemma fvRegenEnsemble_active_prob_one {N : ℕ} {S : Type*} [MeasurableSpace S]
    (A : Set S) [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (ε : unitInterval) (μ : MeasureTheory.Measure S)
    [MeasureTheory.IsProbabilityMeasure μ] (hμA : μ A = 0) (y : Fin N → S) :
    fvRegenEnsemble A ε μ y {z | ∀ j, z j ∉ A} = 1 := by
  have hset : {z : Fin N → S | ∀ j, z j ∉ A} = Set.univ.pi (fun _ : Fin N ↦ Aᶜ) := by
    ext z
    simp
  rw [hset, fvRegenEnsemble_def, Measure.pi_pi]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  by_cases hyj : y j ∈ A
  · simp only [hyj, ↓reduceIte]
    rw [prob_compl_eq_one_sub hA,
      regenParticleMeasure_eq_zero_of_disjoint ε μ y hA hμA
        (fun r hr ↦ (mem_survivingParticles_iff A y r).mp hr),
      tsub_zero]
  · simp only [hyj, ↓reduceIte]
    rw [Measure.dirac_apply' _ hA.compl]
    simp [hyj]

/-- If the reinitialization distribution `μ` assigns zero mass to the barren region `A`, then
after one step of `fvStepKernel κ A hA ε μ`, all `N` particles lie in the active region `Aᶜ`
with probability `1`. -/
theorem fvStepKernel_active_prob_one {N : ℕ} {S : Type*} [MeasurableSpace S]
    (κ : ProbabilityTheory.Kernel S S) [ProbabilityTheory.IsMarkovKernel κ]
    (A : Set S) [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (ε : unitInterval) (μ : MeasureTheory.Measure S)
    [MeasureTheory.IsProbabilityMeasure μ] (hμA : μ A = 0) (x : Fin N → S) :
    (fvStepKernel (N := N) κ A hA ε μ x) {z | ∀ j, z j ∉ A} = 1 := by
  have hmeas : MeasurableSet {z : Fin N → S | ∀ j, z j ∉ A} := by
    have hset : {z : Fin N → S | ∀ j, z j ∉ A} = Set.univ.pi (fun _ : Fin N ↦ Aᶜ) := by
      ext z
      simp
    rw [hset]
    exact MeasurableSet.univ_pi fun _ ↦ hA.compl
  rw [fvStepKernel_def, Kernel.comp_apply' _ _ _ hmeas]
  have hconst : (fun y : Fin N → S ↦
      fvRegenKernel A hA ε μ y {z | ∀ j, z j ∉ A}) = fun _ ↦ 1 := by
    ext y
    rw [fvRegenKernel_apply]
    exact fvRegenEnsemble_active_prob_one A hA ε μ hμA y
  rw [hconst, lintegral_const, measure_univ, one_mul]

/-- Multi-step persistence in the active region: after composing `fvStepKernel κ A hA ε μ` with
any prior Markov transition kernel `η` on `Fin N → S` (such as `m` preceding steps), all `N`
particles lie in `Aᶜ` with probability `1` whenever `μ A = 0`. -/
theorem fvStepKernel_comp_active_prob_one {N : ℕ} {S : Type*} [MeasurableSpace S]
    (κ : ProbabilityTheory.Kernel S S) [ProbabilityTheory.IsMarkovKernel κ]
    (η : ProbabilityTheory.Kernel (Fin N → S) (Fin N → S)) [ProbabilityTheory.IsMarkovKernel η]
    (A : Set S) [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (ε : unitInterval) (μ : MeasureTheory.Measure S)
    [MeasureTheory.IsProbabilityMeasure μ] (hμA : μ A = 0) (x : Fin N → S) :
    ((fvStepKernel (N := N) κ A hA ε μ ∘ₖ η) x) {z | ∀ j, z j ∉ A} = 1 := by
  have _ : ProbabilityTheory.IsMarkovKernel (fvStepKernel (N := N) κ A hA ε μ) :=
    isMarkovKernel_fvStepKernel κ A hA ε μ
  have hmeas : MeasurableSet {z : Fin N → S | ∀ j, z j ∉ A} := by
    have hset : {z : Fin N → S | ∀ j, z j ∉ A} = Set.univ.pi (fun _ : Fin N ↦ Aᶜ) := by
      ext z
      simp
    rw [hset]
    exact MeasurableSet.univ_pi fun _ ↦ hA.compl
  rw [Kernel.comp_apply' _ _ _ hmeas]
  have hconst : (fun y : Fin N → S ↦
      fvStepKernel (N := N) κ A hA ε μ y {z | ∀ j, z j ∉ A}) = fun _ ↦ 1 := by
    ext y
    exact fvStepKernel_active_prob_one κ A hA ε μ hμA y
  rw [hconst, lintegral_const, measure_univ, one_mul]

/-- Under `μ A = 0`, after one step of `fvStepKernel κ A hA ε μ`, no particle maps to the
killed state `none` under `toKilledState A` with probability `1`. -/
theorem fvStepKernel_not_killed_prob_one {N : ℕ} {S : Type*} [MeasurableSpace S]
    (κ : ProbabilityTheory.Kernel S S) [ProbabilityTheory.IsMarkovKernel κ]
    (A : Set S) [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (ε : unitInterval) (μ : MeasureTheory.Measure S)
    [MeasureTheory.IsProbabilityMeasure μ] (hμA : μ A = 0) (x : Fin N → S) :
    (fvStepKernel (N := N) κ A hA ε μ x) {z | ∀ j, toKilledState A (z j) ≠ none} = 1 := by
  have hset : {z : Fin N → S | ∀ j, toKilledState A (z j) ≠ none} =
      {z : Fin N → S | ∀ j, z j ∉ A} := by
    ext z
    simp
  rw [hset]
  exact fvStepKernel_active_prob_one κ A hA ε μ hμA x

/-- Under pure exploitation (`ε = 0`), when at least one particle survives
(`(survivingParticles A y).Nonempty`), `fvRegenKernel A hA 0 μ y` concentrates probability `1`
on configurations whose coordinates all copy positions of surviving particles in `y`. -/
theorem fvStepKernel_reactivate_support {N : ℕ} {S : Type*} [MeasurableSpace S]
    (A : Set S) [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (μ : MeasureTheory.Measure S) [MeasureTheory.IsProbabilityMeasure μ]
    (y : Fin N → S) (hsurv : (survivingParticles A y).Nonempty) :
    fvRegenKernel A hA 0 μ y {z | ∀ j, ∃ r, y r ∉ A ∧ z j = y r} = 1 := by
  let surv := survivingParticles A y
  let T : Set S := y '' (surv : Set (Fin N))
  have hset : {z : Fin N → S | ∀ j, ∃ r, y r ∉ A ∧ z j = y r} =
      Set.univ.pi (fun _ : Fin N ↦ T) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_image, Finset.mem_coe,
      mem_survivingParticles_iff, true_implies, surv, T]
    refine forall_congr' fun j ↦ ?_
    exact exists_congr fun r ↦ and_congr_right fun _ ↦ eq_comm
  refine le_antisymm prob_le_one ?_
  rw [hset, fvRegenKernel_apply, fvRegenEnsemble_def, Measure.pi_pi]
  have hcoord : ∀ j : Fin N, 1 ≤ (if y j ∈ A then regenParticleMeasure 0 μ y surv
      else MeasureTheory.Measure.dirac (y j)) T := by
    intro j
    by_cases hyj : y j ∈ A
    · simp only [hyj, ↓reduceIte]
      rw [regenParticleMeasure_zero μ y hsurv, reactivateMeasure]
      have hsub : (surv : Set (Fin N)) ⊆ y ⁻¹' T := Set.subset_preimage_image y (surv : Set (Fin N))
      let p : PMF (Fin N) := PMF.ofFinset
        (fun r ↦ if r ∈ surv then ((surv.card : ℝ≥0∞)⁻¹) else 0) surv
        (by simpa using sum_inv_card_eq_one surv hsurv)
        (fun r hr ↦ by simp [hr])
      have hp_surv : p.toMeasure (surv : Set (Fin N)) = 1 := by
        rw [PMF.toMeasure_ofFinset_apply _ _ (surv : Set (Fin N)) (Finset.measurableSet surv),
          tsum_fintype]
        simp [Set.indicator, sum_inv_card_eq_one surv hsurv]
      calc
        (1 : ℝ≥0∞) = p.toMeasure (surv : Set (Fin N)) := hp_surv.symm
        _ ≤ p.toMeasure (y ⁻¹' T) := measure_mono hsub
        _ ≤ (p.toMeasure.map y) T :=
            Measure.le_map_apply (measurable_of_countable y).aemeasurable T
    · simp only [hyj, ↓reduceIte]
      have hyjT : y j ∈ T :=
        Set.mem_image_of_mem y ((mem_survivingParticles_iff A y j).mpr hyj)
      rw [Measure.dirac_apply_of_mem hyjT]
  calc
    (1 : ℝ≥0∞) = ∏ _j : Fin N, (1 : ℝ≥0∞) := by simp
    _ ≤ ∏ j : Fin N, (if y j ∈ A then regenParticleMeasure 0 μ y surv
          else MeasureTheory.Measure.dirac (y j)) T :=
        Finset.prod_le_prod fun j _ ↦ hcoord j

/-- Under pure exploration (`ε = 1`), `fvRegenKernel A hA 1 μ y` decouples from surviving
particles and reinitializes every absorbed particle independently from `μ`. -/
theorem fvStepKernel_reinit_eq {N : ℕ} {S : Type*} [MeasurableSpace S]
    (A : Set S) [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (μ : MeasureTheory.Measure S) [MeasureTheory.IsProbabilityMeasure μ]
    (y : Fin N → S) :
    fvRegenKernel A hA 1 μ y =
      MeasureTheory.Measure.pi fun j ↦
        if y j ∈ A then μ else MeasureTheory.Measure.dirac (y j) := by
  rw [fvRegenKernel_apply, fvRegenEnsemble_def]
  congr 1
  funext j
  rw [regenParticleMeasure_one]

end FlemingViotKernel

/-! ### Algorithm 1: burn-in reference gradient, absorption window, and ensemble state -/

section AlgorithmOne

/-- Reference gradient threshold `ref_gradient = α * avg_abs_gradient` computed over `B`
burn-in iterations and `N` particles. -/
noncomputable def burnInRefGradient (α : ℝ) (B N : ℕ) (gNorm : Fin B → Fin N → ℝ) : ℝ :=
  α * ((∑ i : Fin B, ∑ j : Fin N, gNorm i j) / ((B : ℝ) * N))

/-- Definitional expansion of `burnInRefGradient`. -/
lemma burnInRefGradient_def (α : ℝ) (B N : ℕ) (gNorm : Fin B → Fin N → ℝ) :
    burnInRefGradient α B N gNorm =
      α * ((∑ i : Fin B, ∑ j : Fin N, gNorm i j) / ((B : ℝ) * N)) := by
  rfl

/-- `burnInRefGradient` is nonnegative when `α ≥ 0` and all observed gradient norms are
nonnegative. -/
lemma burnInRefGradient_nonneg {α : ℝ} {B N : ℕ} {gNorm : Fin B → Fin N → ℝ}
    (hα : 0 ≤ α) (hg : ∀ i j, 0 ≤ gNorm i j) :
    0 ≤ burnInRefGradient α B N gNorm := by
  rw [burnInRefGradient_def]
  refine mul_nonneg hα (div_nonneg ?_ (by positivity))
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hg i j

/-- Upper bound on `burnInRefGradient` when all burn-in gradient norms are bounded above by
`M`. -/
lemma burnInRefGradient_le {α M : ℝ} {B N : ℕ} {gNorm : Fin B → Fin N → ℝ}
    (hB : 0 < B) (hN : 0 < N) (hα : 0 ≤ α) (hg : ∀ i j, gNorm i j ≤ M) :
    burnInRefGradient α B N gNorm ≤ α * M := by
  rw [burnInRefGradient_def]
  have hBN : (0 : ℝ) < (B : ℝ) * N := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hα
  rw [div_le_iff₀ hBN]
  calc
    ∑ i : Fin B, ∑ j : Fin N, gNorm i j
      ≤ ∑ _i : Fin B, ∑ _j : Fin N, M :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hg i j
    _ = M * ((B : ℝ) * N) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Evaluation of `burnInRefGradient` on a constant burn-in gradient array. -/
lemma burnInRefGradient_const (α c : ℝ) {B N : ℕ} (hB : 0 < B) (hN : 0 < N) :
    burnInRefGradient α B N (fun _ _ ↦ c) = α * c := by
  rw [burnInRefGradient_def]
  have hBN : (B : ℝ) * N ≠ 0 := by positivity
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hBN]

/-- Sliding-window average gradient norm over the last `W` steps of a particle. -/
noncomputable def windowAvgGradient (W : ℕ) (hist : Fin W → ℝ) : ℝ :=
  (∑ k : Fin W, hist k) / W

/-- Definitional expansion of `windowAvgGradient`. -/
lemma windowAvgGradient_def (W : ℕ) (hist : Fin W → ℝ) :
    windowAvgGradient W hist = (∑ k : Fin W, hist k) / W := by
  rfl

/-- `windowAvgGradient` is nonnegative whenever all entries in the window are nonnegative. -/
lemma windowAvgGradient_nonneg {W : ℕ} {hist : Fin W → ℝ} (h : ∀ k, 0 ≤ hist k) :
    0 ≤ windowAvgGradient W hist := by
  rw [windowAvgGradient_def]
  exact div_nonneg (Finset.sum_nonneg fun k _ ↦ h k) (Nat.cast_nonneg W)

/-- Upper bound on `windowAvgGradient` when all entries in the window are at most `M`. -/
lemma windowAvgGradient_le {W : ℕ} {hist : Fin W → ℝ} {M : ℝ}
    (hW : 0 < W) (h : ∀ k, hist k ≤ M) :
    windowAvgGradient W hist ≤ M := by
  rw [windowAvgGradient_def]
  have hW_pos : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  rw [div_le_iff₀ hW_pos]
  calc
    ∑ k : Fin W, hist k
      ≤ ∑ _k : Fin W, M := Finset.sum_le_sum fun k _ ↦ h k
    _ = M * W := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Evaluation of `windowAvgGradient` on a constant window history. -/
lemma windowAvgGradient_const {W : ℕ} (hW : 0 < W) (c : ℝ) :
    windowAvgGradient W (fun _ ↦ c) = c := by
  rw [windowAvgGradient_def]
  have hW_ne : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ c hW_ne]

/-- The sliding-window average of an identically zero gradient history is `0`. -/
@[simp]
lemma windowAvgGradient_zero (W : ℕ) :
    windowAvgGradient W (0 : Fin W → ℝ) = 0 := by
  simp [windowAvgGradient_def]

/-- Shifts a `W`-step gradient-norm history left by one slot and records `newVal` in the most
recent slot `W - 1`. -/
def shiftWindow {W : ℕ} (hist : Fin W → ℝ) (newVal : ℝ) : Fin W → ℝ :=
  fun k ↦ if hk : k.val + 1 < W then hist ⟨k.val + 1, hk⟩ else newVal

/-- Definitional expansion of `shiftWindow`. -/
lemma shiftWindow_def {W : ℕ} (hist : Fin W → ℝ) (newVal : ℝ) (k : Fin W) :
    shiftWindow hist newVal k =
      if hk : k.val + 1 < W then hist ⟨k.val + 1, hk⟩ else newVal := by
  rfl

/-- On earlier window slots `k.val + 1 < W`, `shiftWindow` shifts the previous history left by one
step. -/
lemma shiftWindow_of_lt {W : ℕ} (hist : Fin W → ℝ) (newVal : ℝ)
    {k : Fin W} (hk : k.val + 1 < W) :
    shiftWindow hist newVal k = hist ⟨k.val + 1, hk⟩ := by
  simp [shiftWindow_def, hk]

/-- When `0 < W`, the newest slot `W - 1` of `shiftWindow hist newVal` stores `newVal`. -/
@[simp]
lemma shiftWindow_last {W : ℕ} (hW : 0 < W) (hist : Fin W → ℝ) (newVal : ℝ) :
    shiftWindow hist newVal ⟨W - 1, Nat.sub_lt hW one_pos⟩ = newVal := by
  have hk : ¬ ((W - 1) + 1 < W) := by omega
  simp [shiftWindow_def, hk]

/-- Absorption condition for a particle: its average gradient norm over the last `W` steps is
strictly smaller than `refGrad`. -/
def IsParticleAbsorbed (refGrad : ℝ) (W : ℕ) (hist : Fin W → ℝ) : Prop :=
  windowAvgGradient W hist < refGrad

/-- Definitional characterization of `IsParticleAbsorbed`. -/
lemma isParticleAbsorbed_def (refGrad : ℝ) (W : ℕ) (hist : Fin W → ℝ) :
    IsParticleAbsorbed refGrad W hist ↔ windowAvgGradient W hist < refGrad := by
  rfl

/-- Characterization of `IsParticleAbsorbed` in terms of `windowAvgGradient`. -/
@[simp, grind =]
lemma isParticleAbsorbed_iff (refGrad : ℝ) (W : ℕ) (hist : Fin W → ℝ) :
    IsParticleAbsorbed refGrad W hist ↔ windowAvgGradient W hist < refGrad := by
  rfl

/-- If `W > 0` and every gradient norm in the `W`-step window is strictly less than `refGrad`,
then the particle is absorbed. -/
lemma isParticleAbsorbed_of_forall_lt {refGrad : ℝ} {W : ℕ} {hist : Fin W → ℝ}
    (hW : 0 < W) (h : ∀ k, hist k < refGrad) :
    IsParticleAbsorbed refGrad W hist := by
  rw [isParticleAbsorbed_iff, windowAvgGradient_def]
  have hW_pos : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  have hne : (Finset.univ : Finset (Fin W)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fin.pos_iff_nonempty.mp hW
  rw [div_lt_iff₀ hW_pos]
  calc
    ∑ k : Fin W, hist k
      < ∑ _k : Fin W, refGrad := Finset.sum_lt_sum_of_nonempty hne fun k _ ↦ h k
    _ = refGrad * W := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- If `W > 0` and every gradient norm in the `W`-step window is at least `refGrad`, then the
particle is not absorbed. -/
lemma not_isParticleAbsorbed_of_forall_le {refGrad : ℝ} {W : ℕ} {hist : Fin W → ℝ}
    (hW : 0 < W) (h : ∀ k, refGrad ≤ hist k) :
    ¬ IsParticleAbsorbed refGrad W hist := by
  rw [isParticleAbsorbed_iff, not_lt, windowAvgGradient_def]
  have hW_pos : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  rw [le_div_iff₀ hW_pos]
  calc
    refGrad * W
      = ∑ _k : Fin W, refGrad := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ k : Fin W, hist k := Finset.sum_le_sum fun k _ ↦ h k

/-- Power-law learning-rate decay schedule `η_n = η₀ / (n + 1)` used in the stochastic
approximation optimizer of each particle. -/
noncomputable def decayLearningRate (η₀ : ℝ) (step : ℕ) : ℝ :=
  η₀ / (step + 1 : ℝ)

/-- Evaluation formula for `decayLearningRate`. -/
@[simp, grind =]
lemma decayLearningRate_apply (η₀ : ℝ) (step : ℕ) :
    decayLearningRate η₀ step = η₀ / (step + 1 : ℝ) := by
  rfl

/-- Identification of `decayLearningRate η₀` with `ProbabilityTheory.polyStepSize η₀ 1 1`. -/
lemma decayLearningRate_eq_polyStepSize (η₀ : ℝ) :
    decayLearningRate η₀ = ProbabilityTheory.polyStepSize η₀ 1 1 := by
  ext step
  rw [decayLearningRate_apply, ProbabilityTheory.polyStepSize_apply]
  norm_num

/-- For any positive initial learning rate `η₀ > 0`, `decayLearningRate η₀` satisfies the
Robbins--Monro step-size conditions. -/
theorem isRobbinsMonroStepSize_decayLearningRate {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ProbabilityTheory.IsRobbinsMonroStepSize (decayLearningRate η₀) := by
  rw [decayLearningRate_eq_polyStepSize,
    ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_iff hη₀ one_pos]
  norm_num

/-- State of an `N`-particle Fleming-Viot optimizer ensemble in `d`-dimensional parameter
space with gradient-norm sliding window of length `W`. Each particle `r` stores its initial
ansatz-neighborhood learning rate `initLr r` used when another particle reactivates at `r`
(Algorithm 1, `ReactivateParticle`). -/
@[ext]
structure ParticleEnsemble (N d W : ℕ) where
  /-- Current parameter vectors of the `N` particles in `EuclideanSpace ℝ (Fin d)`. -/
  pos : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Sliding window of the last `W` observed gradient norms for each particle. -/
  gradHist : Fin N → Fin W → ℝ
  /-- Current learning rate of each particle. -/
  lr : Fin N → ℝ
  /-- Per-particle initial learning rate selected near each particle's ansatz. -/
  initLr : Fin N → ℝ

/-- One parallel iteration of `OptimizeAndRecordGradient` from Algorithm 1 on box domain
`domainBox lo hi`: each particle `j` takes a domain-clipped simulated-annealing step using its
learning rate `st.lr j`, temperature scale `εTemp`, observed gradient estimate `obsGrad j`, and
noise sample `ξ j`, records `‖obsGrad j‖` into its `W`-step sliding window via `shiftWindow`, and
updates its learning rate to `nextLr j`. -/
noncomputable def optimizeAndRecordStep {N d W : ℕ}
    (lo hi : Fin d → ℝ) (εTemp : ℝ) (st : ParticleEnsemble N d W)
    (obsGrad ξ : Fin N → EuclideanSpace ℝ (Fin d))
    (nextLr : Fin N → ℝ) : ParticleEnsemble N d W where
  pos j := clipToDomain lo hi (saStep (st.lr j) εTemp (st.pos j) (obsGrad j) (ξ j))
  gradHist j := shiftWindow (st.gradHist j) ‖obsGrad j‖
  lr := nextLr
  initLr := st.initLr

/-- Position of particle `j` after `optimizeAndRecordStep`. -/
@[simp]
lemma optimizeAndRecordStep_pos {N d W : ℕ}
    (lo hi : Fin d → ℝ) (εTemp : ℝ) (st : ParticleEnsemble N d W)
    (obsGrad ξ : Fin N → EuclideanSpace ℝ (Fin d)) (nextLr : Fin N → ℝ) (j : Fin N) :
    (optimizeAndRecordStep lo hi εTemp st obsGrad ξ nextLr).pos j =
      clipToDomain lo hi (saStep (st.lr j) εTemp (st.pos j) (obsGrad j) (ξ j)) := by
  rfl

/-- Every particle remains inside `domainBox lo hi` after `optimizeAndRecordStep` when
`lo ≤ hi`. -/
theorem optimizeAndRecordStep_pos_mem_domainBox {N d W : ℕ}
    {lo hi : Fin d → ℝ} (hle : lo ≤ hi) (εTemp : ℝ) (st : ParticleEnsemble N d W)
    (obsGrad ξ : Fin N → EuclideanSpace ℝ (Fin d)) (nextLr : Fin N → ℝ) (j : Fin N) :
    (optimizeAndRecordStep lo hi εTemp st obsGrad ξ nextLr).pos j ∈ domainBox lo hi := by
  rw [optimizeAndRecordStep_pos]
  exact clipToDomain_mem hle _

/-- When `0 < W`, `optimizeAndRecordStep` records `‖obsGrad j‖` in the newest window slot `W - 1`
of particle `j`. -/
@[simp]
lemma optimizeAndRecordStep_gradHist_last {N d W : ℕ} (hW : 0 < W)
    (lo hi : Fin d → ℝ) (εTemp : ℝ) (st : ParticleEnsemble N d W)
    (obsGrad ξ : Fin N → EuclideanSpace ℝ (Fin d)) (nextLr : Fin N → ℝ) (j : Fin N) :
    (optimizeAndRecordStep lo hi εTemp st obsGrad ξ nextLr).gradHist j
        ⟨W - 1, Nat.sub_lt hW one_pos⟩ = ‖obsGrad j‖ := by
  change shiftWindow (st.gradHist j) ‖obsGrad j‖ ⟨W - 1, Nat.sub_lt hW one_pos⟩ = _
  exact shiftWindow_last hW (st.gradHist j) ‖obsGrad j‖

/-- Reinitializes an absorbed particle `j` at a freshly sampled parameter vector `newPos` and
resets its gradient-norm window history to `0`. -/
noncomputable def reinitializeParticle {N d W : ℕ} (st : ParticleEnsemble N d W)
    (j : Fin N) (newPos : EuclideanSpace ℝ (Fin d)) : ParticleEnsemble N d W where
  pos := Function.update st.pos j newPos
  gradHist := Function.update st.gradHist j 0
  lr := st.lr
  initLr := st.initLr

/-- Position of the reinitialized particle `j`. -/
@[simp, grind =]
lemma reinitializeParticle_pos_self {N d W : ℕ} (st : ParticleEnsemble N d W)
    (j : Fin N) (newPos : EuclideanSpace ℝ (Fin d)) :
    (reinitializeParticle st j newPos).pos j = newPos := by
  simp [reinitializeParticle]

/-- Positions of particles `i ≠ j` are unchanged by `reinitializeParticle st j newPos`. -/
@[simp]
lemma reinitializeParticle_pos_of_ne {N d W : ℕ} (st : ParticleEnsemble N d W)
    {i j : Fin N} (hij : i ≠ j) (newPos : EuclideanSpace ℝ (Fin d)) :
    (reinitializeParticle st j newPos).pos i = st.pos i := by
  simp [reinitializeParticle, hij]

/-- Gradient history of the reinitialized particle `j` is reset to `0`. -/
@[simp, grind =]
lemma reinitializeParticle_gradHist_self {N d W : ℕ} (st : ParticleEnsemble N d W)
    (j : Fin N) (newPos : EuclideanSpace ℝ (Fin d)) :
    (reinitializeParticle st j newPos).gradHist j = 0 := by
  simp [reinitializeParticle]

/-- Gradient histories of particles `i ≠ j` are unchanged by `reinitializeParticle`. -/
@[simp]
lemma reinitializeParticle_gradHist_of_ne {N d W : ℕ} (st : ParticleEnsemble N d W)
    {i j : Fin N} (hij : i ≠ j) (newPos : EuclideanSpace ℝ (Fin d)) :
    (reinitializeParticle st j newPos).gradHist i = st.gradHist i := by
  simp [reinitializeParticle, hij]

/-- Learning rates are preserved by `reinitializeParticle`. -/
@[simp]
lemma reinitializeParticle_lr {N d W : ℕ} (st : ParticleEnsemble N d W)
    (j : Fin N) (newPos : EuclideanSpace ℝ (Fin d)) :
    (reinitializeParticle st j newPos).lr = st.lr := by
  rfl

/-- Initial learning rates are preserved by `reinitializeParticle`. -/
@[simp]
lemma reinitializeParticle_initLr {N d W : ℕ} (st : ParticleEnsemble N d W)
    (j : Fin N) (newPos : EuclideanSpace ℝ (Fin d)) :
    (reinitializeParticle st j newPos).initLr = st.initLr := by
  rfl

/-- After reinitializing particle `j`, its sliding-window average gradient norm is `0`. -/
theorem reinitializeParticle_windowAvgGradient_zero {N d W : ℕ}
    (st : ParticleEnsemble N d W) (j : Fin N) (newPos : EuclideanSpace ℝ (Fin d)) :
    windowAvgGradient W ((reinitializeParticle st j newPos).gradHist j) = 0 := by
  simp

/-- Reactivates an absorbed particle `j` at the position of a surviving particle `r`, copies
particle `r`'s `W`-step gradient history to particle `j`, and resets particle `j`'s learning
rate to particle `r`'s initial learning rate `st.initLr r` (Algorithm 1, `ReactivateParticle`). -/
noncomputable def reactivateParticle {N d W : ℕ} (st : ParticleEnsemble N d W)
    (j r : Fin N) : ParticleEnsemble N d W where
  pos := Function.update st.pos j (st.pos r)
  gradHist := Function.update st.gradHist j (st.gradHist r)
  lr := Function.update st.lr j (st.initLr r)
  initLr := st.initLr

/-- Position of particle `j` after reactivation from `r` equals `st.pos r`. -/
@[simp, grind =]
lemma reactivateParticle_pos_self {N d W : ℕ} (st : ParticleEnsemble N d W)
    (j r : Fin N) :
    (reactivateParticle st j r).pos j = st.pos r := by
  simp [reactivateParticle]

/-- Positions of particles `i ≠ j` are unchanged by `reactivateParticle st j r`. -/
@[simp]
lemma reactivateParticle_pos_of_ne {N d W : ℕ} (st : ParticleEnsemble N d W)
    {i j : Fin N} (hij : i ≠ j) (r : Fin N) :
    (reactivateParticle st j r).pos i = st.pos i := by
  simp [reactivateParticle, hij]

/-- Gradient history of particle `j` after reactivation from `r` equals `st.gradHist r`. -/
@[simp, grind =]
lemma reactivateParticle_gradHist_self {N d W : ℕ} (st : ParticleEnsemble N d W)
    (j r : Fin N) :
    (reactivateParticle st j r).gradHist j = st.gradHist r := by
  simp [reactivateParticle]

/-- Gradient histories of particles `i ≠ j` are unchanged by `reactivateParticle st j r`. -/
@[simp]
lemma reactivateParticle_gradHist_of_ne {N d W : ℕ} (st : ParticleEnsemble N d W)
    {i j : Fin N} (hij : i ≠ j) (r : Fin N) :
    (reactivateParticle st j r).gradHist i = st.gradHist i := by
  simp [reactivateParticle, hij]

/-- Learning rate of particle `j` after reactivation from `r` is reset to `st.initLr r`. -/
@[simp, grind =]
theorem reactivateParticle_lr_eq {N d W : ℕ} (st : ParticleEnsemble N d W)
    (j r : Fin N) :
    (reactivateParticle st j r).lr j = st.initLr r := by
  simp [reactivateParticle]

/-- Learning rates of particles `i ≠ j` are unchanged by `reactivateParticle st j r`. -/
@[simp]
lemma reactivateParticle_lr_of_ne {N d W : ℕ} (st : ParticleEnsemble N d W)
    {i j : Fin N} (hij : i ≠ j) (r : Fin N) :
    (reactivateParticle st j r).lr i = st.lr i := by
  simp [reactivateParticle, hij]

/-- Initial learning rates are preserved by `reactivateParticle`. -/
@[simp]
lemma reactivateParticle_initLr {N d W : ℕ} (st : ParticleEnsemble N d W)
    (j r : Fin N) :
    (reactivateParticle st j r).initLr = st.initLr := by
  rfl

/-- Absorption status of particle `j` after `reactivateParticle st j r` matches that of `r`. -/
lemma reactivateParticle_absorbed_iff {N d W : ℕ} (st : ParticleEnsemble N d W)
    (refGrad : ℝ) (j r : Fin N) :
    IsParticleAbsorbed refGrad W ((reactivateParticle st j r).gradHist j) ↔
      IsParticleAbsorbed refGrad W (st.gradHist r) := by
  simp

/-- If particle `r` is not absorbed, then after `reactivateParticle st j r`, particle `j` is not
absorbed either. -/
theorem reactivateParticle_not_absorbed {N d W : ℕ} (st : ParticleEnsemble N d W)
    {refGrad : ℝ} {j r : Fin N}
    (hr : ¬ IsParticleAbsorbed refGrad W (st.gradHist r)) :
    ¬ IsParticleAbsorbed refGrad W ((reactivateParticle st j r).gradHist j) := by
  rwa [reactivateParticle_absorbed_iff]

/-- Non-degenerate `3`-particle ensemble witness in `EuclideanSpace ℝ (Fin 2)` with window
length `W = 2` and distinct per-particle initial learning rates: particles `0` and `1` are active
(`windowAvgGradient ≥ 1`) while particle `2` has entered a barren plateau
(`windowAvgGradient < 1`). -/
noncomputable def benchmarkEnsemble : ParticleEnsemble 3 2 2 where
  pos := ![!₂[(0.2 : ℝ), 0.8], !₂[(0.8 : ℝ), 0.3], !₂[(0.85 : ℝ), 0.15]]
  gradHist := ![![(1.4 : ℝ), 1.6], ![(1.2 : ℝ), 1.4], ![(0.1 : ℝ), 0.2]]
  lr := ![(0.05 : ℝ), 0.04, 0.02]
  initLr := ![(0.12 : ℝ), 0.08, 0.10]

/-- In `benchmarkEnsemble` at reference gradient threshold `1`, particles `0` and `1` are active
while particle `2` is absorbed. -/
theorem benchmarkEnsemble_absorption_status :
    ¬ IsParticleAbsorbed 1 2 (benchmarkEnsemble.gradHist 0) ∧
      ¬ IsParticleAbsorbed 1 2 (benchmarkEnsemble.gradHist 1) ∧
      IsParticleAbsorbed 1 2 (benchmarkEnsemble.gradHist 2) := by
  refine ⟨?_, ?_, ?_⟩
  · refine not_isParticleAbsorbed_of_forall_le (by decide) fun k ↦ ?_
    fin_cases k <;> norm_num [benchmarkEnsemble]
  · refine not_isParticleAbsorbed_of_forall_le (by decide) fun k ↦ ?_
    fin_cases k <;> norm_num [benchmarkEnsemble]
  · refine isParticleAbsorbed_of_forall_lt (by decide) fun k ↦ ?_
    fin_cases k <;> norm_num [benchmarkEnsemble]

/-- Reactivating absorbed particle `2` from active particle `0` in `benchmarkEnsemble` restores
its active status, moves its position to `!₂[0.2, 0.8]`, and resets its learning rate to particle
`0`'s initial learning rate `0.12`. -/
theorem benchmarkEnsemble_reactivate_active :
    let st' := reactivateParticle benchmarkEnsemble 2 0
    ¬ IsParticleAbsorbed 1 2 (st'.gradHist 2) ∧
      st'.pos 2 = !₂[(0.2 : ℝ), 0.8] ∧
      st'.lr 2 = 0.12 := by
  refine ⟨?_, ?_, ?_⟩
  · exact reactivateParticle_not_absorbed benchmarkEnsemble
      benchmarkEnsemble_absorption_status.1
  · simp [benchmarkEnsemble]
  · simp [benchmarkEnsemble]

/-- Reinitializing absorbed particle `2` at `!₂[0.5, 0.5]` in `benchmarkEnsemble` places it at
`!₂[0.5, 0.5]` and resets its sliding-window average gradient norm to `0`. -/
theorem benchmarkEnsemble_reinitialize_reset :
    let st' := reinitializeParticle benchmarkEnsemble 2 !₂[(0.5 : ℝ), 0.5]
    st'.pos 2 = !₂[(0.5 : ℝ), 0.5] ∧ windowAvgGradient 2 (st'.gradHist 2) = 0 := by
  refine ⟨by simp [benchmarkEnsemble], reinitializeParticle_windowAvgGradient_zero _ _ _⟩

end AlgorithmOne

end Papers.arxiv_2311_18090
