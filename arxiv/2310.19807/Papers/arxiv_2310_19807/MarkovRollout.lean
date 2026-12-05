module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangchen Lan, Han Wang, James Anderson,
   Christopher Brinton, Vaneet Aggarwal, "Improved Communication Efficiency in Federated Natural
   Policy Gradient via ADMM-based Gradient Updates", arXiv:2310.19807 (v1),
   https://arxiv.org/abs/2310.19807. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19807.Convergence
public import Papers.arxiv_2310_19807.ProductSpace
public import Papers.arxiv_2310_19807.GeometricRollout

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Canonical Markov Rollout Law for Multi-Step `FedNPG-ADMM`

Constructs the finite-horizon Markov path probability measure `markovPathMeasure` on
`Fin K → Ξ` for any measurable state-transition kernel `(stepProb, step)` over arbitrary
measurable spaces `(Θ, Ξ)`, proves its normalization, conditional resampling law `markovCondLaw`,
and prefix-marginal tower property, and instantiates both `fednpg_admm_mdp_sample_complexity` and
`fednpg_admm_mdp_multistep_comm_bound` on arbitrary measurable state spaces `[MeasurableSpace S]`
using geometric-horizon trajectory advantage estimation (`GeometricRollout`) with zero exact
advantage oracles and zero external statistical-error or curvature hypotheses.

## Main declarations

- **Abstract adapted Markov path law**: `markovTraj`, `markovTraj_zero`,
  `markovTraj_succ_of_lt`, `markovTraj_eq_of_prefix`, `measurable_markovTraj`,
  `markovPathMeasure`, `isProbabilityMeasure_markovPathMeasure`, `markovCondLaw`,
  `isProbabilityMeasure_markovCondLaw`, `integral_markovCondLaw`,
  `integral_markovPathMeasure_condLaw_of_prefix`.
- **Canonical MDP multi-step rollout**: `MdpRolloutBatch`, `geomSampleMeasure`,
  `isProbabilityMeasure_geomSampleMeasure`, `measurable_geomSampleMeasure`,
  `integral_geomSampleMeasure`, `mdpBatchMeasure`, `isProbabilityMeasure_mdpBatchMeasure`,
  `measurable_mdpBatchMeasure`, `mdpRolloutStep`, `measurable_mdpRolloutStep`,
  `mdpRolloutTraj`, `mdpRolloutMeasure`, `mdpRolloutAdv`, `mdpRolloutScore`,
  `fednpg_admm_mdp_markov_rollout_sample_complexity`,
  `fednpg_admm_mdp_markov_rollout_multistep_comm_bound`.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal RealInnerProductSpace

namespace Papers.arxiv_2310_19807

/-! ### Adapted finite-horizon Markov path probability measure -/

section AbstractMarkovChain

/-- Adapted state trajectory `x : ℕ → Θ` driven by `K` steps `ω : Fin K → Ξ`. -/
def markovTraj {Θ Ξ : Type*} (step : Θ → Ξ → Θ) (x0 : Θ) {K : ℕ}
    (ω : Fin K → Ξ) : ℕ → Θ
  | 0 => x0
  | k + 1 => if hk : k < K then step (markovTraj step x0 ω k) (ω ⟨k, hk⟩)
      else markovTraj step x0 ω k

@[simp] theorem markovTraj_zero {Θ Ξ : Type*} (step : Θ → Ξ → Θ) (x0 : Θ) {K : ℕ}
    (ω : Fin K → Ξ) : markovTraj step x0 ω 0 = x0 := by rfl

theorem markovTraj_succ_of_lt {Θ Ξ : Type*} (step : Θ → Ξ → Θ) (x0 : Θ) {K : ℕ}
    (ω : Fin K → Ξ) {k : ℕ} (hk : k < K) :
    markovTraj step x0 ω (k + 1) = step (markovTraj step x0 ω k) (ω ⟨k, hk⟩) := by
  simp [markovTraj, hk]

/-- Prefix congruence: `markovTraj step x0 ω k` depends only on coordinates `j < k`. -/
theorem markovTraj_eq_of_prefix {Θ Ξ : Type*} (step : Θ → Ξ → Θ) (x0 : Θ) {K₁ K₂ : ℕ}
    (ω₁ : Fin K₁ → Ξ) (ω₂ : Fin K₂ → Ξ) :
    ∀ k : ℕ, k ≤ K₁ → k ≤ K₂ →
      (∀ (j : ℕ) (hj1 : j < K₁) (hj2 : j < K₂), j < k → ω₁ ⟨j, hj1⟩ = ω₂ ⟨j, hj2⟩) →
      markovTraj step x0 ω₁ k = markovTraj step x0 ω₂ k
  | 0, _, _, _ => rfl
  | k + 1, hk1, hk2, hpre => by
    have hk1' : k < K₁ := hk1
    have hk2' : k < K₂ := hk2
    rw [markovTraj_succ_of_lt _ _ _ hk1', markovTraj_succ_of_lt _ _ _ hk2']
    have hih := markovTraj_eq_of_prefix step x0 ω₁ ω₂ k (Nat.le_of_lt hk1') (Nat.le_of_lt hk2')
      fun j hj1 hj2 hjk ↦ hpre j hj1 hj2 (Nat.lt_succ_of_lt hjk)
    rw [hih, hpre k hk1' hk2' (Nat.lt_succ_self k)]

/-- Borel measurability of `ω ↦ markovTraj step x0 ω k` when `step` is jointly measurable. -/
theorem measurable_markovTraj {Θ Ξ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ]
    {step : Θ → Ξ → Θ} (hstep : Measurable (fun p : Θ × Ξ ↦ step p.1 p.2))
    (x0 : Θ) (K : ℕ) :
    ∀ k : ℕ, Measurable (fun ω : Fin K → Ξ ↦ markovTraj step x0 ω k)
  | 0 => by simp only [markovTraj_zero]; exact measurable_const
  | k + 1 => by
    have ih := measurable_markovTraj hstep x0 K k
    by_cases hk : k < K
    · simp only [markovTraj, hk, ↓reduceDIte]
      exact hstep.comp (ih.prodMk (measurable_pi_apply ⟨k, hk⟩))
    · simp only [markovTraj, hk, ↓reduceDIte]
      exact ih

/-- Finite-horizon adapted Markov path probability measure on `Fin K → Ξ`. -/
noncomputable def markovPathMeasure {Θ Ξ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ]
    (stepProb : Θ → Measure Ξ) (step : Θ → Ξ → Θ) (x0 : Θ) :
    (K : ℕ) → Measure (Fin K → Ξ)
  | 0 => Measure.dirac (fun i : Fin 0 ↦ Fin.elim0 i)
  | K + 1 => (markovPathMeasure stepProb step x0 K).bind fun ω' ↦
      (stepProb (markovTraj step x0 ω' K)).map (Fin.snoc (α := fun _ ↦ Ξ) ω')

@[simp] theorem markovPathMeasure_zero {Θ Ξ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ]
    (stepProb : Θ → Measure Ξ) (step : Θ → Ξ → Θ) (x0 : Θ) :
    markovPathMeasure stepProb step x0 0 = Measure.dirac (fun i : Fin 0 ↦ Fin.elim0 i) := by
  rw [markovPathMeasure]

@[simp] theorem markovPathMeasure_succ {Θ Ξ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ]
    (stepProb : Θ → Measure Ξ) (step : Θ → Ξ → Θ) (x0 : Θ) (K : ℕ) :
    markovPathMeasure stepProb step x0 (K + 1) =
      (markovPathMeasure stepProb step x0 K).bind fun ω' ↦
        (stepProb (markovTraj step x0 ω' K)).map (Fin.snoc (α := fun _ ↦ Ξ) ω') := by
  rw [markovPathMeasure]

private theorem measurable_finSnoc {Ξ : Type*} [MeasurableSpace Ξ] {K : ℕ}
    (ω : Fin K → Ξ) : Measurable (Fin.snoc (α := fun _ ↦ Ξ) ω) :=
  measurable_pi_iff.mpr fun j ↦ Fin.lastCases
    (by simp only [Fin.snoc_last]; exact measurable_id)
    (fun i ↦ by simp only [Fin.snoc_castSucc]; exact measurable_const) j

private theorem measurable_finSnoc_prod {Ξ : Type*} [MeasurableSpace Ξ] (K : ℕ) :
    Measurable (fun p : (Fin K → Ξ) × Ξ ↦ Fin.snoc (α := fun _ ↦ Ξ) p.1 p.2) :=
  measurable_pi_iff.mpr fun j ↦ Fin.lastCases
    (by simp only [Fin.snoc_last]; exact measurable_snd)
    (fun i ↦ by
      simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp measurable_fst) j

private theorem measurable_update {Ξ : Type*} [MeasurableSpace Ξ] {K : ℕ}
    (ω : Fin K → Ξ) (j : Fin K) : Measurable (Function.update ω j) :=
  measurable_pi_iff.mpr fun i ↦ by
    by_cases h : i = j
    · subst h; simp only [Function.update_self]; exact measurable_id
    · simp only [Function.update_of_ne h]; exact measurable_const

private theorem measurable_update_prod {Ξ : Type*} [MeasurableSpace Ξ] {K : ℕ}
    (j : Fin K) :
    Measurable (fun p : (Fin K → Ξ) × Ξ ↦ Function.update p.1 j p.2) :=
  measurable_pi_iff.mpr fun i ↦ by
    by_cases h : i = j
    · subst h; simp only [Function.update_self]; exact measurable_snd
    · simp only [Function.update_of_ne h]; exact (measurable_pi_apply i).comp measurable_fst

private theorem measurable_markovSnocStep {Θ Ξ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ]
    {stepProb : Θ → Measure Ξ} (hstepProb : Measurable stepProb)
    (hprob : ∀ θ, IsProbabilityMeasure (stepProb θ))
    {step : Θ → Ξ → Θ} (hstep : Measurable (fun p : Θ × Ξ ↦ step p.1 p.2))
    (x0 : Θ) (K : ℕ) :
    Measurable (fun ω' : Fin K → Ξ ↦
      (stepProb (markovTraj step x0 ω' K)).map (Fin.snoc (α := fun _ ↦ Ξ) ω')) := by
  let κ : ProbabilityTheory.Kernel (Fin K → Ξ) Ξ :=
    ⟨fun ω' ↦ stepProb (markovTraj step x0 ω' K),
      hstepProb.comp (measurable_markovTraj hstep x0 K K)⟩
  have : ProbabilityTheory.IsMarkovKernel κ := ⟨fun ω' ↦ hprob _⟩
  refine Measure.measurable_of_measurable_coe _ fun u hu ↦ ?_
  simp_rw [show ∀ ω' : Fin K → Ξ,
      ((stepProb (markovTraj step x0 ω' K)).map (Fin.snoc (α := fun _ ↦ Ξ) ω')) u =
      ∫⁻ ξ : Ξ, u.indicator 1 (Fin.snoc (α := fun _ ↦ Ξ) ω' ξ) ∂(κ ω') from fun ω' ↦ by
    rw [Measure.map_apply (measurable_finSnoc ω') hu,
      ← lintegral_indicator_one (measurable_finSnoc ω' hu)]
    rfl]
  exact Measurable.lintegral_kernel_prod_right' (κ := κ)
    ((measurable_one.indicator hu).comp (measurable_finSnoc_prod K))

private theorem isProbabilityMeasure_bind_of_isProb {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] {K : α → Measure β}
    (hK_meas : Measurable K) (hK_prob : ∀ x, IsProbabilityMeasure (K x)) :
    IsProbabilityMeasure (μ.bind K) :=
  ⟨by rw [Measure.bind_apply MeasurableSet.univ hK_meas.aemeasurable]
      have hfun : (fun x ↦ K x Set.univ) = fun _ ↦ 1 :=
        funext fun x ↦ by have := hK_prob x; exact measure_univ
      rw [hfun]; simp⟩

/-- `markovPathMeasure stepProb step x0 K` is a probability measure whenever `stepProb` is a
measurable family of probability measures and `step` is jointly measurable. -/
theorem isProbabilityMeasure_markovPathMeasure {Θ Ξ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ξ] {stepProb : Θ → Measure Ξ} (hstepProb : Measurable stepProb)
    (hprob : ∀ θ, IsProbabilityMeasure (stepProb θ))
    {step : Θ → Ξ → Θ} (hstep : Measurable (fun p : Θ × Ξ ↦ step p.1 p.2))
    (x0 : Θ) :
    ∀ K : ℕ, IsProbabilityMeasure (markovPathMeasure stepProb step x0 K)
  | 0 => by rw [markovPathMeasure_zero]; infer_instance
  | K + 1 => by
    have := isProbabilityMeasure_markovPathMeasure hstepProb hprob hstep x0 K
    rw [markovPathMeasure_succ]
    refine isProbabilityMeasure_bind_of_isProb _
      (measurable_markovSnocStep hstepProb hprob hstep x0 K) fun ω' ↦ ?_
    have := hprob (markovTraj step x0 ω' K)
    exact ⟨by rw [Measure.map_apply (measurable_finSnoc ω') MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Single-step conditional resampling law at round `k`, updating only coordinate `k` of `ω`
according to `stepProb (markovTraj step x0 ω k)`. -/
noncomputable def markovCondLaw {Θ Ξ : Type*} [MeasurableSpace Ξ]
    (stepProb : Θ → Measure Ξ) (step : Θ → Ξ → Θ) (x0 : Θ) {K : ℕ} (k : ℕ)
    (ω : Fin K → Ξ) : Measure (Fin K → Ξ) :=
  if hk : k < K then
    (stepProb (markovTraj step x0 ω k)).map (Function.update ω ⟨k, hk⟩)
  else Measure.dirac ω

theorem markovCondLaw_of_lt {Θ Ξ : Type*} [MeasurableSpace Ξ]
    (stepProb : Θ → Measure Ξ) (step : Θ → Ξ → Θ) (x0 : Θ) {K k : ℕ} (hk : k < K)
    (ω : Fin K → Ξ) :
    markovCondLaw stepProb step x0 k ω =
      (stepProb (markovTraj step x0 ω k)).map (Function.update ω ⟨k, hk⟩) := by
  simp [markovCondLaw, hk]

/-- Each `markovCondLaw stepProb step x0 k ω` is a probability measure. -/
theorem isProbabilityMeasure_markovCondLaw {Θ Ξ : Type*} [MeasurableSpace Ξ]
    {stepProb : Θ → Measure Ξ} (hprob : ∀ θ, IsProbabilityMeasure (stepProb θ))
    (step : Θ → Ξ → Θ) (x0 : Θ) {K : ℕ} (k : ℕ) (ω : Fin K → Ξ) :
    IsProbabilityMeasure (markovCondLaw stepProb step x0 k ω) := by
  by_cases hk : k < K
  · rw [markovCondLaw_of_lt _ _ _ hk]
    have := hprob (markovTraj step x0 ω k)
    exact ⟨by rw [Measure.map_apply (measurable_update ω ⟨k, hk⟩) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  · simp only [markovCondLaw, hk, ↓reduceDIte]; infer_instance

private theorem measurable_markovCondLaw {Θ Ξ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ]
    {stepProb : Θ → Measure Ξ} (hstepProb : Measurable stepProb)
    (hprob : ∀ θ, IsProbabilityMeasure (stepProb θ))
    {step : Θ → Ξ → Θ} (hstep : Measurable (fun p : Θ × Ξ ↦ step p.1 p.2))
    (x0 : Θ) {K : ℕ} (k : ℕ) :
    Measurable (markovCondLaw stepProb step x0 (K := K) k) := by
  by_cases hk : k < K
  · have hcond_eq : markovCondLaw stepProb step x0 (K := K) k = fun ω ↦
        (stepProb (markovTraj step x0 ω k)).map (Function.update ω ⟨k, hk⟩) :=
      funext fun ω ↦ markovCondLaw_of_lt stepProb step x0 hk ω
    rw [hcond_eq]
    let κ : ProbabilityTheory.Kernel (Fin K → Ξ) Ξ :=
      ⟨fun ω ↦ stepProb (markovTraj step x0 ω k),
        hstepProb.comp (measurable_markovTraj hstep x0 K k)⟩
    have : ProbabilityTheory.IsMarkovKernel κ := ⟨fun ω ↦ hprob _⟩
    refine Measure.measurable_of_measurable_coe _ fun u hu ↦ ?_
    simp_rw [show ∀ ω : Fin K → Ξ,
        ((stepProb (markovTraj step x0 ω k)).map (Function.update ω ⟨k, hk⟩)) u =
        ∫⁻ ξ : Ξ, u.indicator 1 (Function.update ω ⟨k, hk⟩ ξ) ∂(κ ω) from fun ω ↦ by
      rw [Measure.map_apply (measurable_update ω ⟨k, hk⟩) hu,
        ← lintegral_indicator_one (measurable_update ω ⟨k, hk⟩ hu)]
      rfl]
    exact Measurable.lintegral_kernel_prod_right' (κ := κ)
      ((measurable_one.indicator hu).comp (measurable_update_prod ⟨k, hk⟩))
  · have heq : markovCondLaw stepProb step x0 (K := K) k = Measure.dirac := by
      funext ω; simp [markovCondLaw, hk]
    rw [heq]
    exact Measure.measurable_dirac

theorem markovTraj_update_of_le {Θ Ξ : Type*} (step : Θ → Ξ → Θ) (x0 : Θ) {K k m : ℕ}
    (hk : k < K) (hmk : m ≤ k) (ω : Fin K → Ξ) (ξ : Ξ) :
    markovTraj step x0 (Function.update ω ⟨k, hk⟩ ξ) m = markovTraj step x0 ω m :=
  markovTraj_eq_of_prefix step x0 _ ω m (hmk.trans hk.le) (hmk.trans hk.le)
    fun j hj1 hj2 hjm ↦ by
      have hne : (⟨j, hj1⟩ : Fin K) ≠ ⟨k, hk⟩ := fun heq ↦
        Nat.ne_of_lt (lt_of_lt_of_le hjm hmk) (congrArg Fin.val heq)
      rw [Function.update_of_ne hne]

/-- Integration against `markovCondLaw stepProb step x0 k ω` reduces to updating coordinate `k`. -/
theorem integral_markovCondLaw_eq_update {Θ Ξ E : Type*}
    [MeasurableSpace Ξ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (stepProb : Θ → Measure Ξ) (step : Θ → Ξ → Θ) (x0 : Θ) {K k : ℕ} (hk : k < K)
    (ω : Fin K → Ξ) {g : (Fin K → Ξ) → E} (hg : StronglyMeasurable g) :
    ∫ ω', g ω' ∂(markovCondLaw stepProb step x0 k ω) =
      ∫ ξ, g (Function.update ω ⟨k, hk⟩ ξ) ∂(stepProb (markovTraj step x0 ω k)) := by
  rw [markovCondLaw_of_lt _ _ _ hk]
  exact integral_map (measurable_update ω ⟨k, hk⟩).aemeasurable hg.aestronglyMeasurable

/-- Evaluating `∫ ω', f (markovTraj step x0 ω k) (ω' ⟨k, hk⟩) ∂(markovCondLaw ... k ω)` against
the single-step conditional law `stepProb (markovTraj step x0 ω k)`. -/
theorem integral_markovCondLaw {Θ Ξ E : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (stepProb : Θ → Measure Ξ) (step : Θ → Ξ → Θ) (x0 : Θ) {K k : ℕ} (hk : k < K)
    (ω : Fin K → Ξ) {f : Θ → Ξ → E}
    (hf : StronglyMeasurable (f (markovTraj step x0 ω k))) :
    ∫ ω', f (markovTraj step x0 ω k) (ω' ⟨k, hk⟩) ∂(markovCondLaw stepProb step x0 k ω) =
      ∫ ξ, f (markovTraj step x0 ω k) ξ ∂(stepProb (markovTraj step x0 ω k)) := by
  rw [integral_markovCondLaw_eq_update stepProb step x0 hk ω
    (g := fun ω' ↦ f (markovTraj step x0 ω k) (ω' ⟨k, hk⟩))
    (hf.comp_measurable (measurable_pi_apply (⟨k, hk⟩ : Fin K)))]
  simp only [Function.update_self]

private def prefixProj {Ξ : Type*} {K : ℕ} (m : ℕ) (hm : m ≤ K) (ω : Fin K → Ξ) :
    Fin m → Ξ :=
  fun i ↦ ω ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩

private theorem measurable_prefixProj {Ξ : Type*} [MeasurableSpace Ξ] {K m : ℕ}
    (hm : m ≤ K) : Measurable (prefixProj (Ξ := Ξ) (K := K) m hm) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

private def padPrefix {Ξ : Type*} (ξ₀ : Ξ) {K m : ℕ} (_hm : m ≤ K) (τ : Fin m → Ξ) :
    Fin K → Ξ :=
  fun i ↦ if hi : i.1 < m then τ ⟨i.1, hi⟩ else ξ₀

private theorem measurable_padPrefix {Ξ : Type*} [MeasurableSpace Ξ] (ξ₀ : Ξ) {K m : ℕ}
    (hm : m ≤ K) : Measurable (padPrefix ξ₀ (K := K) hm) :=
  measurable_pi_iff.mpr fun i ↦ by
    by_cases hi : i.1 < m
    · simp only [padPrefix, hi, ↓reduceDIte]; exact measurable_pi_apply _
    · simp only [padPrefix, hi, ↓reduceDIte]; exact measurable_const

private theorem bind_dirac_comp_eq_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) :
    μ.bind (fun a ↦ Measure.dirac (f a)) = μ.map f := by
  ext s hs
  have hmf : Measurable (fun a ↦ Measure.dirac (f a)) := Measure.measurable_dirac.comp hf
  rw [Measure.bind_apply hs hmf.aemeasurable, Measure.map_apply hf hs]
  simp_rw [Measure.dirac_apply' _ hs,
    show ∀ a : α, s.indicator (1 : β → ℝ≥0∞) (f a) = (f ⁻¹' s).indicator 1 a from fun _ ↦ rfl]
  exact lintegral_indicator_one (hf hs)

private theorem markovPathMeasure_map_prefixProj {Θ Ξ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ξ] {stepProb : Θ → Measure Ξ} (hstepProb : Measurable stepProb)
    (hprob : ∀ θ, IsProbabilityMeasure (stepProb θ))
    {step : Θ → Ξ → Θ} (hstep : Measurable (fun p : Θ × Ξ ↦ step p.1 p.2))
    (x0 : Θ) :
    ∀ {K m : ℕ} (hm : m ≤ K),
      (markovPathMeasure stepProb step x0 K).map (prefixProj m hm) =
        markovPathMeasure stepProb step x0 m
  | K, m, hm => by
    induction K with
    | zero =>
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      have hpid : prefixProj (Ξ := Ξ) (K := 0) 0 le_rfl = id := by
        ext ω i; exact Fin.elim0 i
      rw [hpid, Measure.map_id]
    | succ K ih =>
      rcases Nat.lt_or_eq_of_le hm with hm_lt | rfl
      · have hmK : m ≤ K := Nat.lt_succ_iff.mp hm_lt
        have hsnoc : ∀ ω' : Fin K → Ξ, ∀ ξ : Ξ,
            prefixProj m hm (Fin.snoc (α := fun _ ↦ Ξ) ω' ξ) = prefixProj m hmK ω' :=
          fun ω' ξ ↦ by
            ext i
            have hiK : i.1 < K := Nat.lt_of_lt_of_le i.2 hmK
            change Fin.snoc (α := fun _ ↦ Ξ) ω' ξ ⟨i.1, _⟩ = ω' ⟨i.1, hiK⟩
            have : (⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ : Fin (K + 1)) =
                Fin.castSucc ⟨i.1, hiK⟩ := rfl
            rw [this, Fin.snoc_castSucc]
        have hstep_m := measurable_markovSnocStep hstepProb hprob hstep x0 K
        rw [markovPathMeasure_succ,
          Measure.map_bind hstep_m.aemeasurable (measurable_prefixProj hm).aemeasurable]
        have hcongr : (fun ω' : Fin K → Ξ ↦
            ((stepProb (markovTraj step x0 ω' K)).map
              (Fin.snoc (α := fun _ ↦ Ξ) ω')).map (prefixProj m hm)) =
            fun ω' ↦ Measure.dirac (prefixProj m hmK ω') := by
          funext ω'
          have := hprob (markovTraj step x0 ω' K)
          rw [Measure.map_map (measurable_prefixProj hm) (measurable_finSnoc ω'),
            show prefixProj m hm ∘ Fin.snoc (α := fun _ ↦ Ξ) ω' =
              fun _ ↦ prefixProj m hmK ω' from funext (hsnoc ω'),
            Measure.map_const, measure_univ, one_smul]
        rw [hcongr, bind_dirac_comp_eq_map _ (measurable_prefixProj hmK), ih hmK]
      · have hpid : prefixProj (Ξ := Ξ) (K := K + 1) (K + 1) hm = id := by
          ext ω i; rfl
        rw [hpid, Measure.map_id]

private theorem markovPathMeasure_bind_condLaw_last {Θ Ξ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ξ] {stepProb : Θ → Measure Ξ} (hstepProb : Measurable stepProb)
    (hprob : ∀ θ, IsProbabilityMeasure (stepProb θ))
    {step : Θ → Ξ → Θ} (hstep : Measurable (fun p : Θ × Ξ ↦ step p.1 p.2))
    (x0 : Θ) (k : ℕ) :
    (markovPathMeasure stepProb step x0 (k + 1)).bind (markovCondLaw stepProb step x0 k) =
      markovPathMeasure stepProb step x0 (k + 1) := by
  have hstep_m := measurable_markovSnocStep hstepProb hprob hstep x0 k
  have hcond_m := measurable_markovCondLaw hstepProb hprob hstep x0 (K := k + 1) k
  rw [markovPathMeasure_succ, Measure.bind_bind hstep_m.aemeasurable hcond_m.aemeasurable]
  congr 1; funext ω'
  have := hprob (markovTraj step x0 ω' k)
  rw [Measure.bind_map (measurable_finSnoc ω').aemeasurable hcond_m.aemeasurable]
  have hconst : (fun ξ : Ξ ↦ markovCondLaw stepProb step x0 k
      (Fin.snoc (α := fun _ ↦ Ξ) ω' ξ)) =
      fun _ ↦ (stepProb (markovTraj step x0 ω' k)).map (Fin.snoc (α := fun _ ↦ Ξ) ω') := by
    funext ξ
    rw [markovCondLaw_of_lt _ _ _ (Nat.lt_succ_self k)]
    have htraj : markovTraj step x0 (Fin.snoc (α := fun _ ↦ Ξ) ω' ξ) k =
        markovTraj step x0 ω' k :=
      markovTraj_eq_of_prefix step x0 _ ω' k (Nat.le_succ k) le_rfl fun m hm1 hm2 _ ↦ by
        have : (⟨m, hm1⟩ : Fin (k + 1)) = Fin.castSucc ⟨m, hm2⟩ := rfl
        rw [this, Fin.snoc_castSucc]
    have hupd : Function.update (Fin.snoc (α := fun _ ↦ Ξ) ω' ξ) ⟨k, Nat.lt_succ_self k⟩ =
        Fin.snoc (α := fun _ ↦ Ξ) ω' := by
      funext ξ'
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · have hlast : Fin.last k = (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) := rfl
        rw [hlast, Function.update_self, ← hlast, Fin.snoc_last]
      · have hne : Fin.castSucc i ≠ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) := by
          intro heq
          have := congrArg Fin.val heq
          dsimp at this
          omega
        rw [Function.update_of_ne hne, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rw [htraj, hupd]
  rw [hconst, Measure.bind_const, measure_univ, one_smul]

/-- Prefix-marginal tower identity for `markovPathMeasure` and `markovCondLaw`: if `f` is bounded,
measurable, and depends only on coordinates `≤ k`, then its expectation under
`markovPathMeasure ... K` equals the expectation of its `markovCondLaw ... k`-expectation. -/
theorem integral_markovPathMeasure_condLaw_of_prefix {Θ Ξ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ξ] {stepProb : Θ → Measure Ξ} (hstepProb : Measurable stepProb)
    (hprob : ∀ θ, IsProbabilityMeasure (stepProb θ))
    {step : Θ → Ξ → Θ} (hstep : Measurable (fun p : Θ × Ξ ↦ step p.1 p.2))
    (x0 : Θ) {K k : ℕ} (hk : k < K) {f : (Fin K → Ξ) → ℝ} (hf_meas : Measurable f)
    {Cbd : ℝ} (hf_bd : ∀ ω, |f ω| ≤ Cbd)
    (hpre : ∀ ω₁ ω₂ : Fin K → Ξ,
      (∀ (j : ℕ) (hj : j < K), j ≤ k → ω₁ ⟨j, hj⟩ = ω₂ ⟨j, hj⟩) → f ω₁ = f ω₂) :
    ∫ ω, f ω ∂(markovPathMeasure stepProb step x0 K) =
      ∫ ω, (∫ ω', f ω' ∂(markovCondLaw stepProb step x0 k ω))
        ∂(markovPathMeasure stepProb step x0 K) := by
  obtain ⟨ξ₀⟩ := Measure.nonempty_of_neZero (stepProb x0)
  have hm : k + 1 ≤ K := hk
  let μK := markovPathMeasure stepProb step x0 K
  let μk := markovPathMeasure stepProb step x0 (k + 1)
  have : IsProbabilityMeasure μK :=
    isProbabilityMeasure_markovPathMeasure hstepProb hprob hstep x0 K
  have : IsProbabilityMeasure μk :=
    isProbabilityMeasure_markovPathMeasure hstepProb hprob hstep x0 (k + 1)
  let g : (Fin (k + 1) → Ξ) → ℝ := fun τ ↦ f (padPrefix ξ₀ hm τ)
  have hg_meas : Measurable g := hf_meas.comp (measurable_padPrefix ξ₀ hm)
  have hg_bd : ∀ τ, |g τ| ≤ Cbd := fun τ ↦ hf_bd _
  have hg_int : Integrable g μk := Integrable.of_bound hg_meas.aestronglyMeasurable Cbd
    (Filter.Eventually.of_forall fun τ ↦ by simpa only [Real.norm_eq_abs] using hg_bd τ)
  have hf_eq : ∀ ω : Fin K → Ξ, f ω = g (prefixProj (k + 1) hm ω) := fun ω ↦
    hpre ω (padPrefix ξ₀ hm (prefixProj (k + 1) hm ω)) fun j hj hjk ↦ by
      have hjk1 : j < k + 1 := Nat.lt_succ_of_le hjk
      simp [padPrefix, prefixProj, hjk1]
  have hcond_eq : ∀ ω : Fin K → Ξ,
      ∫ ω', f ω' ∂(markovCondLaw stepProb step x0 k ω) =
        ∫ τ', g τ' ∂(markovCondLaw stepProb step x0 k (prefixProj (k + 1) hm ω)) := fun ω ↦ by
    rw [integral_markovCondLaw_eq_update stepProb step x0 hk ω hf_meas.stronglyMeasurable,
      integral_markovCondLaw_eq_update stepProb step x0 (Nat.lt_succ_self k)
        (prefixProj (k + 1) hm ω) hg_meas.stronglyMeasurable]
    have htraj : markovTraj step x0 (prefixProj (k + 1) hm ω) k = markovTraj step x0 ω k :=
      markovTraj_eq_of_prefix step x0 _ ω k (Nat.le_succ k) hk.le fun j hj1 hj2 _ ↦ rfl
    rw [htraj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    exact hpre _ _ fun j hj hjk ↦ by
      have hjk1 : j < k + 1 := Nat.lt_succ_of_le hjk
      by_cases hjk_eq : j = k
      · have h1 : (⟨j, hj⟩ : Fin K) = ⟨k, hk⟩ := Fin.ext hjk_eq
        have h2 : (⟨j, hjk1⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjk_eq
        simp [padPrefix, hjk1, h1, h2]
      · have hne1 : (⟨j, hj⟩ : Fin K) ≠ ⟨k, hk⟩ := fun h ↦ hjk_eq (congrArg Fin.val h)
        have hne2 : (⟨j, hjk1⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ :=
          fun h ↦ hjk_eq (congrArg Fin.val h)
        simp [padPrefix, hjk1, prefixProj, Function.update_of_ne hne1,
          Function.update_of_ne hne2]
  have hmap := markovPathMeasure_map_prefixProj hstepProb hprob hstep x0 hm
  have hbind := markovPathMeasure_bind_condLaw_last hstepProb hprob hstep x0 k
  have hcond_m := measurable_markovCondLaw hstepProb hprob hstep x0 (K := k + 1) k
  calc ∫ ω, f ω ∂μK
      = ∫ ω, g (prefixProj (k + 1) hm ω) ∂μK :=
        integral_congr_ae (Filter.Eventually.of_forall hf_eq)
    _ = ∫ τ, g τ ∂(μK.map (prefixProj (k + 1) hm)) :=
        (integral_map (measurable_prefixProj hm).aemeasurable
          hg_meas.aestronglyMeasurable).symm
    _ = ∫ τ, g τ ∂μk := by rw [hmap]
    _ = ∫ τ, g τ ∂(μk.bind (markovCondLaw stepProb step x0 k)) := by rw [hbind]
    _ = ∫ τ, (∫ τ', g τ' ∂(markovCondLaw stepProb step x0 k τ)) ∂μk :=
        Measure.integral_bind hcond_m.aemeasurable (by rw [hbind]; exact hg_int)
    _ = ∫ τ, (∫ τ', g τ' ∂(markovCondLaw stepProb step x0 k τ))
          ∂(μK.map (prefixProj (k + 1) hm)) := by rw [hmap]
    _ = ∫ ω, (∫ τ', g τ' ∂(markovCondLaw stepProb step x0 k (prefixProj (k + 1) hm ω))) ∂μK := by
        have hinner_m : Measurable (fun τ : Fin (k + 1) → Ξ ↦
            ∫ τ', g τ' ∂(markovCondLaw stepProb step x0 k τ)) :=
          (hg_meas.stronglyMeasurable.integral_kernel
            (κ := ⟨markovCondLaw stepProb step x0 k, hcond_m⟩)).measurable
        exact integral_map (measurable_prefixProj hm).aemeasurable
          hinner_m.aestronglyMeasurable
    _ = ∫ ω, (∫ ω', f ω' ∂(markovCondLaw stepProb step x0 k ω)) ∂μK :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ (hcond_eq ω).symm)

/-- Tower inequality for prefix-adapted bounded measurable observables on `markovPathMeasure`. -/
theorem markovPathMeasure_tower_le {Θ Ξ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ]
    {stepProb : Θ → Measure Ξ} (hstepProb : Measurable stepProb)
    (hprob : ∀ θ, IsProbabilityMeasure (stepProb θ))
    {step : Θ → Ξ → Θ} (hstep : Measurable (fun p : Θ × Ξ ↦ step p.1 p.2))
    (x0 : Θ) {K k : ℕ} (hk : k < K) {f : (Fin K → Ξ) → ℝ} (hf_meas : Measurable f)
    {Cbd C : ℝ} (hf_bd : ∀ ω, |f ω| ≤ Cbd)
    (hpre : ∀ ω₁ ω₂ : Fin K → Ξ,
      (∀ (j : ℕ) (hj : j < K), j ≤ k → ω₁ ⟨j, hj⟩ = ω₂ ⟨j, hj⟩) → f ω₁ = f ω₂)
    (hcond : ∀ ω, ∫ ω', f ω' ∂(markovCondLaw stepProb step x0 k ω) ≤ C) :
    ∫ ω, f ω ∂(markovPathMeasure stepProb step x0 K) ≤ C := by
  let μK := markovPathMeasure stepProb step x0 K
  have : IsProbabilityMeasure μK :=
    isProbabilityMeasure_markovPathMeasure hstepProb hprob hstep x0 K
  have hcond_m := measurable_markovCondLaw hstepProb hprob hstep x0 (K := K) k
  have hinner_m : Measurable (fun ω : Fin K → Ξ ↦
      ∫ ω', f ω' ∂(markovCondLaw stepProb step x0 k ω)) :=
    (hf_meas.stronglyMeasurable.integral_kernel
      (κ := ⟨markovCondLaw stepProb step x0 k, hcond_m⟩)).measurable
  have hinner_int : Integrable (fun ω : Fin K → Ξ ↦
      ∫ ω', f ω' ∂(markovCondLaw stepProb step x0 k ω)) μK :=
    Integrable.of_bound hinner_m.aestronglyMeasurable Cbd (Filter.Eventually.of_forall fun ω ↦ by
      have := isProbabilityMeasure_markovCondLaw hprob step x0 k ω
      exact (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun ω' ↦ by
        simpa only [Real.norm_eq_abs] using hf_bd ω')).trans (by simp))
  rw [integral_markovPathMeasure_condLaw_of_prefix hstepProb hprob hstep x0 hk hf_meas hf_bd hpre]
  calc ∫ ω, (∫ ω', f ω' ∂(markovCondLaw stepProb step x0 k ω)) ∂μK
      ≤ ∫ _ : Fin K → Ξ, C ∂μK := integral_mono hinner_int (integrable_const C) hcond
    _ = C := by simp

end AbstractMarkovChain

/-! ### Canonical MDP Markov rollout for multi-step `FedNPG-ADMM` -/

section CanonicalMdpRollout

variable {S A ι : Type*} [MeasurableSpace S] [Finite A] [MeasurableSpace A]
  [MeasurableSingletonClass A] [Fintype ι] [Nonempty ι] {d : ℕ}

/-- One round of federated batch samples: each agent `i : ι` draws `B` state-action pairs
`(s, a) : S × A` together with coupled independent geometric-horizon advantage rollouts
`z : GeomAdvSample S A`. -/
abbrev MdpRolloutBatch (ι : Type*) (B : ℕ) (S A : Type*) :=
  (ι × Fin B) → ((S × A) × GeomAdvSample S A)

omit [Finite A] [MeasurableSingletonClass A] [Fintype ι] [Nonempty ι] in
/-- Single-sample joint measure on `(S × A) × GeomAdvSample S A` at policy `π`, drawing
`(s, a) ~ visitationMeasure P γ ρ π` and `z ~ geomAdvantageMeasure P γ π s a`. -/
noncomputable def geomSampleMeasure (P : ProbabilityTheory.Kernel (S × A) S) (γ : ℝ)
    (ρ : Measure S) (π : S → PMF A) : Measure ((S × A) × GeomAdvSample S A) :=
  (visitationMeasure P γ ρ π).bind fun sa ↦
    (geomAdvantageMeasure P γ π sa.1 sa.2).map (fun z ↦ (sa, z))

omit [Finite A] [MeasurableSingletonClass A] [Fintype ι] [Nonempty ι] in
theorem geomSampleMeasure_def (P : ProbabilityTheory.Kernel (S × A) S) (γ : ℝ)
    (ρ : Measure S) (π : S → PMF A) :
    geomSampleMeasure P γ ρ π =
      (visitationMeasure P γ ρ π).bind fun sa ↦
        (geomAdvantageMeasure P γ π sa.1 sa.2).map (fun z ↦ (sa, z)) := by rfl

omit [MeasurableSingletonClass A] [Fintype ι] [Nonempty ι] in
private theorem measurable_geomAdvantageMeasure_pair
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) :
    Measurable (fun sa : S × A ↦ geomAdvantageMeasure P γ π sa.1 sa.2) := by
  have hfull := measurable_geomAdvantageMeasure (d := 0) P hγ0 hγ1
    (π := fun _ ↦ π) (score := fun _ _ _ ↦ 0) (G := 0)
    (fun _ a ↦ hπ_meas a)
    (fun θ s a ↦ by
      simpa only [smul_zero, map_zero] using
        (hasFDerivAt_iff_isLittleO.mpr (by simp) :
          HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 0) ↦ ((π s) a).toReal) 0 θ))
    (fun _ _ _ ↦ by simp)
  exact hfull.comp ((measurable_const (a := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk measurable_id)

omit [MeasurableSingletonClass A] [Fintype ι] [Nonempty ι] in
private theorem measurable_geomAdvantageMeasure_lift
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) :
    Measurable (fun sa : S × A ↦
      (geomAdvantageMeasure P γ π sa.1 sa.2).map (fun z ↦ (sa, z))) := by
  let κ : ProbabilityTheory.Kernel (S × A) (GeomAdvSample S A) :=
    ⟨fun sa ↦ geomAdvantageMeasure P γ π sa.1 sa.2,
      measurable_geomAdvantageMeasure_pair P hγ0 hγ1 π hπ_meas⟩
  have : ProbabilityTheory.IsMarkovKernel κ :=
    ⟨fun sa ↦ isProbabilityMeasure_geomAdvantageMeasure P hγ0 hγ1 π hπ_meas sa.1 sa.2⟩
  refine Measure.measurable_of_measurable_coe _ fun u hu ↦ ?_
  have hmap : ∀ sa : S × A,
      ((geomAdvantageMeasure P γ π sa.1 sa.2).map (fun z ↦ (sa, z))) u =
      ∫⁻ z : GeomAdvSample S A, u.indicator 1 (sa, z) ∂(κ sa) := fun sa ↦ by
    have hm : Measurable (fun z : GeomAdvSample S A ↦ (sa, z)) :=
      measurable_const.prodMk measurable_id
    rw [Measure.map_apply hm hu, ← lintegral_indicator_one (hm hu)]
    rfl
  simp_rw [hmap]
  exact Measurable.lintegral_kernel_prod_right' (κ := κ) (measurable_one.indicator hu)

omit [MeasurableSingletonClass A] [Fintype ι] [Nonempty ι] in
/-- `geomSampleMeasure P γ ρ π` is a probability measure whenever `P` is a Markov kernel,
`0 ≤ γ < 1`, `ρ` is a probability measure, and `π` is measurable. -/
theorem isProbabilityMeasure_geomSampleMeasure (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) :
    IsProbabilityMeasure (geomSampleMeasure P γ ρ π) := by
  have := isProbabilityMeasure_visitationMeasure P hγ0 hγ1 ρ π hπ_meas
  rw [geomSampleMeasure_def]
  refine isProbabilityMeasure_bind_of_isProb _
    (measurable_geomAdvantageMeasure_lift P hγ0 hγ1 π hπ_meas) fun sa ↦ ?_
  have := isProbabilityMeasure_geomAdvantageMeasure P hγ0 hγ1 π hπ_meas sa.1 sa.2
  have hm : Measurable (fun z : GeomAdvSample S A ↦ (sa, z)) :=
    measurable_const.prodMk measurable_id
  exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

omit [MeasurableSingletonClass A] [Fintype ι] [Nonempty ι] in
/-- Measurability of `θ ↦ geomSampleMeasure P γ ρ (π θ)` into
`Measure ((S × A) × GeomAdvSample S A)`. -/
theorem measurable_geomSampleMeasure (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {γ G : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
    (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ)
    (hG : ∀ θ s a, ‖score θ s a‖ ≤ G) :
    Measurable (fun θ : EuclideanSpace ℝ (Fin d) ↦ geomSampleMeasure P γ ρ (π θ)) := by
  let κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d) × (S × A)) (GeomAdvSample S A) :=
    ⟨fun p ↦ geomAdvantageMeasure P γ (π p.1) p.2.1 p.2.2,
      measurable_geomAdvantageMeasure P hγ0 hγ1 hπ_meas hgrad hG⟩
  have : ProbabilityTheory.IsMarkovKernel κ := ⟨fun p ↦
    isProbabilityMeasure_geomAdvantageMeasure P hγ0 hγ1 (π p.1) (hπ_meas p.1) p.2.1 p.2.2⟩
  let K' : EuclideanSpace ℝ (Fin d) × (S × A) → Measure ((S × A) × GeomAdvSample S A) :=
    fun p ↦ (geomAdvantageMeasure P γ (π p.1) p.2.1 p.2.2).map (fun z ↦ (p.2, z))
  have hK' : Measurable K' := by
    refine Measure.measurable_of_measurable_coe _ fun u hu ↦ ?_
    have hmap : ∀ p : EuclideanSpace ℝ (Fin d) × (S × A), K' p u =
        ∫⁻ z : GeomAdvSample S A, u.indicator 1 (p.2, z) ∂(κ p) := fun p ↦ by
      have hm : Measurable (fun z : GeomAdvSample S A ↦ (p.2, z)) :=
        measurable_const.prodMk measurable_id
      dsimp only [K']
      rw [Measure.map_apply hm hu, ← lintegral_indicator_one (hm hu)]
      rfl
    simp_rw [hmap]
    exact Measurable.lintegral_kernel_prod_right' (κ := κ)
      ((measurable_one.indicator hu).comp ((measurable_snd.comp measurable_fst).prodMk
        measurable_snd))
  have hvis_m := measurable_visitationMeasure P hγ0 hγ1 ρ hπ_meas hgrad hG
  have hprod_m : Measurable (fun θ : EuclideanSpace ℝ (Fin d) ↦
      (Measure.dirac θ).prod (visitationMeasure P γ ρ (π θ))) := by
    have : ∀ θ, IsProbabilityMeasure
        ((Measure.dirac θ).prod (visitationMeasure P γ ρ (π θ))) := fun θ ↦ by
      have := isProbabilityMeasure_visitationMeasure P hγ0 hγ1 ρ (π θ) (hπ_meas θ)
      infer_instance
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (S := Set.image2 (· ×ˢ ·) { s | MeasurableSet s } { t | MeasurableSet t })
      generateFrom_prod.symm isPiSystem_prod ?_
    rintro _ ⟨U, hU, V, hV, rfl⟩
    simp_rw [show ∀ θ : EuclideanSpace ℝ (Fin d),
        ((Measure.dirac θ).prod (visitationMeasure P γ ρ (π θ))) (U ×ˢ V) =
        (Measure.dirac θ U) * (visitationMeasure P γ ρ (π θ) V) from fun θ ↦ by
      have := isProbabilityMeasure_visitationMeasure P hγ0 hγ1 ρ (π θ) (hπ_meas θ)
      exact Measure.prod_prod U V]
    exact ((Measure.measurable_coe hU).comp Measure.measurable_dirac).mul
      ((Measure.measurable_coe hV).comp hvis_m)
  have heq : (fun θ : EuclideanSpace ℝ (Fin d) ↦ geomSampleMeasure P γ ρ (π θ)) =
      fun θ ↦ ((Measure.dirac θ).prod (visitationMeasure P γ ρ (π θ))).bind K' := by
    funext θ
    have := isProbabilityMeasure_visitationMeasure P hγ0 hγ1 ρ (π θ) (hπ_meas θ)
    ext u hu
    have hm_unc : Measurable (Function.uncurry (fun θ' sa ↦ K' (θ', sa) u)) :=
      (Measure.measurable_coe hu).comp hK'
    rw [geomSampleMeasure_def, Measure.bind_apply hu
        (measurable_geomAdvantageMeasure_lift P hγ0 hγ1 (π θ) (hπ_meas θ)).aemeasurable,
      Measure.bind_apply hu hK'.aemeasurable,
      lintegral_prod (fun q ↦ K' q u) ((Measure.measurable_coe hu).comp hK').aemeasurable,
      lintegral_dirac' _ (hm_unc.lintegral_prod_right)]
  rw [heq]
  exact (Measure.measurable_bind' hK').comp hprod_m

omit [MeasurableSingletonClass A] [Fintype ι] [Nonempty ι] in
/-- Disintegration of Bochner integrals against `geomSampleMeasure P γ ρ π`. -/
theorem integral_geomSampleMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal))
    {f : (S × A) × GeomAdvSample S A → E} (hf_meas : StronglyMeasurable f)
    {C : ℝ} (hf_bound : ∀ p, ‖f p‖ ≤ C) :
    ∫ p, f p ∂(geomSampleMeasure P γ ρ π) =
      ∫ sa, (∫ z, f (sa, z) ∂(geomAdvantageMeasure P γ π sa.1 sa.2))
        ∂(visitationMeasure P γ ρ π) := by
  have := isProbabilityMeasure_geomSampleMeasure P hγ0 hγ1 ρ π hπ_meas
  have hf_int : Integrable f (geomSampleMeasure P γ ρ π) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable C (Filter.Eventually.of_forall hf_bound)
  rw [geomSampleMeasure_def] at hf_int ⊢
  rw [Measure.integral_bind
    (measurable_geomAdvantageMeasure_lift P hγ0 hγ1 π hπ_meas).aemeasurable hf_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun sa ↦ ?_)
  exact integral_map (measurable_const.prodMk measurable_id).aemeasurable
    hf_meas.aestronglyMeasurable

omit [Finite A] [MeasurableSingletonClass A] [Nonempty ι] in
/-- Single-round i.i.d. batch probability measure on `MdpRolloutBatch ι B S A` at `θ`. -/
noncomputable def mdpBatchMeasure (P : ProbabilityTheory.Kernel (S × A) S) (γ : ℝ)
    (ρ : Measure S) (π : EuclideanSpace ℝ (Fin d) → S → PMF A) (B : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) : Measure (MdpRolloutBatch ι B S A) :=
  iidProdMeasure (κ := ι × Fin B) (geomSampleMeasure P γ ρ (π θ))

omit [Finite A] [MeasurableSingletonClass A] [Nonempty ι] in
theorem mdpBatchMeasure_def (P : ProbabilityTheory.Kernel (S × A) S) (γ : ℝ)
    (ρ : Measure S) (π : EuclideanSpace ℝ (Fin d) → S → PMF A) (B : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    mdpBatchMeasure (ι := ι) P γ ρ π B θ =
      iidProdMeasure (κ := ι × Fin B) (geomSampleMeasure P γ ρ (π θ)) := by rfl

omit [MeasurableSingletonClass A] [Nonempty ι] in
/-- `mdpBatchMeasure P γ ρ π B θ` is a probability measure. -/
theorem isProbabilityMeasure_mdpBatchMeasure (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (π : EuclideanSpace ℝ (Fin d) → S → PMF A)
    (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal)) (B : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (mdpBatchMeasure (ι := ι) P γ ρ π B θ) := by
  have := isProbabilityMeasure_geomSampleMeasure P hγ0 hγ1 ρ (π θ) (hπ_meas θ)
  rw [mdpBatchMeasure_def]
  exact isProbabilityMeasure_iidProdMeasure _

omit [MeasurableSingletonClass A] [Nonempty ι] in
/-- Measurability of `θ ↦ mdpBatchMeasure P γ ρ π B θ` into `Measure (MdpRolloutBatch ι B S A)`. -/
theorem measurable_mdpBatchMeasure (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {γ G : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
    (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ)
    (hG : ∀ θ s a, ‖score θ s a‖ ≤ G) (B : ℕ) :
    Measurable (mdpBatchMeasure (ι := ι) P γ ρ π B) :=
  measurable_iidProdMeasure
    (fun θ ↦ isProbabilityMeasure_geomSampleMeasure P hγ0 hγ1 ρ (π θ) (hπ_meas θ))
    (measurable_geomSampleMeasure P hγ0 hγ1 ρ hπ_meas hgrad hG)

omit [MeasurableSpace S] [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Nonempty ι] in
/-- Single-round multi-step `FedNPG-ADMM` state update driven by a batch `ξ` of `(s, a)` and
geometric trajectory rollout advantage samples `geomAdvantageEst` (no exact advantage oracle). -/
noncomputable def mdpRolloutStep (_P : ProbabilityTheory.Kernel (S × A) S) (r : S → A → ℝ)
    (γ G η : ℝ) (score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    (B T : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (ξ : MdpRolloutBatch ι B S A) :
    EuclideanSpace ℝ (Fin d) :=
  let reg := dampedReg G (Fintype.card ι) B
  let H : ι → Matrix (Fin d) (Fin d) ℝ := fun i ↦
    agentEmpiricalFisher reg (fun _ i b ↦ score θ (ξ (i, b)).1.1 (ξ (i, b)).1.2) () i
  let g : ι → EuclideanSpace ℝ (Fin d) := fun i ↦
    agentEmpiricalGrad γ
      (fun _ i b ↦ geomAdvantageEst r γ (ξ (i, b)).1.1 (ξ (i, b)).1.2 (ξ (i, b)).2)
      (fun _ i b ↦ score θ (ξ (i, b)).1.1 (ξ (i, b)).1.2) () i
  fedNpgAdmmMultiStep H g (2 * G ^ 2) η T θ

omit [Nonempty ι] in
/-- Joint Borel measurability of `(θ, ξ) ↦ mdpRolloutStep P r γ G η score B T θ ξ`. -/
theorem measurable_mdpRolloutStep (P : ProbabilityTheory.Kernel (S × A) S)
    {r : S → A → ℝ} (hr_meas : ∀ a, Measurable (fun s ↦ r s a)) (γ G η : ℝ)
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    (hscore_meas : ∀ θ a, Measurable (fun s ↦ score θ s a))
    (hscore_cont : ∀ s a, Continuous (fun θ ↦ score θ s a)) (B T : ℕ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × MdpRolloutBatch ι B S A ↦
      mdpRolloutStep P r γ G η score B T p.1 p.2) := by
  have hscore_joint : Measurable
      (fun q : EuclideanSpace ℝ (Fin d) × (S × A) ↦ score q.1 q.2.1 q.2.2) :=
    measurable_uncurry_of_continuous_of_measurable
      (f := fun θ (sa : S × A) ↦ score θ sa.1 sa.2)
      (fun θ ↦ measurable_uncurry_of_forall (hscore_meas θ))
      fun sa ↦ hscore_cont sa.1 sa.2
  have hadv_joint := measurable_geomAdvantageEst hr_meas γ
  let hs : (EuclideanSpace ℝ (Fin d) × MdpRolloutBatch ι B S A) → ι → Fin B →
      EuclideanSpace ℝ (Fin d) :=
    fun p i b ↦ score p.1 (p.2 (i, b)).1.1 (p.2 (i, b)).1.2
  let ha : (EuclideanSpace ℝ (Fin d) × MdpRolloutBatch ι B S A) → ι → Fin B → ℝ :=
    fun p i b ↦ geomAdvantageEst r γ (p.2 (i, b)).1.1 (p.2 (i, b)).1.2 (p.2 (i, b)).2
  have hs_meas : ∀ i b, Measurable (fun p ↦ hs p i b) := fun i b ↦
    hscore_joint.comp (measurable_fst.prodMk
      (measurable_fst.comp ((measurable_pi_apply (i, b)).comp measurable_snd)))
  have ha_meas : ∀ i b, Measurable (fun p ↦ ha p i b) := fun i b ↦
    hadv_joint.comp ((measurable_pi_apply (i, b)).comp measurable_snd)
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × MdpRolloutBatch ι B S A ↦
        mdpRolloutStep P r γ G η score B T p.1 p.2) =
      fun p ↦ p.1 + η • (admmInnerRun
        (agentEmpiricalFisher (dampedReg G (Fintype.card ι) B) hs p)
        (agentEmpiricalGrad γ ha hs p) (2 * G ^ 2) T).1 := by
    funext p
    simp only [mdpRolloutStep, fedNpgAdmmMultiStep_def]
    have hH : (fun i : ι ↦ agentEmpiricalFisher (dampedReg G (Fintype.card ι) B)
          (fun _ i b ↦ score p.1 (p.2 (i, b)).1.1 (p.2 (i, b)).1.2) () i) =
        agentEmpiricalFisher (dampedReg G (Fintype.card ι) B) hs p := by
      funext i; rw [agentEmpiricalFisher_def, agentEmpiricalFisher_def]
    have hg : (fun i : ι ↦ agentEmpiricalGrad γ
          (fun _ i b ↦ geomAdvantageEst r γ (p.2 (i, b)).1.1 (p.2 (i, b)).1.2
            (p.2 (i, b)).2)
          (fun _ i b ↦ score p.1 (p.2 (i, b)).1.1 (p.2 (i, b)).1.2) () i) =
        agentEmpiricalGrad γ ha hs p := by
      funext i; rw [agentEmpiricalGrad_def, agentEmpiricalGrad_def]
    rw [hH, hg]
  rw [heq]
  exact measurable_fst.add ((measurable_fst.comp (measurable_admmInnerRun
    (measurable_agentEmpiricalFisher (dampedReg G (Fintype.card ι) B) hs_meas)
    (measurable_agentEmpiricalGrad γ ha_meas hs_meas) (2 * G ^ 2) T)).const_smul η)

omit [Finite A] [MeasurableSingletonClass A] [Nonempty ι] in
/-- Canonical `K`-round Markov rollout trajectory on `Fin K → MdpRolloutBatch ι B S A`. -/
noncomputable def mdpRolloutTraj (P : ProbabilityTheory.Kernel (S × A) S) (r : S → A → ℝ)
    (γ G η : ℝ) (score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    (K B T : ℕ) (θ0 : EuclideanSpace ℝ (Fin d))
    (ω : Fin K → MdpRolloutBatch ι B S A) : ℕ → EuclideanSpace ℝ (Fin d) :=
  markovTraj (mdpRolloutStep P r γ G η score B T) θ0 ω

omit [Finite A] [MeasurableSingletonClass A] [Nonempty ι] in
/-- Exact joint Markov path probability measure on `Fin K → MdpRolloutBatch ι B S A`. -/
noncomputable def mdpRolloutMeasure (P : ProbabilityTheory.Kernel (S × A) S) (r : S → A → ℝ)
    (γ G η : ℝ) (ρ : Measure S) (π : EuclideanSpace ℝ (Fin d) → S → PMF A)
    (score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    (K B T : ℕ) (θ0 : EuclideanSpace ℝ (Fin d)) :
    Measure (Fin K → MdpRolloutBatch ι B S A) :=
  markovPathMeasure (mdpBatchMeasure P γ ρ π B) (mdpRolloutStep P r γ G η score B T) θ0 K

omit [MeasurableSpace S] [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype ι] [Nonempty ι] in
/-- Round-`k` geometric-horizon advantage samples along a canonical Markov rollout path. -/
noncomputable def mdpRolloutAdv (r : S → A → ℝ) (γ : ℝ) {K B : ℕ}
    (k : ℕ) (ω : Fin K → MdpRolloutBatch ι B S A) (i : ι) (b : Fin B) : ℝ :=
  if hk : k < K then
    geomAdvantageEst r γ (ω ⟨k, hk⟩ (i, b)).1.1 (ω ⟨k, hk⟩ (i, b)).1.2 (ω ⟨k, hk⟩ (i, b)).2
  else 0

omit [Finite A] [MeasurableSingletonClass A] [Nonempty ι] in
/-- Round-`k` score-vector samples extracted along a canonical Markov rollout path. -/
noncomputable def mdpRolloutScore (P : ProbabilityTheory.Kernel (S × A) S) (r : S → A → ℝ)
    (γ G η : ℝ) (score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    (K B T : ℕ) (θ0 : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Fin K → MdpRolloutBatch ι B S A) (i : ι) (b : Fin B) :
    EuclideanSpace ℝ (Fin d) :=
  if hk : k < K then
    score (mdpRolloutTraj P r γ G η score K B T θ0 ω k)
      (ω ⟨k, hk⟩ (i, b)).1.1 (ω ⟨k, hk⟩ (i, b)).1.2
  else 0

omit [Finite A] [MeasurableSingletonClass A] [Nonempty ι] in
/-- At round `0`, `mdpRolloutTraj` equals the initial parameter `θ0`. -/
@[simp] theorem mdpRolloutTraj_zero (P : ProbabilityTheory.Kernel (S × A) S) (r : S → A → ℝ)
    (γ G η : ℝ) (score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    (K B T : ℕ) (θ0 : EuclideanSpace ℝ (Fin d)) (ω : Fin K → MdpRolloutBatch ι B S A) :
    mdpRolloutTraj P r γ G η score K B T θ0 ω 0 = θ0 := by rfl

omit [MeasurableSpace S] [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype ι] [Nonempty ι] in
/-- Evaluation of `mdpRolloutAdv` for `k < K`. -/
theorem mdpRolloutAdv_of_lt (r : S → A → ℝ) (γ : ℝ) {K B k : ℕ} (hk : k < K)
    (ω : Fin K → MdpRolloutBatch ι B S A) (i : ι) (b : Fin B) :
    mdpRolloutAdv r γ k ω i b =
      geomAdvantageEst r γ (ω ⟨k, hk⟩ (i, b)).1.1 (ω ⟨k, hk⟩ (i, b)).1.2
        (ω ⟨k, hk⟩ (i, b)).2 := by
  simp [mdpRolloutAdv, hk]

omit [Finite A] [MeasurableSingletonClass A] [Nonempty ι] in
/-- Evaluation of `mdpRolloutScore` for `k < K`. -/
theorem mdpRolloutScore_of_lt (P : ProbabilityTheory.Kernel (S × A) S) (r : S → A → ℝ)
    (γ G η : ℝ) (score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    {K B T k : ℕ} (hk : k < K) (θ0 : EuclideanSpace ℝ (Fin d))
    (ω : Fin K → MdpRolloutBatch ι B S A) (i : ι) (b : Fin B) :
    mdpRolloutScore P r γ G η score K B T θ0 k ω i b =
      score (mdpRolloutTraj P r γ G η score K B T θ0 ω k)
        (ω ⟨k, hk⟩ (i, b)).1.1 (ω ⟨k, hk⟩ (i, b)).1.2 := by
  simp [mdpRolloutScore, hk]

private theorem continuous_of_lip_norm {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {f : E → F} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) : Continuous f := by
  rw [Metric.continuous_iff]; intro x ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩; rw [dist_eq_norm] at hy ⊢
  calc ‖f y - f x‖ ≤ L * ‖y - x‖ := hf y x
    _ ≤ (L + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

omit [Finite A] [MeasurableSingletonClass A] [Nonempty ι] in
private theorem mdpRollout_wire_setup [Finite A] [MeasurableSingletonClass A]
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    {r : S → A → ℝ} {M G R γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (hM0 : 0 ≤ M) (hG_pos : 0 < G)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
    (hscore_meas : ∀ θ a, Measurable (fun s ↦ score θ s a))
    (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ)
    (hG : ∀ θ s a, ‖score θ s a‖ ≤ G)
    (hM : ∀ θ₁ θ₂ s a, ‖score θ₁ s a - score θ₂ s a‖ ≤ M * ‖θ₁ - θ₂‖)
    {K B T : ℕ} (η : ℝ) (θ0 : EuclideanSpace ℝ (Fin d)) :
    let prob := mdpRolloutMeasure (ι := ι) P r γ G η ρ π score K B T θ0
    let θ := mdpRolloutTraj (ι := ι) P r γ G η score K B T θ0
    let advHat := mdpRolloutAdv (ι := ι) (S := S) (A := A) r γ (K := K) (B := B)
    let sVec := mdpRolloutScore (ι := ι) P r γ G η score K B T θ0
    let reg := dampedReg G (Fintype.card ι) B
    let Hseq := fun ω k i ↦ agentEmpiricalFisher reg (sVec k) ω i
    let gseq := fun ω k i ↦ agentEmpiricalGrad γ (advHat k) (sVec k) ω i
    let θ_run := fun ω ↦ fedNpgAdmmMultiStepRun (Hseq ω) (gseq ω) (2 * G ^ 2) η T θ0
    let condLaw := markovCondLaw (mdpBatchMeasure (ι := ι) P γ ρ π B)
      (mdpRolloutStep P r γ G η score B T) θ0 (K := K)
    let grad := fun u ↦ mdpPolicyGrad P r γ ρ (π u) (score u)
    let F := fun u ↦ fisherMatrix (visitationMeasure P γ ρ (π u)) (score u)
    let wStar := fun u ↦ mdpExactNpgDir P r γ ρ (π u) (score u)
    IsProbabilityMeasure prob ∧
    (∀ ω k, k ≤ K → θ_run ω k = θ ω k) ∧
    (∀ k i b, Measurable (fun ω ↦ advHat k ω i b)) ∧
    (∀ k ω i b, |advHat k ω i b| ≤ R / (1 - γ)) ∧
    (∀ k i b, Measurable (fun ω ↦ sVec k ω i b)) ∧
    (∀ k ω i b, ‖sVec k ω i b‖ ≤ G) ∧
    (∀ k ω, IsProbabilityMeasure (condLaw k ω)) ∧
    (∀ k ∈ Finset.range K, ∀ (φ : EuclideanSpace ℝ (Fin d) →
        (ι → Fin B → ℝ) → (ι → Fin B → EuclideanSpace ℝ (Fin d)) → ℝ),
      Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
        (ι → Fin B → ℝ) × (ι → Fin B → EuclideanSpace ℝ (Fin d)) ↦ φ p.1 p.2.1 p.2.2) →
      ∀ Cbd C : ℝ, (∀ u a s, |φ u a s| ≤ Cbd) →
      (∀ ω, ∫ ω', φ (θ_run ω k) (advHat k ω') (sVec k ω') ∂(condLaw k ω) ≤ C) →
      ∫ ω, φ (θ_run ω k) (advHat k ω) (sVec k ω) ∂prob ≤ C) ∧
    (∀ k ∈ Finset.range K, ∀ ω, let u := θ_run ω k; let νc := condLaw k ω
      (∀ i b, ∫ ω', samplePolicyGrad γ (advHat k ω' i b) (sVec k ω' i b) ∂νc = grad u) ∧
      (∀ p₁ p₂ : ι × Fin B, p₁ ≠ p₂ → ∫ ω',
        ⟪samplePolicyGrad γ (advHat k ω' p₁.1 p₁.2) (sVec k ω' p₁.1 p₁.2) - grad u,
          samplePolicyGrad γ (advHat k ω' p₂.1 p₂.2) (sVec k ω' p₂.1 p₂.2) - grad u⟫ ∂νc = 0) ∧
      (∀ i b r' c', ∫ ω', sampleFisherMatrix (sVec k ω' i b) r' c' ∂νc = F u r' c') ∧
      (∀ p₁ p₂ : ι × Fin B, p₁ ≠ p₂ → ∫ ω',
        ⟪matVec (sampleFisherMatrix (sVec k ω' p₁.1 p₁.2)) (wStar u) - matVec (F u) (wStar u),
          matVec (sampleFisherMatrix (sVec k ω' p₂.1 p₂.2)) (wStar u) -
            matVec (F u) (wStar u)⟫ ∂νc = 0) ∧
      (∀ p₁ p₂ p₃ p₄ : ι × Fin B, HasIsolatedIndex p₁ p₂ p₃ p₄ → ∫ ω',
        (frobInner (sampleFisherMatrix (sVec k ω' p₁.1 p₁.2) - F u)
            (sampleFisherMatrix (sVec k ω' p₂.1 p₂.2) - F u) *
          frobInner (sampleFisherMatrix (sVec k ω' p₃.1 p₃.2) - F u)
            (sampleFisherMatrix (sVec k ω' p₄.1 p₄.2) - F u)) ∂νc = 0)) := by
  intro prob θ advHat sVec reg Hseq gseq θ_run condLaw grad F wStar
  have hscore_cont : ∀ s a, Continuous (fun θ' ↦ score θ' s a) := fun s a ↦
    continuous_of_lip_norm hM0 fun θ₁ θ₂ ↦ hM θ₁ θ₂ s a
  have hstep_m : Measurable (fun p : EuclideanSpace ℝ (Fin d) × MdpRolloutBatch ι B S A ↦
      mdpRolloutStep P r γ G η score B T p.1 p.2) :=
    measurable_mdpRolloutStep P hr_meas γ G η hscore_meas hscore_cont B T
  have hbatch_m : Measurable (mdpBatchMeasure (ι := ι) P γ ρ π B) :=
    measurable_mdpBatchMeasure P hγ0 hγ1 ρ hπ_meas hgrad hG B
  have hbatch_prob : ∀ u, IsProbabilityMeasure (mdpBatchMeasure (ι := ι) P γ ρ π B u) :=
    isProbabilityMeasure_mdpBatchMeasure P hγ0 hγ1 ρ π hπ_meas B
  have hprob : IsProbabilityMeasure prob :=
    isProbabilityMeasure_markovPathMeasure hbatch_m hbatch_prob hstep_m θ0 K
  have hθ_eq : ∀ ω k, k ≤ K → θ_run ω k = θ ω k := by
    intro ω k hk
    induction k with
    | zero =>
      change fedNpgAdmmMultiStepRun _ _ _ _ _ θ0 0 = markovTraj _ θ0 ω 0
      rw [fedNpgAdmmMultiStepRun_zero, markovTraj_zero]
    | succ k ih =>
      have hk_lt : k < K := hk
      have hih : θ_run ω k = markovTraj (mdpRolloutStep P r γ G η score B T) θ0 ω k :=
        ih (Nat.le_of_lt hk_lt)
      change fedNpgAdmmMultiStepRun (Hseq ω) (gseq ω) (2 * G ^ 2) η T θ0 (k + 1) =
        markovTraj (mdpRolloutStep P r γ G η score B T) θ0 ω (k + 1)
      rw [fedNpgAdmmMultiStepRun_succ, markovTraj_succ_of_lt _ _ _ hk_lt]
      dsimp only [θ_run] at hih
      rw [hih]
      dsimp only [mdpRolloutStep]
      have hH : Hseq ω k = fun i ↦ agentEmpiricalFisher reg
          (fun _ i b ↦ score (markovTraj (mdpRolloutStep P r γ G η score B T) θ0 ω k)
            (ω ⟨k, hk_lt⟩ (i, b)).1.1 (ω ⟨k, hk_lt⟩ (i, b)).1.2) () i := by
        funext i
        dsimp only [Hseq]
        rw [agentEmpiricalFisher_def, agentEmpiricalFisher_def]
        congr 2; funext b
        dsimp only [sVec, mdpRolloutScore, mdpRolloutTraj]; simp [hk_lt]
      have hg : gseq ω k = fun i ↦ agentEmpiricalGrad γ
          (fun _ i b ↦ geomAdvantageEst r γ (ω ⟨k, hk_lt⟩ (i, b)).1.1
            (ω ⟨k, hk_lt⟩ (i, b)).1.2 (ω ⟨k, hk_lt⟩ (i, b)).2)
          (fun _ i b ↦ score (markovTraj (mdpRolloutStep P r γ G η score B T) θ0 ω k)
            (ω ⟨k, hk_lt⟩ (i, b)).1.1 (ω ⟨k, hk_lt⟩ (i, b)).1.2) () i := by
        funext i
        dsimp only [gseq]
        rw [agentEmpiricalGrad_def, agentEmpiricalGrad_def]
        congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
        dsimp only [advHat, sVec, mdpRolloutAdv, mdpRolloutScore, mdpRolloutTraj]
        simp [hk_lt]
      rw [hH, hg]
  have hadv_meas : ∀ k i b, Measurable (fun ω ↦ advHat k ω i b) := fun k i b ↦ by
    dsimp only [advHat, mdpRolloutAdv]
    by_cases hk : k < K
    · simp only [hk, ↓reduceDIte]
      exact (measurable_geomAdvantageEst hr_meas γ).comp
        ((measurable_pi_apply (i, b)).comp
          (measurable_pi_apply (⟨k, hk⟩ : Fin K)))
    · simp only [hk, ↓reduceDIte]; exact measurable_const
  have hadv : ∀ k ω i b, |advHat k ω i b| ≤ R / (1 - γ) := fun k ω i b ↦ by
    dsimp only [advHat, mdpRolloutAdv]
    split_ifs
    · exact abs_geomAdvantageEst_le hγ1 hr0 hrR _ _ _
    · rw [abs_zero]; exact div_nonneg (by
        obtain ⟨s₀⟩ := Measure.nonempty_of_neZero ρ
        obtain ⟨a₀, _⟩ := (π 0 s₀).support_nonempty
        exact (hr0 s₀ a₀).trans (hrR s₀ a₀)) (sub_pos.mpr hγ1).le
  have hscore_joint : Measurable
      (fun q : EuclideanSpace ℝ (Fin d) × (S × A) ↦ score q.1 q.2.1 q.2.2) :=
    measurable_uncurry_of_continuous_of_measurable
      (f := fun u (sa : S × A) ↦ score u sa.1 sa.2)
      (fun u ↦ measurable_uncurry_of_forall (hscore_meas u))
      fun sa ↦ hscore_cont sa.1 sa.2
  have hs_meas : ∀ k i b, Measurable (fun ω ↦ sVec k ω i b) := fun k i b ↦ by
    dsimp only [sVec, mdpRolloutScore]
    by_cases hk : k < K
    · simp only [hk, ↓reduceDIte]
      exact hscore_joint.comp ((measurable_markovTraj hstep_m θ0 K k).prodMk
        (measurable_fst.comp ((measurable_pi_apply (i, b)).comp
          (measurable_pi_apply (⟨k, hk⟩ : Fin K)))))
    · simp only [hk, ↓reduceDIte]; exact measurable_const
  have hs : ∀ k ω i b, ‖sVec k ω i b‖ ≤ G := fun k ω i b ↦ by
    dsimp only [sVec, mdpRolloutScore]
    split_ifs
    · exact hG _ _ _
    · rw [norm_zero]; exact hG_pos.le
  have hcond_prob : ∀ k ω, IsProbabilityMeasure (condLaw k ω) := fun k ω ↦
    isProbabilityMeasure_markovCondLaw hbatch_prob _ θ0 k ω
  have htower : ∀ k ∈ Finset.range K, ∀ (φ : EuclideanSpace ℝ (Fin d) →
        (ι → Fin B → ℝ) → (ι → Fin B → EuclideanSpace ℝ (Fin d)) → ℝ),
      Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
        (ι → Fin B → ℝ) × (ι → Fin B → EuclideanSpace ℝ (Fin d)) ↦ φ p.1 p.2.1 p.2.2) →
      ∀ Cbd C : ℝ, (∀ u a s, |φ u a s| ≤ Cbd) →
      (∀ ω, ∫ ω', φ (θ_run ω k) (advHat k ω') (sVec k ω') ∂(condLaw k ω) ≤ C) →
      ∫ ω, φ (θ_run ω k) (advHat k ω) (sVec k ω) ∂prob ≤ C := by
    intro k hk φ hφ_meas Cbd C hCbd hle
    have hk_lt : k < K := Finset.mem_range.mp hk
    let f : (Fin K → MdpRolloutBatch ι B S A) → ℝ := fun ω ↦
      φ (θ ω k) (advHat k ω) (sVec k ω)
    have hf_meas : Measurable f :=
      hφ_meas.comp ((measurable_markovTraj hstep_m θ0 K k).prodMk
        ((measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun b ↦ hadv_meas k i b).prodMk
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun b ↦ hs_meas k i b)))
    have hf_bd : ∀ ω, |f ω| ≤ Cbd := fun ω ↦ hCbd _ _ _
    have hpre : ∀ ω₁ ω₂ : Fin K → MdpRolloutBatch ι B S A,
        (∀ (j : ℕ) (hj : j < K), j ≤ k → ω₁ ⟨j, hj⟩ = ω₂ ⟨j, hj⟩) → f ω₁ = f ω₂ := by
      intro ω₁ ω₂ hω
      have hθ12 : θ ω₁ k = θ ω₂ k :=
        markovTraj_eq_of_prefix _ θ0 ω₁ ω₂ k hk_lt.le hk_lt.le
          fun j hj1 hj2 hjk ↦ hω j hj1 hjk.le
      have hadv12 : advHat k ω₁ = advHat k ω₂ := by
        ext i b
        dsimp only [advHat]
        rw [mdpRolloutAdv_of_lt r γ hk_lt, mdpRolloutAdv_of_lt r γ hk_lt,
          hω k hk_lt le_rfl]
      have hs12 : sVec k ω₁ = sVec k ω₂ := by
        ext i b
        dsimp only [sVec]
        rw [mdpRolloutScore_of_lt P r γ G η score hk_lt θ0,
          mdpRolloutScore_of_lt P r γ G η score hk_lt θ0]
        dsimp only [θ] at hθ12
        rw [hθ12, hω k hk_lt le_rfl]
      dsimp only [f]; rw [hθ12, hadv12, hs12]
    have hcond_f : ∀ ω, ∫ ω', f ω' ∂(condLaw k ω) ≤ C := fun ω ↦ by
      have heq_in : ∫ ω', f ω' ∂(condLaw k ω) =
          ∫ ω', φ (θ_run ω k) (advHat k ω') (sVec k ω') ∂(condLaw k ω) := by
        rw [integral_markovCondLaw_eq_update _ _ θ0 hk_lt ω hf_meas.stronglyMeasurable,
          integral_markovCondLaw_eq_update _ _ θ0 hk_lt ω
            (g := fun ω' ↦ φ (θ_run ω k) (advHat k ω') (sVec k ω'))]
        · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
          have hupd_θ : θ (Function.update ω ⟨k, hk_lt⟩ ξ) k = θ ω k :=
            markovTraj_update_of_le _ θ0 hk_lt le_rfl ω ξ
          dsimp only [f]
          rw [hupd_θ, hθ_eq ω k hk_lt.le]
        · exact (hφ_meas.comp (measurable_const.prodMk
            ((measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun b ↦
              hadv_meas k i b).prodMk
            (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun b ↦
              hs_meas k i b)))).stronglyMeasurable
      rw [heq_in]; exact hle ω
    have houter_eq : (fun ω ↦ φ (θ_run ω k) (advHat k ω) (sVec k ω)) = f := funext fun ω ↦ by
      dsimp only [f]; rw [hθ_eq ω k hk_lt.le]
    rw [houter_eq]
    exact markovPathMeasure_tower_le hbatch_m hbatch_prob hstep_m θ0 hk_lt hf_meas hf_bd
      hpre hcond_f
  have hcond : ∀ k ∈ Finset.range K, ∀ ω, let u := θ_run ω k; let νc := condLaw k ω
      (∀ i b, ∫ ω', samplePolicyGrad γ (advHat k ω' i b) (sVec k ω' i b) ∂νc = grad u) ∧
      (∀ p₁ p₂ : ι × Fin B, p₁ ≠ p₂ → ∫ ω',
        ⟪samplePolicyGrad γ (advHat k ω' p₁.1 p₁.2) (sVec k ω' p₁.1 p₁.2) - grad u,
          samplePolicyGrad γ (advHat k ω' p₂.1 p₂.2) (sVec k ω' p₂.1 p₂.2) - grad u⟫ ∂νc = 0) ∧
      (∀ i b r' c', ∫ ω', sampleFisherMatrix (sVec k ω' i b) r' c' ∂νc = F u r' c') ∧
      (∀ p₁ p₂ : ι × Fin B, p₁ ≠ p₂ → ∫ ω',
        ⟪matVec (sampleFisherMatrix (sVec k ω' p₁.1 p₁.2)) (wStar u) - matVec (F u) (wStar u),
          matVec (sampleFisherMatrix (sVec k ω' p₂.1 p₂.2)) (wStar u) -
            matVec (F u) (wStar u)⟫ ∂νc = 0) ∧
      (∀ p₁ p₂ p₃ p₄ : ι × Fin B, HasIsolatedIndex p₁ p₂ p₃ p₄ → ∫ ω',
        (frobInner (sampleFisherMatrix (sVec k ω' p₁.1 p₁.2) - F u)
            (sampleFisherMatrix (sVec k ω' p₂.1 p₂.2) - F u) *
          frobInner (sampleFisherMatrix (sVec k ω' p₃.1 p₃.2) - F u)
            (sampleFisherMatrix (sVec k ω' p₄.1 p₄.2) - F u)) ∂νc = 0) := by
    intro k hk ω u νc
    have hk_lt : k < K := Finset.mem_range.mp hk
    have hu_eq : u = θ ω k := hθ_eq ω k hk_lt.le
    let q : Measure ((S × A) × GeomAdvSample S A) := geomSampleMeasure P γ ρ (π u)
    have hq_prob : IsProbabilityMeasure q :=
      isProbabilityMeasure_geomSampleMeasure P hγ0 hγ1 ρ (π u) (hπ_meas u)
    have hvis_prob : IsProbabilityMeasure (visitationMeasure P γ ρ (π u)) :=
      isProbabilityMeasure_visitationMeasure P hγ0 hγ1 ρ (π u) (hπ_meas u)
    let φg : (S × A) × GeomAdvSample S A → EuclideanSpace ℝ (Fin d) := fun p ↦
      samplePolicyGrad γ (geomAdvantageEst r γ p.1.1 p.1.2 p.2) (score u p.1.1 p.1.2)
    let ΦF : (S × A) × GeomAdvSample S A → Matrix (Fin d) (Fin d) ℝ := fun p ↦
      sampleFisherMatrix (score u p.1.1 p.1.2)
    have hφg_meas : Measurable φg := by
      have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (1 - γ)⁻¹ • (p.1 • p.2)) :=
        (continuous_fst.smul continuous_snd).const_smul (1 - γ)⁻¹
      simp_rw [φg, samplePolicyGrad_def]
      exact hcont.measurable.comp ((measurable_geomAdvantageEst hr_meas γ).prodMk
        ((measurable_uncurry_of_forall (hscore_meas u)).comp measurable_fst))
    have hφg_bd : ∀ p, ‖φg p‖ ≤ G * R / (1 - γ) ^ 2 := fun p ↦
      norm_samplePolicyGrad_le hγ1 (abs_geomAdvantageEst_le hγ1 hr0 hrR _ _ _) (hG u _ _)
    have hΦF_meas : Measurable ΦF := Matrix.measurable_iff.mpr fun r' c' ↦ by
      simp_rw [ΦF, sampleFisherMatrix_def, Matrix.of_apply]
      have hs_u : Measurable (fun p : (S × A) × GeomAdvSample S A ↦ score u p.1.1 p.1.2) :=
        (measurable_uncurry_of_forall (hscore_meas u)).comp measurable_fst
      exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r').measurable.comp hs_u).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) c').measurable.comp hs_u)
    have hΦF_bd : ∀ p r' c', |ΦF p r' c'| ≤ G ^ 2 := fun p r' c' ↦
      abs_sampleFisherMatrix_apply_le (hG u _ _) r' c'
    have hmean_g : ∫ p, φg p ∂q = grad u := by
      rw [integral_geomSampleMeasure P hγ0 hγ1 ρ (π u) (hπ_meas u)
        hφg_meas.stronglyMeasurable hφg_bd]
      have hinner : ∀ sa : S × A,
          ∫ z, φg (sa, z) ∂(geomAdvantageMeasure P γ (π u) sa.1 sa.2) =
            (1 - γ)⁻¹ • (advantage P r γ (π u) sa.1 sa.2 • score u sa.1 sa.2) := fun sa ↦ by
        simp_rw [φg, samplePolicyGrad_def, integral_smul]
        rw [integral_smul_const (fun z ↦ geomAdvantageEst r γ sa.1 sa.2 z)
          (score u sa.1 sa.2),
          integral_geomAdvantageEst P hγ0 hγ1 hr0 hrR hr_meas (π u) (hπ_meas u) sa.1 sa.2]
      simp_rw [hinner]
      rw [integral_smul, ← policyGradFromVisitation_def, ← mdpPolicyGrad_def]
    have hmean_F : ∀ r' c', ∫ p, ΦF p r' c' ∂q = F u r' c' := fun r' c' ↦ by
      rw [integral_geomSampleMeasure P hγ0 hγ1 ρ (π u) (hπ_meas u)
        (f := fun p ↦ ΦF p r' c')
        ((Matrix.measurable_apply (i := r') (j := c')).comp hΦF_meas).stronglyMeasurable
        (fun p ↦ by simpa only [Real.norm_eq_abs] using hΦF_bd p r' c')]
      have hinner : ∀ sa : S × A,
          ∫ z : GeomAdvSample S A, ΦF (sa, z) r' c'
            ∂(geomAdvantageMeasure P γ (π u) sa.1 sa.2) =
            WithLp.ofLp (score u sa.1 sa.2) r' * WithLp.ofLp (score u sa.1 sa.2) c' :=
        fun sa ↦ by
          have := isProbabilityMeasure_geomAdvantageMeasure P hγ0 hγ1 (π u) (hπ_meas u) sa.1 sa.2
          simp [ΦF, sampleFisherMatrix_def]
      simp_rw [hinner]
      simp [F, fisherMatrix_def]
    have hΦFw_meas : Measurable (fun p ↦ matVec (ΦF p) (wStar u)) :=
      measurable_matVec.comp (hΦF_meas.prodMk measurable_const)
    have hΦFw_bd : ∀ p, ‖matVec (ΦF p) (wStar u)‖ ≤ G ^ 2 * ‖wStar u‖ := fun p ↦
      norm_matVec_sampleFisherMatrix_le (hG u _ _) (wStar u)
    have hmean_Fw : ∫ p, matVec (ΦF p) (wStar u) ∂q = matVec (F u) (wStar u) := by
      rw [integral_geomSampleMeasure P hγ0 hγ1 ρ (π u) (hπ_meas u)
        hΦFw_meas.stronglyMeasurable hΦFw_bd]
      have hinner : ∀ sa : S × A,
          ∫ z : GeomAdvSample S A, matVec (ΦF (sa, z)) (wStar u)
            ∂(geomAdvantageMeasure P γ (π u) sa.1 sa.2) =
            ⟪score u sa.1 sa.2, wStar u⟫ • score u sa.1 sa.2 := fun sa ↦ by
        have := isProbabilityMeasure_geomAdvantageMeasure P hγ0 hγ1 (π u) (hπ_meas u) sa.1 sa.2
        simp [ΦF, matVec_sampleFisherMatrix_eq]
      simp_rw [hinner]
      exact (matVec_fisherMatrix_eq (integrable_fisherMatrix_entry_of_forall
        (visitationMeasure P γ ρ (π u)) (hscore_meas u) (hG u)) (wStar u)).symm
    have hupd_adv : ∀ ξ : MdpRolloutBatch ι B S A, ∀ i b,
        advHat k (Function.update ω ⟨k, hk_lt⟩ ξ) i b =
          geomAdvantageEst r γ (ξ (i, b)).1.1 (ξ (i, b)).1.2 (ξ (i, b)).2 := fun ξ i b ↦ by
      dsimp only [advHat]
      rw [mdpRolloutAdv_of_lt r γ hk_lt, Function.update_self]
    have hupd_s : ∀ ξ : MdpRolloutBatch ι B S A, ∀ i b,
        sVec k (Function.update ω ⟨k, hk_lt⟩ ξ) i b =
          score u (ξ (i, b)).1.1 (ξ (i, b)).1.2 := fun ξ i b ↦ by
      dsimp only [sVec]
      rw [mdpRolloutScore_of_lt P r γ G η score hk_lt θ0, Function.update_self]
      dsimp only [mdpRolloutTraj]
      dsimp only [θ, mdpRolloutTraj] at hu_eq
      rw [markovTraj_update_of_le _ θ0 hk_lt le_rfl ω ξ, ← hu_eq]
    have htraj_eq : markovTraj (mdpRolloutStep P r γ G η score B T) θ0 ω k = u := hu_eq.symm
    have hstep_meas_eq : mdpBatchMeasure (ι := ι) P γ ρ π B
        (markovTraj (mdpRolloutStep P r γ G η score B T) θ0 ω k) =
        iidProdMeasure (κ := ι × Fin B) q := by
      rw [htraj_eq, mdpBatchMeasure_def]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i b
      have hm : Measurable (fun ω' ↦ samplePolicyGrad γ (advHat k ω' i b) (sVec k ω' i b)) := by
        have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
            (1 - γ)⁻¹ • (p.1 • p.2)) :=
          (continuous_fst.smul continuous_snd).const_smul (1 - γ)⁻¹
        simp_rw [samplePolicyGrad_def]
        exact hcont.measurable.comp ((hadv_meas k i b).prodMk (hs_meas k i b))
      rw [integral_markovCondLaw_eq_update _ _ θ0 hk_lt ω hm.stronglyMeasurable, hstep_meas_eq]
      simp_rw [hupd_adv, hupd_s]
      exact iidProdMeasure_unbiased_vec q hφg_meas hφg_bd hmean_g (i, b)
    · intro p₁ p₂ hne
      have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (1 - γ)⁻¹ • (p.1 • p.2)) :=
        (continuous_fst.smul continuous_snd).const_smul (1 - γ)⁻¹
      have hm1 : Measurable (fun ω' ↦ samplePolicyGrad γ
          (advHat k ω' p₁.1 p₁.2) (sVec k ω' p₁.1 p₁.2) - grad u) := by
        simp_rw [samplePolicyGrad_def]
        exact (hcont.measurable.comp ((hadv_meas k p₁.1 p₁.2).prodMk
          (hs_meas k p₁.1 p₁.2))).sub measurable_const
      have hm2 : Measurable (fun ω' ↦ samplePolicyGrad γ
          (advHat k ω' p₂.1 p₂.2) (sVec k ω' p₂.1 p₂.2) - grad u) := by
        simp_rw [samplePolicyGrad_def]
        exact (hcont.measurable.comp ((hadv_meas k p₂.1 p₂.2).prodMk
          (hs_meas k p₂.1 p₂.2))).sub measurable_const
      rw [integral_markovCondLaw_eq_update _ _ θ0 hk_lt ω
          (g := fun ω' ↦ ⟪samplePolicyGrad γ (advHat k ω' p₁.1 p₁.2) (sVec k ω' p₁.1 p₁.2) -
            grad u, samplePolicyGrad γ (advHat k ω' p₂.1 p₂.2) (sVec k ω' p₂.1 p₂.2) - grad u⟫)
          (continuous_inner.measurable.comp (hm1.prodMk hm2)).stronglyMeasurable,
        hstep_meas_eq]
      simp_rw [hupd_adv, hupd_s]
      exact iidProdMeasure_orth_vec q hφg_meas hφg_bd hmean_g hne
    · intro i b r' c'
      have hm : Measurable (fun ω' ↦ sampleFisherMatrix (sVec k ω' i b) r' c') := by
        simp_rw [sampleFisherMatrix_def, Matrix.of_apply]
        exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r').measurable.comp
            (hs_meas k i b)).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) c').measurable.comp (hs_meas k i b))
      rw [integral_markovCondLaw_eq_update _ _ θ0 hk_lt ω hm.stronglyMeasurable, hstep_meas_eq]
      simp_rw [hupd_s]
      exact iidProdMeasure_unbiased_mat q hΦF_meas hΦF_bd hmean_F (i, b) r' c'
    · intro p₁ p₂ hne
      have hmF : ∀ p : ι × Fin B, Measurable
          (fun ω' ↦ matVec (sampleFisherMatrix (sVec k ω' p.1 p.2)) (wStar u) -
            matVec (F u) (wStar u)) := fun p ↦ by
        have hFmat : Measurable (fun ω' ↦ sampleFisherMatrix (sVec k ω' p.1 p.2)) :=
          Matrix.measurable_iff.mpr fun r' c' ↦ by
            simp_rw [sampleFisherMatrix_def, Matrix.of_apply]
            exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r').measurable.comp
                (hs_meas k p.1 p.2)).mul
              ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) c').measurable.comp
                (hs_meas k p.1 p.2))
        exact (measurable_matVec.comp (hFmat.prodMk measurable_const)).sub measurable_const
      rw [integral_markovCondLaw_eq_update _ _ θ0 hk_lt ω
        (g := fun ω' ↦
          ⟪matVec (sampleFisherMatrix (sVec k ω' p₁.1 p₁.2)) (wStar u) - matVec (F u) (wStar u),
            matVec (sampleFisherMatrix (sVec k ω' p₂.1 p₂.2)) (wStar u) -
              matVec (F u) (wStar u)⟫)
        (continuous_inner.measurable.comp ((hmF p₁).prodMk (hmF p₂))).stronglyMeasurable,
        hstep_meas_eq]
      simp_rw [hupd_s]
      exact iidProdMeasure_orth_vec q hΦFw_meas hΦFw_bd hmean_Fw hne
    · intro p₁ p₂ p₃ p₄ hiso
      have hFentry : ∀ (p : ι × Fin B) (r' c' : Fin d), Measurable
          (fun ω' ↦ (sampleFisherMatrix (sVec k ω' p.1 p.2) - F u) r' c') := fun p r' c' ↦ by
        simp_rw [Matrix.sub_apply, sampleFisherMatrix_def, Matrix.of_apply]
        exact (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r').measurable.comp
            (hs_meas k p.1 p.2)).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) c').measurable.comp
            (hs_meas k p.1 p.2))).sub measurable_const
      have hfrob : ∀ a b : ι × Fin B, Measurable (fun ω' ↦
          frobInner (sampleFisherMatrix (sVec k ω' a.1 a.2) - F u)
            (sampleFisherMatrix (sVec k ω' b.1 b.2) - F u)) := fun a b ↦ by
        simp_rw [frobInner_def]
        exact Finset.measurable_fun_sum Finset.univ fun r' _ ↦
          Finset.measurable_fun_sum Finset.univ fun c' _ ↦
            (hFentry a r' c').mul (hFentry b r' c')
      rw [integral_markovCondLaw_eq_update _ _ θ0 hk_lt ω
        (g := fun ω' ↦
          frobInner (sampleFisherMatrix (sVec k ω' p₁.1 p₁.2) - F u)
            (sampleFisherMatrix (sVec k ω' p₂.1 p₂.2) - F u) *
          frobInner (sampleFisherMatrix (sVec k ω' p₃.1 p₃.2) - F u)
            (sampleFisherMatrix (sVec k ω' p₄.1 p₄.2) - F u))
        ((hfrob p₁ p₂).mul (hfrob p₃ p₄)).stronglyMeasurable, hstep_meas_eq]
      simp_rw [hupd_s]
      exact iidProdMeasure_fourth_moment_isolated_zero q hΦF_meas hΦF_bd hmean_F hiso
  exact ⟨hprob, hθ_eq, hadv_meas, hadv, hs_meas, hs, hcond_prob, htower, hcond⟩

/-- Theorem 4.3 & Table 1 sample complexity under
Assumptions 4.1–4.2 **alone** on arbitrary measurable state spaces `[MeasurableSpace S]`,
without exact-advantage oracles or external statistical-error/curvature hypotheses: on the
canonical `K`-round `N`-agent `B`-sample Markov rollout of multi-step `T`-inner-round
`FedNPG-ADMM` driven by geometric-horizon trajectory advantage estimates `geomAdvantageEst`,
choosing `K = O((1 - γ)⁻⁴ ε⁻¹)`, `B = O(N⁻¹ (1 - γ)⁻⁴ ε⁻¹)`, and
`T = O((G² / μ_F) log(1 / ((1 - γ) ε)))` yields expected stationary convergence `≤ ε` and linear
`1 / N` per-agent sample complexity. -/
theorem fednpg_admm_mdp_markov_rollout_sample_complexity
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    {r : S → A → ℝ} {M G R γ μF eps : ℝ}
    (hd : 1 ≤ d) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (hM0 : 0 ≤ M) (hG_pos : 0 < G) (hμF : 0 < μF) (heps : 0 < eps)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
    (hscore_meas : ∀ θ a, Measurable (fun s ↦ score θ s a))
    (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ)
    (hG : ∀ θ s a, ‖score θ s a‖ ≤ G)
    (hM : ∀ θ₁ θ₂ s a, ‖score θ₁ s a - score θ₂ s a‖ ≤ M * ‖θ₁ - θ₂‖)
    (hF_low : ∀ θ (v : EuclideanSpace ℝ (Fin d)),
      μF * ‖v‖ ^ 2 ≤ ⟪v, matVec (fisherMatrix (visitationMeasure P γ ρ (π θ)) (score θ)) v⟫)
    {K B T : ℕ} (hK_pos : 0 < K) (hB_pos : 0 < B)
    (θ0 : EuclideanSpace ℝ (Fin d))
    (hK_low : fedNpgAdmmMultiIterConst M G R γ μF / eps ≤ (K : ℝ))
    (hK_high : (K : ℝ) ≤ fedNpgAdmmMultiIterConst M G R γ μF / eps + 1)
    (hB_low : fedNpgAdmmMultiBatchConst G R μF / ((Fintype.card ι : ℝ) * (1 - γ) ^ 4 * eps) ≤
      (B : ℝ))
    (hB_high : (B : ℝ) ≤
      fedNpgAdmmMultiBatchConst G R μF / ((Fintype.card ι : ℝ) * (1 - γ) ^ 4 * eps) + 1)
    (hT_low : (72 * G ^ 2 / μF) *
      Real.log (max 1 (fedNpgAdmmInnerRoundsConst G R γ μF / eps)) ≤ (T : ℝ)) :
    let η := mdpMultiStepStepsize M G R γ μF
    let prob := mdpRolloutMeasure (ι := ι) P r γ G η ρ π score K B T θ0
    let θ := mdpRolloutTraj (ι := ι) P r γ G η score K B T θ0
    let grad := fun u ↦ mdpPolicyGrad P r γ ρ (π u) (score u)
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∫ ω, ‖grad (θ ω k)‖ ^ 2 ∂prob ≤ eps ∧
      (fedNpgAdmmTotalSamplesPerAgent K B : ℝ) ≤
        (fedNpgAdmmMultiIterConst M G R γ μF / eps + 1) *
          (fedNpgAdmmMultiBatchConst G R μF / ((Fintype.card ι : ℝ) * (1 - γ) ^ 4 * eps) + 1) := by
  intro η prob θ grad
  obtain ⟨hprob, hθ_eq, hadv_meas, hadv, hs_meas, hs, hcond_prob, htower, hcond⟩ :=
    mdpRollout_wire_setup (ι := ι) P hγ0 hγ1 hr0 hrR hr_meas hM0 hG_pos ρ hπ_meas hscore_meas
      hgrad hG hM (K := K) (B := B) (T := T) η θ0
  have hsamp := fednpg_admm_mdp_sample_complexity P hd hγ0 hγ1 hr0 hrR hr_meas hM0 hG_pos hμF ρ
    hπ_meas hscore_meas hgrad hG hM hF_low prob heps hK_pos hB_pos
    (mdpRolloutAdv (ι := ι) (S := S) (A := A) r γ (K := K) (B := B)) hadv_meas hadv
    (mdpRolloutScore (ι := ι) P r γ G η score K B T θ0) hs_meas hs θ0
    (markovCondLaw (mdpBatchMeasure (ι := ι) P γ ρ π B)
      (mdpRolloutStep P r γ G η score B T) θ0 (K := K))
    hcond_prob htower hcond hK_low hK_high hB_low hB_high hT_low
  have hsum_eq : (∑ k ∈ Finset.range K, ∫ ω, ‖grad (fedNpgAdmmMultiStepRun
      (fun k i ↦ agentEmpiricalFisher (dampedReg G (Fintype.card ι) B)
        (mdpRolloutScore (ι := ι) P r γ G η score K B T θ0 k) ω i)
      (fun k i ↦ agentEmpiricalGrad γ
        (mdpRolloutAdv (ι := ι) (S := S) (A := A) r γ (K := K) (B := B) k)
        (mdpRolloutScore (ι := ι) P r γ G η score K B T θ0 k) ω i)
      (2 * G ^ 2) η T θ0 k)‖ ^ 2 ∂prob) =
      ∑ k ∈ Finset.range K, ∫ ω, ‖grad (θ ω k)‖ ^ 2 ∂prob :=
    Finset.sum_congr rfl fun k hk ↦ integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      have hk_le : k ≤ K := Nat.le_of_lt (Finset.mem_range.mp hk)
      dsimp only [η] at hθ_eq ⊢
      exact congrArg (fun v ↦ ‖grad v‖ ^ 2) (hθ_eq ω k hk_le))
  exact ⟨hsum_eq ▸ hsamp.1, hsamp.2⟩

/-- End-to-end communication complexity bound for multi-step `T`-inner-round `FedNPG-ADMM`
on the canonical measurable-state Markov rollout with geometric-horizon advantage estimates:
requires `1 ≤ T` (without any vacuous `2 * T < 1 + d` hypothesis), proving expected stationary
convergence `≤ ε`, `O(d * T * (1 - γ)⁻⁴ * ε⁻¹)` total uplink scalars per agent, and
`0 < fedNpgAdmmTotalCommPerAgent K T d`. -/
theorem fednpg_admm_mdp_markov_rollout_multistep_comm_bound
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    {r : S → A → ℝ} {M G R γ μF eps : ℝ}
    (hd : 1 ≤ d) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (hM0 : 0 ≤ M) (hG_pos : 0 < G) (hμF : 0 < μF) (heps : 0 < eps)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
    (hscore_meas : ∀ θ a, Measurable (fun s ↦ score θ s a))
    (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ)
    (hG : ∀ θ s a, ‖score θ s a‖ ≤ G)
    (hM : ∀ θ₁ θ₂ s a, ‖score θ₁ s a - score θ₂ s a‖ ≤ M * ‖θ₁ - θ₂‖)
    (hF_low : ∀ θ (v : EuclideanSpace ℝ (Fin d)),
      μF * ‖v‖ ^ 2 ≤ ⟪v, matVec (fisherMatrix (visitationMeasure P γ ρ (π θ)) (score θ)) v⟫)
    {K B T : ℕ} (hK_pos : 0 < K) (hB_pos : 0 < B) (hT_pos : 1 ≤ T)
    (θ0 : EuclideanSpace ℝ (Fin d))
    (hK_low : fedNpgAdmmMultiIterConst M G R γ μF / eps ≤ (K : ℝ))
    (hK_high : (K : ℝ) ≤ fedNpgAdmmMultiIterConst M G R γ μF / eps + 1)
    (hB_low : fedNpgAdmmMultiBatchConst G R μF / ((Fintype.card ι : ℝ) * (1 - γ) ^ 4 * eps) ≤
      (B : ℝ))
    (hT_low : (72 * G ^ 2 / μF) *
      Real.log (max 1 (fedNpgAdmmInnerRoundsConst G R γ μF / eps)) ≤ (T : ℝ)) :
    let η := mdpMultiStepStepsize M G R γ μF
    let prob := mdpRolloutMeasure (ι := ι) P r γ G η ρ π score K B T θ0
    let θ := mdpRolloutTraj (ι := ι) P r γ G η score K B T θ0
    let grad := fun u ↦ mdpPolicyGrad P r γ ρ (π u) (score u)
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∫ ω, ‖grad (θ ω k)‖ ^ 2 ∂prob ≤ eps ∧
      (fedNpgAdmmTotalCommPerAgent K T d : ℝ) ≤ 2 * (T : ℝ) * (d : ℝ) *
        (fedNpgAdmmMultiIterConst M G R γ μF / eps + 1) ∧
      0 < fedNpgAdmmTotalCommPerAgent K T d := by
  intro η prob θ grad
  obtain ⟨hprob, hθ_eq, hadv_meas, hadv, hs_meas, hs, hcond_prob, htower, hcond⟩ :=
    mdpRollout_wire_setup (ι := ι) P hγ0 hγ1 hr0 hrR hr_meas hM0 hG_pos ρ hπ_meas hscore_meas
      hgrad hG hM (K := K) (B := B) (T := T) η θ0
  have hcomm := fednpg_admm_mdp_multistep_comm_bound P hd hγ0 hγ1 hr0 hrR hr_meas hM0 hG_pos hμF ρ
    hπ_meas hscore_meas hgrad hG hM hF_low prob heps hK_pos hB_pos hT_pos
    (mdpRolloutAdv (ι := ι) (S := S) (A := A) r γ (K := K) (B := B)) hadv_meas hadv
    (mdpRolloutScore (ι := ι) P r γ G η score K B T θ0) hs_meas hs θ0
    (markovCondLaw (mdpBatchMeasure (ι := ι) P γ ρ π B)
      (mdpRolloutStep P r γ G η score B T) θ0 (K := K))
    hcond_prob htower hcond hK_low hK_high hB_low hT_low
  have hsum_eq : (∑ k ∈ Finset.range K, ∫ ω, ‖grad (fedNpgAdmmMultiStepRun
      (fun k i ↦ agentEmpiricalFisher (dampedReg G (Fintype.card ι) B)
        (mdpRolloutScore (ι := ι) P r γ G η score K B T θ0 k) ω i)
      (fun k i ↦ agentEmpiricalGrad γ
        (mdpRolloutAdv (ι := ι) (S := S) (A := A) r γ (K := K) (B := B) k)
        (mdpRolloutScore (ι := ι) P r γ G η score K B T θ0 k) ω i)
      (2 * G ^ 2) η T θ0 k)‖ ^ 2 ∂prob) =
      ∑ k ∈ Finset.range K, ∫ ω, ‖grad (θ ω k)‖ ^ 2 ∂prob :=
    Finset.sum_congr rfl fun k hk ↦ integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      have hk_le : k ≤ K := Nat.le_of_lt (Finset.mem_range.mp hk)
      dsimp only [η] at hθ_eq ⊢
      exact congrArg (fun v ↦ ‖grad v‖ ^ 2) (hθ_eq ω k hk_le))
  exact ⟨hsum_eq ▸ hcomm.1, hcomm.2.1, hcomm.2.2⟩

end CanonicalMdpRollout

end Papers.arxiv_2310_19807
