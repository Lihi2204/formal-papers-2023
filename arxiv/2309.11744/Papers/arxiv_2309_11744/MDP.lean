module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Infinite
   Horizon Average Cost Optimality Criteria for Mean-Field Control", arXiv:2309.11744,
   https://arxiv.org/abs/2309.11744, DOI: https://doi.org/10.1137/23m1603649. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.LowerSemianalytic
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Kernel.Composition.Comp

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.LiminfLimsup

/-!
# General Markov Decision Processes, Trajectory Measures, and Cost Functionals

This module formalizes the general controlled Markov decision process (MDP) framework on state
space $Z$ and admissible action correspondence $U : Z \to \mathcal{P}(A)$, together with its
Ionescu–Tulcea trajectory measure and finite-horizon, discounted, and long-run average cost
functionals, following Bayraktar and Kara (`arXiv:2309.11744`, SICON 2024,
DOI `10.1137/23m1603649`):

1. **Policies and admissibility**: `HistoryPolicy`, `HistoryPolicy.ofKernel`,
   `HistoryPolicy.ofMarkov`, `HistoryPolicy.ofNonstationaryMarkov`, `IsAdmissiblePolicy`.
2. **Ionescu–Tulcea trajectory measure**: `policyInitMeasure`, `policyStepKernel`,
   `policyTrajMeasure`, marginal and Markov expectation lemmas, graph almost-sure admissibility
   `ae_mem_graph_policyTrajMeasure`, and stationary/nonstationary Markov reduction lemmas.
3. **Cost functionals and optimal value functions**: `finiteHorizonCost`, `discountedCost`,
   `averageCost`, `optFiniteHorizonCost`, `optDiscountedCost`, `optAverageCost`, and uniform
   boundedness / optimality bounds.

## Main declarations

- `Papers.arxiv_2309_11744.HistoryPolicy`, `Papers.arxiv_2309_11744.HistoryPolicy.ofKernel`,
  `Papers.arxiv_2309_11744.HistoryPolicy.ofMarkov`,
  `Papers.arxiv_2309_11744.HistoryPolicy.ofNonstationaryMarkov`,
  `Papers.arxiv_2309_11744.IsAdmissiblePolicy`.
- `Papers.arxiv_2309_11744.policyInitMeasure`, `Papers.arxiv_2309_11744.policyStepKernel`,
  `Papers.arxiv_2309_11744.policyTrajMeasure`,
  `Papers.arxiv_2309_11744.map_eval_zero_policyTrajMeasure`,
  `Papers.arxiv_2309_11744.map_eval_succ_fst_policyTrajMeasure`,
  `Papers.arxiv_2309_11744.integral_succ_fst_policyTrajMeasure`,
  `Papers.arxiv_2309_11744.integral_succ_policyTrajMeasure`,
  `Papers.arxiv_2309_11744.ae_mem_graph_policyTrajMeasure`.
- `Papers.arxiv_2309_11744.finiteHorizonCost`, `Papers.arxiv_2309_11744.discountedCost`,
  `Papers.arxiv_2309_11744.averageCost`, `Papers.arxiv_2309_11744.optFiniteHorizonCost`,
  `Papers.arxiv_2309_11744.optDiscountedCost`, `Papers.arxiv_2309_11744.optAverageCost`.

## Source correspondence

- Section 2: `HistoryPolicy`, `IsAdmissiblePolicy`,
  `policyTrajMeasure`, `averageCost`, `optAverageCost`.
- Section 2.3 and Section 3.2: `discountedCost`, `optDiscountedCost`.
- Section 4.1: `finiteHorizonCost`, `optFiniteHorizonCost`.

## Formalization Notes

None for the general MDP, trajectory measure, and cost definitions in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_11744

open Filter Finset MeasureTheory ProbabilityTheory Set Topology

/-! ### 1. History-Dependent Controlled-Correspondence Policies -/

section Policies

/-- A randomized history-dependent control policy on state space `Z` and action space `A`,
given by an initial action Markov kernel `init : Kernel Z A` and step Markov kernels
`step n : Kernel ((Finset.Iic n → Z × A) × Z) A` mapping the state-action history up to time
`n` and current state `z_{n+1}` to a law on `A`. -/
@[ext]
structure HistoryPolicy (Z A : Type*) [MeasurableSpace Z] [MeasurableSpace A] where
  /-- Initial action selection kernel given initial state `z₀`. -/
  init : ProbabilityTheory.Kernel Z A
  /-- Proof that `init` is a Markov kernel. -/
  instInit : ProbabilityTheory.IsMarkovKernel init
  /-- Step action selection kernel at time `n + 1` given history `h` up to time `n` and state
  `z_{n+1}`. -/
  step : (n : ℕ) → ProbabilityTheory.Kernel ((Finset.Iic n → Z × A) × Z) A
  /-- Proof that each `step n` is a Markov kernel. -/
  instStep : ∀ n, ProbabilityTheory.IsMarkovKernel (step n)

scoped[Papers.arxiv_2309_11744] attribute [instance] HistoryPolicy.instInit HistoryPolicy.instStep

variable {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]

/-- Stationary randomized Markov policy induced by a Markov kernel `γ : Kernel Z A`. -/
def HistoryPolicy.ofKernel (γ : ProbabilityTheory.Kernel Z A)
    [ProbabilityTheory.IsMarkovKernel γ] : HistoryPolicy Z A where
  init := γ
  instInit := inferInstance
  step _ := γ.comap Prod.snd measurable_snd
  instStep _ := inferInstance

@[simp, grind =]
lemma HistoryPolicy.ofKernel_init (γ : ProbabilityTheory.Kernel Z A)
    [ProbabilityTheory.IsMarkovKernel γ] :
    (HistoryPolicy.ofKernel γ).init = γ := by rfl

@[simp, grind =]
lemma HistoryPolicy.ofKernel_step (γ : ProbabilityTheory.Kernel Z A)
    [ProbabilityTheory.IsMarkovKernel γ] (n : ℕ) :
    (HistoryPolicy.ofKernel γ).step n = γ.comap Prod.snd measurable_snd := by rfl

/-- Stationary deterministic Markov policy induced by a measurable map `g : Z → A`. -/
def HistoryPolicy.ofMarkov (g : Z → A) (hg : Measurable g) : HistoryPolicy Z A :=
  HistoryPolicy.ofKernel (ProbabilityTheory.Kernel.deterministic g hg)

lemma HistoryPolicy.ofMarkov_def (g : Z → A) (hg : Measurable g) :
    HistoryPolicy.ofMarkov g hg =
      HistoryPolicy.ofKernel (ProbabilityTheory.Kernel.deterministic g hg) := by rfl

@[simp, grind =]
lemma HistoryPolicy.ofMarkov_init (g : Z → A) (hg : Measurable g) :
    (HistoryPolicy.ofMarkov g hg).init = ProbabilityTheory.Kernel.deterministic g hg := by rfl

@[simp, grind =]
lemma HistoryPolicy.ofMarkov_step (g : Z → A) (hg : Measurable g) (n : ℕ) :
    (HistoryPolicy.ofMarkov g hg).step n =
      (ProbabilityTheory.Kernel.deterministic g hg).comap Prod.snd measurable_snd := by rfl

/-- Nonstationary deterministic Markov policy induced by measurable maps `g : ℕ → Z → A`. -/
def HistoryPolicy.ofNonstationaryMarkov (g : ℕ → Z → A) (hg : ∀ n, Measurable (g n)) :
    HistoryPolicy Z A where
  init := ProbabilityTheory.Kernel.deterministic (g 0) (hg 0)
  instInit := inferInstance
  step n := ProbabilityTheory.Kernel.deterministic
    ((g (n + 1)) ∘ (Prod.snd : (Finset.Iic n → Z × A) × Z → Z))
    ((hg (n + 1)).comp measurable_snd)
  instStep _ := inferInstance

@[simp, grind =]
lemma HistoryPolicy.ofNonstationaryMarkov_init (g : ℕ → Z → A) (hg : ∀ n, Measurable (g n)) :
    (HistoryPolicy.ofNonstationaryMarkov g hg).init =
      ProbabilityTheory.Kernel.deterministic (g 0) (hg 0) := by rfl

@[simp, grind =]
lemma HistoryPolicy.ofNonstationaryMarkov_step (g : ℕ → Z → A) (hg : ∀ n, Measurable (g n))
    (n : ℕ) :
    (HistoryPolicy.ofNonstationaryMarkov g hg).step n =
      ProbabilityTheory.Kernel.deterministic
        ((g (n + 1)) ∘ (Prod.snd : (Finset.Iic n → Z × A) × Z → Z))
        ((hg (n + 1)).comp measurable_snd) := by rfl

/-- Equivalence between `HistoryPolicy.ofMarkov f hf` and the constant-in-time nonstationary
deterministic policy `HistoryPolicy.ofNonstationaryMarkov (fun _ ↦ f) (fun _ ↦ hf)`. -/
lemma HistoryPolicy.ofMarkov_eq_ofNonstationaryMarkov (f : Z → A) (hf : Measurable f) :
    HistoryPolicy.ofMarkov f hf =
      HistoryPolicy.ofNonstationaryMarkov (fun _ ↦ f) (fun _ ↦ hf) := by
  ext1
  · rfl
  · funext n
    ext p s hs
    rw [HistoryPolicy.ofMarkov_step, HistoryPolicy.ofNonstationaryMarkov_step,
      ProbabilityTheory.Kernel.comap_apply, ProbabilityTheory.Kernel.deterministic_apply hf p.2,
      ProbabilityTheory.Kernel.deterministic_apply (hf.comp measurable_snd) p]
    rfl

/-- A history-dependent policy `π` is admissible for `U : Z → Set A` if for every state `z` and
history `h`, the selected action lies in `U z` almost surely under `π.init z` and
`π.step n (h, z)`. -/
def IsAdmissiblePolicy (U : Z → Set A) (π : HistoryPolicy Z A) : Prop :=
  (∀ z, ∀ᵐ a ∂(π.init z), a ∈ U z) ∧ (∀ n h z, ∀ᵐ a ∂(π.step n (h, z)), a ∈ U z)

lemma isAdmissiblePolicy_def (U : Z → Set A) (π : HistoryPolicy Z A) :
    IsAdmissiblePolicy U π =
      ((∀ z, ∀ᵐ a ∂(π.init z), a ∈ U z) ∧
        (∀ n h z, ∀ᵐ a ∂(π.step n (h, z)), a ∈ U z)) := by rfl

@[simp, grind =]
lemma isAdmissiblePolicy_iff {U : Z → Set A} {π : HistoryPolicy Z A} :
    IsAdmissiblePolicy U π ↔
      (∀ z, ∀ᵐ a ∂(π.init z), a ∈ U z) ∧
        (∀ n h z, ∀ᵐ a ∂(π.step n (h, z)), a ∈ U z) := by rfl

/-- A stationary kernel policy `ofKernel γ` is admissible iff `γ z` concentrates on `U z` a.s.
for every `z`. -/
lemma isAdmissiblePolicy_ofKernel {U : Z → Set A} {γ : ProbabilityTheory.Kernel Z A}
    [ProbabilityTheory.IsMarkovKernel γ] (hγ : ∀ z, ∀ᵐ a ∂(γ z), a ∈ U z) :
    IsAdmissiblePolicy U (HistoryPolicy.ofKernel γ) :=
  ⟨hγ, fun _ _ z ↦ by
    simpa [HistoryPolicy.ofKernel_step, ProbabilityTheory.Kernel.comap_apply] using hγ z⟩

/-- A stationary deterministic Markov policy `ofMarkov g hg` on a space with measurable
singletons is admissible whenever `g z ∈ U z` for all `z`. -/
lemma isAdmissiblePolicy_ofMarkov [MeasurableSingletonClass A] {U : Z → Set A} {g : Z → A}
    (hg : Measurable g) (hgU : ∀ z, g z ∈ U z) :
    IsAdmissiblePolicy U (HistoryPolicy.ofMarkov g hg) :=
  isAdmissiblePolicy_ofKernel fun z ↦ by
    rw [ProbabilityTheory.Kernel.deterministic_apply hg z, ae_dirac_eq]
    exact hgU z

/-- A stationary deterministic Markov policy `ofMarkov g hg` is admissible whenever each fiber
`U z` is measurable and `g z ∈ U z` for all `z`. -/
lemma isAdmissiblePolicy_ofMarkov_of_measurableSet {U : Z → Set A}
    (hU : ∀ z, MeasurableSet (U z)) {g : Z → A} (hg : Measurable g) (hgU : ∀ z, g z ∈ U z) :
    IsAdmissiblePolicy U (HistoryPolicy.ofMarkov g hg) :=
  isAdmissiblePolicy_ofKernel fun z ↦ by
    rw [ProbabilityTheory.Kernel.deterministic_apply hg z]
    exact (ae_dirac_iff (hU z)).2 (hgU z)

/-- A nonstationary deterministic Markov policy `ofNonstationaryMarkov g hg` on a space with
measurable singletons is admissible whenever `g n z ∈ U z` for all `n, z`. -/
lemma isAdmissiblePolicy_ofNonstationaryMarkov [MeasurableSingletonClass A] {U : Z → Set A}
    {g : ℕ → Z → A} (hg : ∀ n, Measurable (g n)) (hgU : ∀ n z, g n z ∈ U z) :
    IsAdmissiblePolicy U (HistoryPolicy.ofNonstationaryMarkov g hg) := by
  refine ⟨fun z ↦ ?_, fun n h z ↦ ?_⟩
  · rw [HistoryPolicy.ofNonstationaryMarkov_init,
      ProbabilityTheory.Kernel.deterministic_apply (hg 0) z, ae_dirac_eq]
    exact hgU 0 z
  · rw [HistoryPolicy.ofNonstationaryMarkov_step,
      ProbabilityTheory.Kernel.deterministic_apply ((hg (n + 1)).comp measurable_snd) (h, z),
      ae_dirac_eq]
    exact hgU (n + 1) z

/-- A nonstationary deterministic Markov policy `ofNonstationaryMarkov g hg` is admissible
whenever each fiber `U z` is measurable and `g n z ∈ U z` for all `n, z`. -/
lemma isAdmissiblePolicy_ofNonstationaryMarkov_of_measurableSet {U : Z → Set A}
    (hU : ∀ z, MeasurableSet (U z)) {g : ℕ → Z → A} (hg : ∀ n, Measurable (g n))
    (hgU : ∀ n z, g n z ∈ U z) :
    IsAdmissiblePolicy U (HistoryPolicy.ofNonstationaryMarkov g hg) := by
  refine ⟨fun z ↦ ?_, fun n h z ↦ ?_⟩
  · rw [HistoryPolicy.ofNonstationaryMarkov_init,
      ProbabilityTheory.Kernel.deterministic_apply (hg 0) z]
    exact (ae_dirac_iff (hU z)).2 (hgU 0 z)
  · rw [HistoryPolicy.ofNonstationaryMarkov_step,
      ProbabilityTheory.Kernel.deterministic_apply ((hg (n + 1)).comp measurable_snd) (h, z)]
    exact (ae_dirac_iff (hU z)).2 (hgU (n + 1) z)

end Policies

/-! ### 2. Ionescu–Tulcea Trajectory Measure and Markov Expectation Lemmas -/

section TrajectoryMeasure

variable {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]

/-- Bound the absolute value of a probability-measure integral by a pointwise uniform bound. -/
lemma abs_integral_le_of_bound {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {f : α → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂ν| ≤ C := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm f).trans ?_
  calc
    ∫ x, ‖f x‖ ∂ν ≤ ∫ _ : α, C ∂ν :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const C) (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hf x)
    _ = C := by simp

/-- Initial joint state-action distribution `(δ_{z₀}) ⊗ π.init(z₀)` on `Z × A`. -/
def policyInitMeasure (π : HistoryPolicy Z A) (z₀ : Z) : Measure (Z × A) :=
  (Measure.dirac z₀).prod (π.init z₀)

lemma policyInitMeasure_def (π : HistoryPolicy Z A) (z₀ : Z) :
    policyInitMeasure π z₀ = (Measure.dirac z₀).prod (π.init z₀) := by rfl

instance instIsProbabilityMeasure_policyInitMeasure (π : HistoryPolicy Z A) (z₀ : Z) :
    IsProbabilityMeasure (policyInitMeasure π z₀) := by
  rw [policyInitMeasure_def]; infer_instance

/-- One-step Ionescu–Tulcea transition kernel from state-action history up to time `n` to the
state-action pair `(z_{n+1}, a_{n+1})`. -/
def policyStepKernel (η : ProbabilityTheory.Kernel (Z × A) Z) (π : HistoryPolicy Z A) (n : ℕ) :
    ProbabilityTheory.Kernel (Finset.Iic n → Z × A) (Z × A) :=
  (η.comap (fun h : Finset.Iic n → Z × A ↦ h ⟨n, Finset.mem_Iic.2 le_rfl⟩)
    (measurable_pi_apply _)) ⊗ₖ π.step n

lemma policyStepKernel_def (η : ProbabilityTheory.Kernel (Z × A) Z) (π : HistoryPolicy Z A)
    (n : ℕ) :
    policyStepKernel η π n =
      (η.comap (fun h : Finset.Iic n → Z × A ↦ h ⟨n, Finset.mem_Iic.2 le_rfl⟩)
        (measurable_pi_apply _)) ⊗ₖ π.step n := by rfl

instance instIsMarkovKernel_policyStepKernel (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (π : HistoryPolicy Z A) (n : ℕ) :
    ProbabilityTheory.IsMarkovKernel (policyStepKernel η π n) := by
  rw [policyStepKernel_def]; infer_instance

/-- First marginal of `policyStepKernel η π n` equals `η` evaluated at the last pair `h n`. -/
lemma policyStepKernel_map_fst (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (π : HistoryPolicy Z A) (n : ℕ)
    (h : Finset.Iic n → Z × A) :
    (policyStepKernel η π n h).map Prod.fst = η (h ⟨n, Finset.mem_Iic.2 le_rfl⟩) := by
  change (policyStepKernel η π n).fst h = η (h ⟨n, Finset.mem_Iic.2 le_rfl⟩)
  rw [policyStepKernel_def, ProbabilityTheory.Kernel.fst_compProd,
    ProbabilityTheory.Kernel.comap_apply]

/-- Disintegrated expectation against `policyStepKernel η π n h` for bounded measurable
functions `φ : Z × A → ℝ`. -/
lemma integral_policyStepKernel (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (π : HistoryPolicy Z A) (n : ℕ)
    (h : Finset.Iic n → Z × A) {φ : Z × A → ℝ} (hφ_meas : Measurable φ) {C : ℝ}
    (hφ_bdd : ∀ p, |φ p| ≤ C) :
    ∫ p, φ p ∂(policyStepKernel η π n h) =
      ∫ z', ∫ a', φ (z', a') ∂(π.step n (h, z')) ∂(η (h ⟨n, Finset.mem_Iic.2 le_rfl⟩)) := by
  have h_int : Integrable φ (policyStepKernel η π n h) :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable C
      (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hφ_bdd p)
  rw [policyStepKernel_def] at h_int ⊢
  rw [ProbabilityTheory.integral_compProd h_int, ProbabilityTheory.Kernel.comap_apply]

/-- Ionescu–Tulcea trajectory probability measure on `ℕ → Z × A` starting from `z₀` under
transition kernel `η` and history policy `π`. -/
def policyTrajMeasure (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (π : HistoryPolicy Z A) (z₀ : Z) :
    Measure (ℕ → Z × A) :=
  ProbabilityTheory.Kernel.trajMeasure (policyInitMeasure π z₀) (policyStepKernel η π)

lemma policyTrajMeasure_def (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (π : HistoryPolicy Z A) (z₀ : Z) :
    policyTrajMeasure η π z₀ =
      ProbabilityTheory.Kernel.trajMeasure (policyInitMeasure π z₀) (policyStepKernel η π) := by
  rfl

instance instIsProbabilityMeasure_policyTrajMeasure (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (π : HistoryPolicy Z A) (z₀ : Z) :
    IsProbabilityMeasure (policyTrajMeasure η π z₀) := by
  rw [policyTrajMeasure_def]; infer_instance

/-- Law of `(ω 0)` under `policyTrajMeasure η π z₀` equals `policyInitMeasure π z₀`. -/
lemma map_eval_zero_policyTrajMeasure (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (π : HistoryPolicy Z A) (z₀ : Z) :
    (policyTrajMeasure η π z₀).map (fun ω ↦ ω 0) = policyInitMeasure π z₀ := by
  let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Z × A)
  have hmap0 : (policyTrajMeasure η π z₀).map (Preorder.frestrictLe (π := fun _ ↦ Z × A) 0) =
      (policyInitMeasure π z₀).map e.symm := by
    rw [policyTrajMeasure_def, ProbabilityTheory.Kernel.trajMeasure,
      Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
      ProbabilityTheory.Kernel.traj_map_frestrictLe,
      ProbabilityTheory.Kernel.partialTraj_le le_rfl,
      Measure.deterministic_comp_eq_map]
    rw [show (Preorder.frestrictLe₂ (π := fun _ ↦ Z × A) (a := 0) (b := 0) le_rfl) = id from
      funext fun x ↦ funext fun _ ↦ rfl, Measure.map_id]
  have h0_eq : (fun ω : ℕ → Z × A ↦ ω 0) =
      ⇑e ∘ Preorder.frestrictLe (π := fun _ ↦ Z × A) 0 := rfl
  rw [h0_eq, ← Measure.map_map e.measurable (Preorder.measurable_frestrictLe 0),
    hmap0, Measure.map_map e.measurable e.symm.measurable]
  rw [show (⇑e ∘ ⇑e.symm) = id from funext fun x ↦ e.apply_symm_apply x, Measure.map_id]

/-- Law of `(ω 0).1` under `policyTrajMeasure η π z₀` is `Measure.dirac z₀`. -/
lemma map_eval_zero_fst_policyTrajMeasure (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (π : HistoryPolicy Z A) (z₀ : Z) :
    (policyTrajMeasure η π z₀).map (fun ω ↦ (ω 0).1) = Measure.dirac z₀ := by
  change (policyTrajMeasure η π z₀).map (Prod.fst ∘ (fun ω ↦ ω 0)) = Measure.dirac z₀
  rw [← Measure.map_map measurable_fst (measurable_pi_apply 0), map_eval_zero_policyTrajMeasure,
    policyInitMeasure_def]
  exact Measure.fst_prod

/-- Expectation of a bounded measurable function `φ : Z × A → ℝ` at time `0`. -/
lemma integral_eval_zero_policyTrajMeasure (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (π : HistoryPolicy Z A) (z₀ : Z)
    {φ : Z × A → ℝ} (hφ_meas : Measurable φ) {C : ℝ} (hφ_bdd : ∀ p, |φ p| ≤ C) :
    ∫ ω, φ (ω 0) ∂(policyTrajMeasure η π z₀) = ∫ a, φ (z₀, a) ∂(π.init z₀) := by
  have hφ_int : Integrable φ (policyInitMeasure π z₀) :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable C
      (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hφ_bdd p)
  rw [← integral_map (measurable_pi_apply 0).aemeasurable hφ_meas.aestronglyMeasurable,
    map_eval_zero_policyTrajMeasure, policyInitMeasure_def]
  rw [MeasureTheory.integral_prod φ (by simpa [policyInitMeasure_def] using hφ_int)]
  exact integral_dirac' (fun z ↦ ∫ a, φ (z, a) ∂(π.init z₀)) z₀
    hφ_meas.stronglyMeasurable.integral_prod_right'

/-- Expectation of a measurable function `ψ : Z → ℝ` of the initial state `z₀` equals `ψ z₀`. -/
lemma integral_eval_zero_fst_policyTrajMeasure (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (π : HistoryPolicy Z A) (z₀ : Z)
    {ψ : Z → ℝ} (hψ_meas : Measurable ψ) :
    ∫ ω, ψ (ω 0).1 ∂(policyTrajMeasure η π z₀) = ψ z₀ := by
  rw [← integral_map (φ := fun ω : ℕ → Z × A ↦ (ω 0).1)
      (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable hψ_meas.aestronglyMeasurable,
    map_eval_zero_fst_policyTrajMeasure]
  exact integral_dirac' ψ z₀ hψ_meas.stronglyMeasurable

/-- Expectation of a lower semianalytic function `ψ : Z → ℝ` of the initial state `z₀` equals
`ψ z₀`. -/
lemma integral_eval_zero_fst_policyTrajMeasure_of_isLowerSemianalytic
    [TopologicalSpace Z] [T2Space Z] [OpensMeasurableSpace Z]
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    (π : HistoryPolicy Z A) (z₀ : Z) {ψ : Z → ℝ} (hψ_lsa : IsLowerSemianalytic ψ) :
    ∫ ω, ψ (ω 0).1 ∂(policyTrajMeasure η π z₀) = ψ z₀ := by
  have hms : MeasurableSingletonClass Z := ⟨fun _ ↦ isClosed_singleton.measurableSet⟩
  rw [← integral_map (φ := fun ω : ℕ → Z × A ↦ (ω 0).1)
      (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable]
  · rw [map_eval_zero_fst_policyTrajMeasure]
    exact integral_dirac ψ z₀
  · rw [map_eval_zero_fst_policyTrajMeasure]
    exact hψ_lsa.aestronglyMeasurable _

/-- Pushforward law of the state `(ω (t + 1)).1` under `policyTrajMeasure η π z₀` equals the
kernel bind of `η` against the time-`t` state-action law `(ω t)`. -/
lemma map_eval_succ_fst_policyTrajMeasure (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (π : HistoryPolicy Z A) (z₀ : Z) (t : ℕ) :
    (policyTrajMeasure η π z₀).map (fun ω ↦ (ω (t + 1)).1) =
      ((policyTrajMeasure η π z₀).map (fun ω ↦ ω t)).bind η := by
  have h1 : (fun ω : ℕ → Z × A ↦ (ω (t + 1)).1) =
      (Prod.fst ∘ Prod.snd) ∘ (fun ω ↦ (Preorder.frestrictLe t ω, ω (t + 1))) := rfl
  have h_traj :=
    ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ ↦ Z × A) (μ₀ := policyInitMeasure π z₀) (κ := policyStepKernel η π) (a := t)
  rw [← policyTrajMeasure_def] at h_traj
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), ← h_traj,
    ← Measure.map_map measurable_fst measurable_snd, ← Measure.snd, Measure.snd_compProd,
    Measure.map_comp _ _ measurable_fst,
    ← Measure.deterministic_comp_eq_map (Preorder.measurable_frestrictLe t),
    Measure.comp_assoc]
  have h_comp :
      (ProbabilityTheory.Kernel.map (policyStepKernel η π t) Prod.fst) ∘ₖ
          (ProbabilityTheory.Kernel.deterministic
            (Preorder.frestrictLe (π := fun _ ↦ Z × A) t) (Preorder.measurable_frestrictLe t)) =
        η.comap (fun ω : ℕ → Z × A ↦ ω t) (measurable_pi_apply t) := by
    ext ω s hs
    rw [ProbabilityTheory.Kernel.comp_apply' _ _ _ hs,
      ProbabilityTheory.Kernel.lintegral_deterministic' _
        (ProbabilityTheory.Kernel.measurable_coe _ hs),
      ProbabilityTheory.Kernel.map_apply _ measurable_fst, policyStepKernel_map_fst,
      ProbabilityTheory.Kernel.comap_apply]
    rfl
  change ((ProbabilityTheory.Kernel.map (policyStepKernel η π t) Prod.fst) ∘ₖ
    (ProbabilityTheory.Kernel.deterministic (Preorder.frestrictLe t)
      (Preorder.measurable_frestrictLe t))) ∘ₘ (policyTrajMeasure η π z₀) =
    η ∘ₘ ((policyTrajMeasure η π z₀).map (fun ω ↦ ω t))
  rw [h_comp, ← ProbabilityTheory.Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map]

/-- Integrability of the kernel-integrated value function `p ↦ ∫ z', ψ z' ∂(η p)` against the
time-`t` state-action law. -/
lemma integrable_kernel_map_succ (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (π : HistoryPolicy Z A) (z₀ : Z) (t : ℕ)
    {ψ : Z → ℝ}
    (h_int : Integrable ψ ((policyTrajMeasure η π z₀).map (fun ω ↦ (ω (t + 1)).1))) :
    Integrable (fun p : Z × A ↦ ∫ z', ψ z' ∂(η p))
      ((policyTrajMeasure η π z₀).map (fun ω ↦ ω t)) := by
  let μ := policyTrajMeasure η π z₀
  have h_bind_eq :
      (η ∘ₖ ProbabilityTheory.Kernel.const Unit (μ.map (fun ω ↦ ω t))) () =
        μ.map (fun ω ↦ (ω (t + 1)).1) := by
    rw [← Measure.comp_eq_comp_const_apply, map_eval_succ_fst_policyTrajMeasure]
  have h_int_comp :
      Integrable ψ ((η ∘ₖ ProbabilityTheory.Kernel.const Unit (μ.map (fun ω ↦ ω t))) ()) := by
    rwa [h_bind_eq]
  simpa only [ProbabilityTheory.Kernel.const_apply] using h_int_comp.integral_comp

private lemma integral_succ_fst_policyTrajMeasure_of_bound (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (π : HistoryPolicy Z A) (z₀ : Z) (t : ℕ)
    {ψ : Z → ℝ} (hψ_asm : AEStronglyMeasurable ψ
      ((policyTrajMeasure η π z₀).map (fun ω ↦ (ω (t + 1)).1)))
    {C : ℝ} (hψ_bdd : ∀ z, |ψ z| ≤ C) :
    ∫ ω, ψ (ω (t + 1)).1 ∂(policyTrajMeasure η π z₀) =
      ∫ ω, ∫ z', ψ z' ∂(η (ω t)) ∂(policyTrajMeasure η π z₀) := by
  let μ := policyTrajMeasure η π z₀
  have h_int_map : Integrable ψ (μ.map (fun ω ↦ (ω (t + 1)).1)) :=
    Integrable.of_bound hψ_asm C
      (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hψ_bdd z)
  have h_bind_eq :
      (η ∘ₖ ProbabilityTheory.Kernel.const Unit (μ.map (fun ω ↦ ω t))) () =
        μ.map (fun ω ↦ (ω (t + 1)).1) := by
    rw [← Measure.comp_eq_comp_const_apply, map_eval_succ_fst_policyTrajMeasure]
  have h_int_comp :
      Integrable ψ ((η ∘ₖ ProbabilityTheory.Kernel.const Unit (μ.map (fun ω ↦ ω t))) ()) := by
    rwa [h_bind_eq]
  have h_ker_int := integrable_kernel_map_succ η π z₀ t h_int_map
  rw [← integral_map (φ := fun ω : ℕ → Z × A ↦ (ω (t + 1)).1)
      (measurable_fst.comp (measurable_pi_apply (t + 1))).aemeasurable hψ_asm,
    ← h_bind_eq, ProbabilityTheory.Kernel.integral_comp h_int_comp,
    ProbabilityTheory.Kernel.const_apply,
    integral_map (measurable_pi_apply t).aemeasurable h_ker_int.aestronglyMeasurable]

/-- One-step Markov expectation identity for bounded measurable state functions `ψ : Z → ℝ`. -/
lemma integral_succ_fst_policyTrajMeasure (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (π : HistoryPolicy Z A) (z₀ : Z) (t : ℕ)
    {ψ : Z → ℝ} (hψ_meas : Measurable ψ) {C : ℝ} (hψ_bdd : ∀ z, |ψ z| ≤ C) :
    ∫ ω, ψ (ω (t + 1)).1 ∂(policyTrajMeasure η π z₀) =
      ∫ ω, ∫ z', ψ z' ∂(η (ω t)) ∂(policyTrajMeasure η π z₀) :=
  integral_succ_fst_policyTrajMeasure_of_bound η π z₀ t
    hψ_meas.aestronglyMeasurable hψ_bdd

/-- One-step Markov expectation identity for bounded lower semianalytic state functions `ψ`. -/
lemma integral_succ_fst_policyTrajMeasure_of_isLowerSemianalytic
    [TopologicalSpace Z] [T2Space Z] [OpensMeasurableSpace Z]
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    (π : HistoryPolicy Z A) (z₀ : Z) (t : ℕ) {ψ : Z → ℝ} (hψ_lsa : IsLowerSemianalytic ψ)
    {C : ℝ} (hψ_bdd : ∀ z, |ψ z| ≤ C) :
    ∫ ω, ψ (ω (t + 1)).1 ∂(policyTrajMeasure η π z₀) =
      ∫ ω, ∫ z', ψ z' ∂(η (ω t)) ∂(policyTrajMeasure η π z₀) :=
  integral_succ_fst_policyTrajMeasure_of_bound η π z₀ t
    (hψ_lsa.aestronglyMeasurable _) hψ_bdd

/-- Disintegrated expectation at time `t + 1` for bounded measurable state-action functions
`φ : Z × A → ℝ`. -/
lemma integral_succ_policyTrajMeasure (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (π : HistoryPolicy Z A) (z₀ : Z) (t : ℕ)
    {φ : Z × A → ℝ} (hφ_meas : Measurable φ) {C : ℝ} (hφ_bdd : ∀ p, |φ p| ≤ C) :
    ∫ ω, φ (ω (t + 1)) ∂(policyTrajMeasure η π z₀) =
      ∫ ω, ∫ z', ∫ a', φ (z', a') ∂(π.step t (Preorder.frestrictLe t ω, z')) ∂(η (ω t))
        ∂(policyTrajMeasure η π z₀) := by
  let μ := policyTrajMeasure η π z₀
  have h_traj :=
    ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ ↦ Z × A) (μ₀ := policyInitMeasure π z₀) (κ := policyStepKernel η π) (a := t)
  rw [← policyTrajMeasure_def] at h_traj
  have h_int_pair : Integrable (fun p : (Finset.Iic t → Z × A) × (Z × A) ↦ φ p.2)
      (μ.map (Preorder.frestrictLe t) ⊗ₘ policyStepKernel η π t) :=
    Integrable.of_bound (hφ_meas.comp measurable_snd).aestronglyMeasurable C
      (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hφ_bdd p.2)
  have h_step_int : Integrable (fun h ↦ ∫ za, φ za ∂(policyStepKernel η π t h))
      (μ.map (Preorder.frestrictLe t)) :=
    Integrable.of_bound hφ_meas.stronglyMeasurable.integral_kernel.aestronglyMeasurable C
      (Eventually.of_forall fun h ↦ by
        simpa [Real.norm_eq_abs] using abs_integral_le_of_bound (policyStepKernel η π t h) hφ_bdd)
  rw [← integral_map (by fun_prop) (hφ_meas.comp measurable_snd).aestronglyMeasurable
    (φ := fun ω : ℕ → Z × A ↦ (Preorder.frestrictLe t ω, ω (t + 1))) (f := fun p ↦ φ p.2)]
  rw [← h_traj, Measure.integral_compProd h_int_pair,
    integral_map (Preorder.measurable_frestrictLe t).aemeasurable h_step_int.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  exact integral_policyStepKernel η π t (Preorder.frestrictLe t ω) hφ_meas hφ_bdd

/-- Under an admissible policy `π` for a graph-measurable correspondence `U`, the trajectory
`(ω t)` lies in `SetValuedMap.graph U` almost surely at every time `t`. -/
lemma ae_mem_graph_policyTrajMeasure {U : Z → Set A}
    (hU : MeasurableSet (SetValuedMap.graph U)) (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] {π : HistoryPolicy Z A} (hπ : IsAdmissiblePolicy U π)
    (z₀ : Z) (t : ℕ) :
    ∀ᵐ ω ∂(policyTrajMeasure η π z₀), (ω t).2 ∈ U (ω t).1 := by
  let μ := policyTrajMeasure η π z₀
  cases t with
  | zero =>
    have h_zero : ∀ᵐ p ∂(policyInitMeasure π z₀), p.2 ∈ U p.1 := by
      rw [policyInitMeasure_def, Measure.ae_prod_iff_ae_ae hU]
      have h_meas_z : MeasurableSet {z : Z | ∀ᵐ a ∂(π.init z₀), a ∈ U z} := by
        have h_eq : {z : Z | ∀ᵐ a ∂(π.init z₀), a ∈ U z} =
            (fun z ↦ (π.init z₀) (Prod.mk z ⁻¹' (SetValuedMap.graph U)ᶜ)) ⁻¹' {0} := by
          ext z; simp [ae_iff]; rfl
        rw [h_eq]
        exact (measurable_measure_prodMk_left hU.compl) (measurableSet_singleton 0)
      exact (ae_dirac_iff h_meas_z).2 (hπ.1 z₀)
    have h_map : ∀ᵐ p ∂(μ.map (fun ω ↦ ω 0)), p.2 ∈ U p.1 := by
      rwa [map_eval_zero_policyTrajMeasure]
    exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h_map
  | succ n =>
    have h_traj :=
      ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ : ℕ ↦ Z × A) (μ₀ := policyInitMeasure π z₀) (κ := policyStepKernel η π)
        (a := n)
    have hp_meas : MeasurableSet
        {p : (Finset.Iic n → Z × A) × (Z × A) | p.2.2 ∈ U p.2.1} :=
      measurable_snd hU
    have h_comp : ∀ᵐ p ∂(μ.map (Preorder.frestrictLe n) ⊗ₘ policyStepKernel η π n),
        p.2.2 ∈ U p.2.1 := by
      rw [Measure.ae_compProd_iff hp_meas]
      refine Eventually.of_forall fun h ↦ ?_
      rw [policyStepKernel_def, ProbabilityTheory.Kernel.ae_compProd_iff hU]
      exact Eventually.of_forall fun z ↦ hπ.2 n h z
    rw [← policyTrajMeasure_def] at h_traj
    rw [h_traj] at h_comp
    exact ae_of_ae_map
      ((Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))).aemeasurable
      h_comp

/-- Under a nonstationary deterministic Markov policy `ofNonstationaryMarkov g hg`, the
time-`t` joint law of `(ω t)` is the graph pushforward of the time-`t` state marginal. -/
lemma map_eval_policyTrajMeasure_ofNonstationaryMarkov (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (g : ℕ → Z → A) (hg : ∀ n, Measurable (g n))
    (z₀ : Z) (t : ℕ) :
    (policyTrajMeasure η (HistoryPolicy.ofNonstationaryMarkov g hg) z₀).map (fun ω ↦ ω t) =
      ((policyTrajMeasure η (HistoryPolicy.ofNonstationaryMarkov g hg) z₀).map
        (fun ω ↦ (ω t).1)).map (fun z ↦ (z, g t z)) := by
  let π := HistoryPolicy.ofNonstationaryMarkov g hg
  let μ := policyTrajMeasure η π z₀
  cases t with
  | zero =>
    rw [map_eval_zero_policyTrajMeasure, map_eval_zero_fst_policyTrajMeasure, policyInitMeasure_def,
      HistoryPolicy.ofNonstationaryMarkov_init,
      ProbabilityTheory.Kernel.deterministic_apply (hg 0) z₀, Measure.dirac_prod_dirac]
    exact (Measure.map_dirac' (f := fun z ↦ (z, g 0 z)) (measurable_id.prodMk (hg 0)) z₀).symm
  | succ n =>
    have h_traj :=
      ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ : ℕ ↦ Z × A) (μ₀ := policyInitMeasure π z₀) (κ := policyStepKernel η π)
        (a := n)
    rw [← policyTrajMeasure_def] at h_traj
    have h_map_prod : Measurable (fun z : Z ↦ (z, g (n + 1) z)) :=
      measurable_id.prodMk (hg (n + 1))
    have h_step : policyStepKernel η π n =
        (η.comap (fun h : Finset.Iic n → Z × A ↦ h ⟨n, Finset.mem_Iic.2 le_rfl⟩)
          (measurable_pi_apply _)).map (fun z ↦ (z, g (n + 1) z)) := by
      ext h s hs
      rw [policyStepKernel_def, HistoryPolicy.ofNonstationaryMarkov_step,
        ProbabilityTheory.Kernel.map_apply' _ h_map_prod h hs,
        ProbabilityTheory.Kernel.compProd_apply hs, ProbabilityTheory.Kernel.comap_apply,
        ← lintegral_indicator_one (h_map_prod hs)]
      congr 1 with z
      rw [ProbabilityTheory.Kernel.deterministic_apply ((hg (n + 1)).comp measurable_snd) (h, z)]
      change Measure.dirac (g (n + 1) z) (Prod.mk z ⁻¹' s) =
        ((fun z' ↦ (z', g (n + 1) z')) ⁻¹' s).indicator 1 z
      classical
      rw [Measure.dirac_apply' (g (n + 1) z) (measurable_prodMk_left hs)]
      simp [Set.indicator_apply]
    have h_left : μ.map (fun ω ↦ ω (n + 1)) =
        (policyStepKernel η π n) ∘ₘ (μ.map (Preorder.frestrictLe n)) := by
      have h_eq : μ.map (fun ω ↦ ω (n + 1)) =
          (μ.map (fun ω : ℕ → Z × A ↦ (Preorder.frestrictLe n ω, ω (n + 1)))).map Prod.snd := by
        rw [Measure.map_map measurable_snd (by fun_prop)]
        rfl
      rw [h_eq, ← h_traj, ← Measure.snd, Measure.snd_compProd]
    have h_fst_map : μ.map (fun ω ↦ (ω (n + 1)).1) =
        (η.comap (fun h : Finset.Iic n → Z × A ↦ h ⟨n, Finset.mem_Iic.2 le_rfl⟩)
          (measurable_pi_apply _)) ∘ₘ (μ.map (Preorder.frestrictLe n)) := by
      change μ.map (Prod.fst ∘ fun ω ↦ ω (n + 1)) = _
      rw [← Measure.map_map measurable_fst (measurable_pi_apply (n + 1)), h_left,
        Measure.map_comp _ _ measurable_fst]
      have h_fst_step : ProbabilityTheory.Kernel.map (policyStepKernel η π n) Prod.fst =
          η.comap (fun h : Finset.Iic n → Z × A ↦ h ⟨n, Finset.mem_Iic.2 le_rfl⟩)
            (measurable_pi_apply _) := by
        ext h
        rw [ProbabilityTheory.Kernel.map_apply _ measurable_fst, policyStepKernel_map_fst,
          ProbabilityTheory.Kernel.comap_apply]
      rw [h_fst_step]
    rw [h_left, h_step, ← ProbabilityTheory.Kernel.deterministic_comp_eq_map h_map_prod,
      ← Measure.comp_assoc, Measure.deterministic_comp_eq_map, h_fst_map]

/-- Under a stationary deterministic Markov policy `ofMarkov f hf`, the time-`t` joint law of
`(ω t)` is the graph pushforward of the time-`t` state marginal. -/
lemma map_eval_policyTrajMeasure_ofMarkov (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (f : Z → A) (hf : Measurable f) (z₀ : Z) (t : ℕ) :
    (policyTrajMeasure η (HistoryPolicy.ofMarkov f hf) z₀).map (fun ω ↦ ω t) =
      ((policyTrajMeasure η (HistoryPolicy.ofMarkov f hf) z₀).map
        (fun ω ↦ (ω t).1)).map (fun z ↦ (z, f z)) := by
  rw [HistoryPolicy.ofMarkov_eq_ofNonstationaryMarkov f hf]
  exact map_eval_policyTrajMeasure_ofNonstationaryMarkov η (fun _ ↦ f) (fun _ ↦ hf) z₀ t

/-- Reduction of a bounded state-action expectation at time `t` under a nonstationary
deterministic Markov policy `ofNonstationaryMarkov g hg`. -/
lemma integral_eval_ofNonstationaryMarkov_of_bound (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (g : ℕ → Z → A) (hg : ∀ n, Measurable (g n))
    (z₀ : Z) (t : ℕ) {F : Z × A → ℝ}
    (hF_asm : AEStronglyMeasurable F
      ((policyTrajMeasure η (HistoryPolicy.ofNonstationaryMarkov g hg) z₀).map (fun ω ↦ ω t)))
    {C : ℝ} (hF_bdd : ∀ p, |F p| ≤ C) :
    ∫ ω, F (ω t) ∂(policyTrajMeasure η (HistoryPolicy.ofNonstationaryMarkov g hg) z₀) =
      ∫ ω, F ((ω t).1, g t (ω t).1)
        ∂(policyTrajMeasure η (HistoryPolicy.ofNonstationaryMarkov g hg) z₀) := by
  let μ := policyTrajMeasure η (HistoryPolicy.ofNonstationaryMarkov g hg) z₀
  have hF_int : Integrable F (μ.map (fun ω ↦ ω t)) :=
    Integrable.of_bound hF_asm C
      (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hF_bdd p)
  rw [map_eval_policyTrajMeasure_ofNonstationaryMarkov η g hg z₀ t] at hF_int
  have hF_z : Integrable (fun z ↦ F (z, g t z)) (μ.map (fun ω ↦ (ω t).1)) :=
    (integrable_map_measure hF_int.aestronglyMeasurable
      (measurable_id.prodMk (hg t)).aemeasurable).mp hF_int
  calc
    ∫ ω, F (ω t) ∂μ = ∫ p, F p ∂(μ.map (fun ω ↦ ω t)) :=
      (integral_map (measurable_pi_apply t).aemeasurable hF_asm).symm
    _ = ∫ z, F (z, g t z) ∂(μ.map (fun ω ↦ (ω t).1)) := by
      rw [map_eval_policyTrajMeasure_ofNonstationaryMarkov η g hg z₀ t]
      exact integral_map (measurable_id.prodMk (hg t)).aemeasurable
        hF_int.aestronglyMeasurable
    _ = ∫ ω, F ((ω t).1, g t (ω t).1) ∂μ :=
      integral_map (measurable_fst.comp (measurable_pi_apply t)).aemeasurable
        hF_z.aestronglyMeasurable

/-- Disintegration of a bounded measurable state-action expectation at time `t` under a
stationary randomized Markov policy `ofKernel γ`. -/
lemma integral_eval_ofKernel (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (γ : ProbabilityTheory.Kernel Z A)
    [ProbabilityTheory.IsMarkovKernel γ] (z₀ : Z) (t : ℕ)
    {φ : Z × A → ℝ} (hφ_meas : Measurable φ) {C : ℝ} (hφ_bdd : ∀ p, |φ p| ≤ C) :
    ∫ ω, φ (ω t) ∂(policyTrajMeasure η (HistoryPolicy.ofKernel γ) z₀) =
      ∫ ω, ∫ a, φ ((ω t).1, a) ∂(γ (ω t).1)
        ∂(policyTrajMeasure η (HistoryPolicy.ofKernel γ) z₀) := by
  let π := HistoryPolicy.ofKernel γ
  let ψ : Z → ℝ := fun z ↦ ∫ a, φ (z, a) ∂(γ z)
  have hψ_meas : Measurable ψ :=
    (hφ_meas.stronglyMeasurable.integral_kernel_prod_right' (κ := γ)).measurable
  have hψ_bdd : ∀ z, |ψ z| ≤ C := fun z ↦ abs_integral_le_of_bound (γ z) fun a ↦ hφ_bdd (z, a)
  cases t with
  | zero =>
    rw [integral_eval_zero_policyTrajMeasure η π z₀ hφ_meas hφ_bdd,
      integral_eval_zero_fst_policyTrajMeasure η π z₀ hψ_meas]
    rfl
  | succ n =>
    rw [integral_succ_policyTrajMeasure η π z₀ n hφ_meas hφ_bdd,
      integral_succ_fst_policyTrajMeasure η π z₀ n hψ_meas hψ_bdd]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ integral_congr_ae
      (Eventually.of_forall fun z' ↦ ?_))
    simp only [π, HistoryPolicy.ofKernel_step, ProbabilityTheory.Kernel.comap_apply, ψ]

end TrajectoryMeasure

/-! ### 3. Cost Functionals and Optimal Value Functions -/

section CostFunctionals

variable {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]

/-- Finite-horizon expected total cost over horizon `T` starting from `z₀` under policy `π`. -/
def finiteHorizonCost (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (k : Z → A → ℝ) (π : HistoryPolicy Z A)
    (T : ℕ) (z₀ : Z) : ℝ :=
  ∑ t ∈ Finset.range T, ∫ ω, k (ω t).1 (ω t).2 ∂(policyTrajMeasure η π z₀)

lemma finiteHorizonCost_def (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (k : Z → A → ℝ) (π : HistoryPolicy Z A)
    (T : ℕ) (z₀ : Z) :
    finiteHorizonCost η k π T z₀ =
      ∑ t ∈ Finset.range T, ∫ ω, k (ω t).1 (ω t).2 ∂(policyTrajMeasure η π z₀) := by rfl

/-- Infinite-horizon `β`-discounted expected cost starting from `z₀` under policy `π`. -/
def discountedCost (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (k : Z → A → ℝ) (π : HistoryPolicy Z A)
    (β : ℝ) (z₀ : Z) : ℝ :=
  ∑' t : ℕ, β ^ t * ∫ ω, k (ω t).1 (ω t).2 ∂(policyTrajMeasure η π z₀)

lemma discountedCost_def (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (k : Z → A → ℝ) (π : HistoryPolicy Z A)
    (β : ℝ) (z₀ : Z) :
    discountedCost η k π β z₀ =
      ∑' t : ℕ, β ^ t * ∫ ω, k (ω t).1 (ω t).2 ∂(policyTrajMeasure η π z₀) := by rfl

/-- Infinite-horizon average expected cost `limsup_{T → ∞} T⁻¹ J_T(z₀, π)`. -/
def averageCost (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (k : Z → A → ℝ) (π : HistoryPolicy Z A)
    (z₀ : Z) : ℝ :=
  Filter.limsup (fun T : ℕ ↦ (T : ℝ)⁻¹ * finiteHorizonCost η k π T z₀) Filter.atTop

lemma averageCost_def (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (k : Z → A → ℝ) (π : HistoryPolicy Z A) (z₀ : Z) :
    averageCost η k π z₀ =
      Filter.limsup (fun T : ℕ ↦ (T : ℝ)⁻¹ * finiteHorizonCost η k π T z₀) Filter.atTop := by
  rfl

/-- Optimal `T`-horizon value function over admissible policies for `U`. -/
def optFiniteHorizonCost (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (k : Z → A → ℝ) (T : ℕ) (z₀ : Z) : ℝ :=
  ⨅ π : {π : HistoryPolicy Z A // IsAdmissiblePolicy U π}, finiteHorizonCost η k π.1 T z₀

lemma optFiniteHorizonCost_def (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (k : Z → A → ℝ) (T : ℕ) (z₀ : Z) :
    optFiniteHorizonCost U η k T z₀ =
      ⨅ π : {π : HistoryPolicy Z A // IsAdmissiblePolicy U π},
        finiteHorizonCost η k π.1 T z₀ := by rfl

/-- Optimal `β`-discounted value function over admissible policies for `U`. -/
def optDiscountedCost (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (k : Z → A → ℝ) (β : ℝ) (z₀ : Z) : ℝ :=
  ⨅ π : {π : HistoryPolicy Z A // IsAdmissiblePolicy U π}, discountedCost η k π.1 β z₀

lemma optDiscountedCost_def (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (k : Z → A → ℝ) (β : ℝ) (z₀ : Z) :
    optDiscountedCost U η k β z₀ =
      ⨅ π : {π : HistoryPolicy Z A // IsAdmissiblePolicy U π},
        discountedCost η k π.1 β z₀ := by rfl

/-- Optimal infinite-horizon average cost over admissible policies for `U`. -/
def optAverageCost (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (k : Z → A → ℝ) (z₀ : Z) : ℝ :=
  ⨅ π : {π : HistoryPolicy Z A // IsAdmissiblePolicy U π}, averageCost η k π.1 z₀

lemma optAverageCost_def (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (k : Z → A → ℝ) (z₀ : Z) :
    optAverageCost U η k z₀ =
      ⨅ π : {π : HistoryPolicy Z A // IsAdmissiblePolicy U π}, averageCost η k π.1 z₀ := by rfl

private lemma nonneg_of_abs_le_traj (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] (π : HistoryPolicy Z A) (z₀ : Z)
    {k : Z → A → ℝ} {Ck : ℝ} (hk_bdd : ∀ z a, |k z a| ≤ Ck) : 0 ≤ Ck := by
  have : Nonempty (ℕ → Z × A) := nonempty_of_isProbabilityMeasure (policyTrajMeasure η π z₀)
  obtain ⟨ω⟩ := this
  exact (abs_nonneg _).trans (hk_bdd (ω 0).1 (ω 0).2)

/-- Uniform bound `|finiteHorizonCost η k π T z₀| ≤ T * Ck` when `|k| ≤ Ck`. -/
lemma abs_finiteHorizonCost_le (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] {k : Z → A → ℝ} {Ck : ℝ} (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    (π : HistoryPolicy Z A) (T : ℕ) (z₀ : Z) :
    |finiteHorizonCost η k π T z₀| ≤ (T : ℝ) * Ck := by
  rw [finiteHorizonCost_def]
  calc
    |∑ t ∈ Finset.range T, ∫ ω, k (ω t).1 (ω t).2 ∂(policyTrajMeasure η π z₀)|
      ≤ ∑ t ∈ Finset.range T, |∫ ω, k (ω t).1 (ω t).2 ∂(policyTrajMeasure η π z₀)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ Finset.range T, Ck := Finset.sum_le_sum fun t _ ↦
        abs_integral_le_of_bound (policyTrajMeasure η π z₀) fun ω ↦ hk_bdd (ω t).1 (ω t).2
    _ = (T : ℝ) * Ck := by simp

/-- Summability of the `β`-discounted stage-cost series for `0 ≤ β < 1` and bounded `k`. -/
lemma summable_discountedCost (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] {k : Z → A → ℝ} {Ck : ℝ} (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    (π : HistoryPolicy Z A) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (z₀ : Z) :
    Summable fun t : ℕ ↦ β ^ t * ∫ ω, k (ω t).1 (ω t).2 ∂(policyTrajMeasure η π z₀) := by
  refine Summable.of_norm_bounded (g := fun t : ℕ ↦ Ck * β ^ t)
    ((summable_geometric_of_lt_one hβ₀ hβ₁).mul_left Ck) fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (abs_integral_le_of_bound (policyTrajMeasure η π z₀) fun ω ↦ hk_bdd (ω t).1 (ω t).2)
    (pow_nonneg hβ₀ t)

/-- Uniform bound `|discountedCost η k π β z₀| ≤ Ck / (1 - β)` for `0 ≤ β < 1`. -/
lemma abs_discountedCost_le (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] {k : Z → A → ℝ} {Ck : ℝ} (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    (π : HistoryPolicy Z A) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (z₀ : Z) :
    |discountedCost η k π β z₀| ≤ Ck / (1 - β) := by
  rw [discountedCost_def, ← Real.norm_eq_abs]
  have h_summ := summable_discountedCost η hk_bdd π hβ₀ hβ₁ z₀
  have h_geo := (summable_geometric_of_lt_one hβ₀ hβ₁).mul_left Ck
  have h_norm := h_summ.norm.tsum_le_tsum (fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (abs_integral_le_of_bound (policyTrajMeasure η π z₀) fun ω ↦ hk_bdd (ω t).1 (ω t).2)
      (pow_nonneg hβ₀ t)) h_geo
  refine (norm_tsum_le_tsum_norm h_summ.norm).trans (h_norm.trans ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one hβ₀ hβ₁, div_eq_mul_inv]

/-- Uniform bound `|T⁻¹ * finiteHorizonCost η k π T z₀| ≤ Ck` when `|k| ≤ Ck`. -/
lemma abs_finiteHorizonCost_div_le (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] {k : Z → A → ℝ} {Ck : ℝ} (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    (π : HistoryPolicy Z A) (T : ℕ) (z₀ : Z) :
    |(T : ℝ)⁻¹ * finiteHorizonCost η k π T z₀| ≤ Ck := by
  rcases eq_or_ne T 0 with rfl | hT
  · simpa [finiteHorizonCost_def] using nonneg_of_abs_le_traj η π z₀ hk_bdd
  · have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hT_pos.le)]
    calc
      (T : ℝ)⁻¹ * |finiteHorizonCost η k π T z₀|
        ≤ (T : ℝ)⁻¹ * ((T : ℝ) * Ck) :=
          mul_le_mul_of_nonneg_left (abs_finiteHorizonCost_le η hk_bdd π T z₀)
            (inv_nonneg.mpr hT_pos.le)
      _ = Ck := by field_simp [hT_pos.ne']

/-- Upper boundedness of the finite-horizon Cesàro averages along `Filter.atTop`. -/
lemma isBoundedUnder_le_finiteHorizonCost_div (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] {k : Z → A → ℝ} {Ck : ℝ} (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    (π : HistoryPolicy Z A) (z₀ : Z) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun T : ℕ ↦ (T : ℝ)⁻¹ * finiteHorizonCost η k π T z₀) :=
  ⟨Ck, eventually_atTop.2 ⟨0, fun T _ ↦
    (abs_le.mp (abs_finiteHorizonCost_div_le η hk_bdd π T z₀)).2⟩⟩

/-- Lower boundedness of the finite-horizon Cesàro averages along `Filter.atTop`. -/
lemma isBoundedUnder_ge_finiteHorizonCost_div (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] {k : Z → A → ℝ} {Ck : ℝ} (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    (π : HistoryPolicy Z A) (z₀ : Z) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun T : ℕ ↦ (T : ℝ)⁻¹ * finiteHorizonCost η k π T z₀) :=
  ⟨-Ck, eventually_atTop.2 ⟨0, fun T _ ↦
    (abs_le.mp (abs_finiteHorizonCost_div_le η hk_bdd π T z₀)).1⟩⟩

/-- Uniform bound `|averageCost η k π z₀| ≤ Ck` when `|k| ≤ Ck`. -/
lemma abs_averageCost_le (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] {k : Z → A → ℝ} {Ck : ℝ} (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    (π : HistoryPolicy Z A) (z₀ : Z) :
    |averageCost η k π z₀| ≤ Ck := by
  rw [averageCost_def, abs_le]
  refine ⟨le_limsup_of_frequently_le (Eventually.frequently (eventually_atTop.2 ⟨0, fun T _ ↦
      (abs_le.mp (abs_finiteHorizonCost_div_le η hk_bdd π T z₀)).1⟩))
      (isBoundedUnder_le_finiteHorizonCost_div η hk_bdd π z₀),
    limsup_le_of_le (isBoundedUnder_ge_finiteHorizonCost_div η hk_bdd π z₀).isCoboundedUnder_le
      (eventually_atTop.2 ⟨0, fun T _ ↦
        (abs_le.mp (abs_finiteHorizonCost_div_le η hk_bdd π T z₀)).2⟩)⟩

/-- Lower boundedness of the set of finite-horizon costs over admissible policies. -/
lemma bddBelow_range_finiteHorizonCost (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] {k : Z → A → ℝ} {Ck : ℝ} (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    (T : ℕ) (z₀ : Z) :
    BddBelow (Set.range fun π : {π : HistoryPolicy Z A // IsAdmissiblePolicy U π} ↦
      finiteHorizonCost η k π.1 T z₀) :=
  ⟨-((T : ℝ) * Ck), by
    rintro _ ⟨π, rfl⟩
    exact (abs_le.mp (abs_finiteHorizonCost_le η hk_bdd π.1 T z₀)).1⟩

/-- Lower boundedness of the set of discounted costs over admissible policies. -/
lemma bddBelow_range_discountedCost (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] {k : Z → A → ℝ} {Ck : ℝ} (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (z₀ : Z) :
    BddBelow (Set.range fun π : {π : HistoryPolicy Z A // IsAdmissiblePolicy U π} ↦
      discountedCost η k π.1 β z₀) :=
  ⟨-(Ck / (1 - β)), by
    rintro _ ⟨π, rfl⟩
    exact (abs_le.mp (abs_discountedCost_le η hk_bdd π.1 hβ₀ hβ₁ z₀)).1⟩

/-- Lower boundedness of the set of average costs over admissible policies. -/
lemma bddBelow_range_averageCost (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z)
    [ProbabilityTheory.IsMarkovKernel η] {k : Z → A → ℝ} {Ck : ℝ} (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    (z₀ : Z) :
    BddBelow (Set.range fun π : {π : HistoryPolicy Z A // IsAdmissiblePolicy U π} ↦
      averageCost η k π.1 z₀) :=
  ⟨-Ck, by
    rintro _ ⟨π, rfl⟩
    exact (abs_le.mp (abs_averageCost_le η hk_bdd π.1 z₀)).1⟩

lemma optFiniteHorizonCost_le_of_isAdmissiblePolicy {U : Z → Set A}
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} {Ck : ℝ} (hk_bdd : ∀ z a, |k z a| ≤ Ck) {π : HistoryPolicy Z A}
    (hπ : IsAdmissiblePolicy U π) (T : ℕ) (z₀ : Z) :
    optFiniteHorizonCost U η k T z₀ ≤ finiteHorizonCost η k π T z₀ :=
  ciInf_le (bddBelow_range_finiteHorizonCost U η hk_bdd T z₀) ⟨π, hπ⟩

lemma optDiscountedCost_le_of_isAdmissiblePolicy {U : Z → Set A}
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} {Ck : ℝ} (hk_bdd : ∀ z a, |k z a| ≤ Ck) {π : HistoryPolicy Z A}
    (hπ : IsAdmissiblePolicy U π) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (z₀ : Z) :
    optDiscountedCost U η k β z₀ ≤ discountedCost η k π β z₀ :=
  ciInf_le (bddBelow_range_discountedCost U η hk_bdd hβ₀ hβ₁ z₀) ⟨π, hπ⟩

lemma optAverageCost_le_of_isAdmissiblePolicy {U : Z → Set A}
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} {Ck : ℝ} (hk_bdd : ∀ z a, |k z a| ≤ Ck) {π : HistoryPolicy Z A}
    (hπ : IsAdmissiblePolicy U π) (z₀ : Z) :
    optAverageCost U η k z₀ ≤ averageCost η k π z₀ :=
  ciInf_le (bddBelow_range_averageCost U η hk_bdd z₀) ⟨π, hπ⟩

end CostFunctionals

end Papers.arxiv_2309_11744
