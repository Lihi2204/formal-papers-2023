module

/- Source paper attribution (adapted work):
M. N. M. van Lieshout, "Optimal decision rules for marked point process models",
arXiv:2309.03752 (v1, 2023-09-07), https://arxiv.org/abs/2309.03752.
Copyright © 2023 M. N. M. van Lieshout.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Sec. 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Borel-Space Markov Decision Processes with Finite State-Dependent Actions

This module formalizes discrete-time Markov decision processes on measurable state and action
spaces `(X, A)` with finite state-dependent feasible action sets `feasibleActions : X → Finset A`,
Markov state transition kernel `trans : Kernel (X × A) X`, and real one-step reward function
`reward : X → A → ℝ`.

Using `ProbabilityTheory.Kernel.trajMeasure`, we construct the infinite-horizon state-action
trajectory law `trajLaw` under any randomized history-dependent policy (`RandPolicy`), prove its
one-step Markovian shift decomposition `lintegral_trajLaw_shift`, and establish the dynamic
programming theorems of Bertsekas and Shreve (*Stochastic Optimal Control: The Discrete Time Case*,
Chapter 9) invoked in `arXiv:2309.03752v1`: Markov policy sufficiency, dynamic programming value
iteration convergence, the Bellman optimality equation, the stationary policy optimality criterion,
and existence of an optimal deterministic stationary policy under uniformly bounded optimal values.

## Main declarations

* `Papers.arxiv_2309_03752.History`,
  `Papers.arxiv_2309_03752.RandPolicy`,
  `Papers.arxiv_2309_03752.MarkovPolicy`,
  `Papers.arxiv_2309_03752.StationaryPolicy`: histories and admissible policy classes.
* `Papers.arxiv_2309_03752.trajLaw`,
  `Papers.arxiv_2309_03752.lintegral_trajLaw_shift`: Ionescu–Tulcea trajectory measure
  and one-step shift theorem.
* `Papers.arxiv_2309_03752.ennrealPolicyValue`,
  `Papers.arxiv_2309_03752.policyValue`,
  `Papers.arxiv_2309_03752.ennrealOptValue`,
  `Papers.arxiv_2309_03752.optValue`: discounted expected rewards and optimal values.
* `Papers.arxiv_2309_03752.ennrealBellmanOp`,
  `Papers.arxiv_2309_03752.ennrealDpIter`,
  `Papers.arxiv_2309_03752.bellmanOp`,
  `Papers.arxiv_2309_03752.dpIter`: Bellman operators and value-iteration sequences.
* `Papers.arxiv_2309_03752.ennrealOptValue_eq_iSup_markovPolicy`,
  `Papers.arxiv_2309_03752.iSup_ennrealDpIter_eq_ennrealOptValue`,
  `Papers.arxiv_2309_03752.ennrealOptValue_eq_ennrealBellmanOp`,
  `Papers.arxiv_2309_03752.ennrealPolicyValue_stationaryPolicy_eq_ennrealOptValue_iff`
  and `Papers.arxiv_2309_03752.exists_optimal_stationaryPolicy_of_bdd`: Chapter 9
  dynamic programming theorems and their real-valued counterparts.

## Source correspondence

* Section 1 (`mdp-arxiv.tex`, lines 75–110) and Section 2.1
  (`mdp-arxiv.tex`, lines 225–241) of `arXiv:2309.03752v1`: policies,
  trajectory laws, and infinite-horizon discounted total expected reward.
* Section 2.2 (`mdp-arxiv.tex`, lines 293–331)
  and Section 3.1 (`mdp-arxiv.tex`, lines 564–577) of `arXiv:2309.03752v1`: dynamic programming
  equations, Markov policy sufficiency, value iteration convergence, stationary optimality
  criterion, and optimal stationary policy existence in the bounded regime.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_03752

open Filter Finset Function MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal NNReal Topology


/-! ### Histories and admissible policies -/

/-- The history at decision epoch `n`, consisting of the first `n` state-action pairs together
with the current state at epoch `n`. -/
abbrev History (X A : Type*) (n : ℕ) := (Fin n → X × A) × X

/-- Prepend an initial state-action pair `(x₀, a₀)` to a history of length `n`. -/
@[expose]
def History.cons {X A : Type*} (x₀ : X) (a₀ : A) {n : ℕ} (h : History X A n) :
    History X A (n + 1) := (Fin.cons (x₀, a₀) h.1, h.2)

@[simp, grind =]
lemma History.cons_fst {X A : Type*} (x₀ : X) (a₀ : A) {n : ℕ} (h : History X A n) :
    (History.cons x₀ a₀ h).1 = Fin.cons (x₀, a₀) h.1 := rfl

@[simp, grind =]
lemma History.cons_snd {X A : Type*} (x₀ : X) (a₀ : A) {n : ℕ} (h : History X A n) :
    (History.cons x₀ a₀ h).2 = h.2 := rfl

@[fun_prop]
lemma measurable_historyCons {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (x₀ : X) (a₀ : A) {n : ℕ} : Measurable (History.cons x₀ a₀ (n := n)) :=
  Measurable.prodMk
    (.of_eval fun i ↦
      Fin.cases measurable_const (fun j ↦ (measurable_pi_apply j).comp measurable_fst) i)
    measurable_snd

/-- A randomized history-dependent policy with state-dependent finite feasible action sets. -/
@[ext]
structure RandPolicy {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (feasibleActions : X → Finset A) where
  /-- Conditional probability kernel selecting an action at epoch `n` from the history. -/
  actKernel : (n : ℕ) → Kernel (History X A n) A
  /-- Every epoch action kernel is a Markov kernel. -/
  isMarkov : ∀ n, IsMarkovKernel (actKernel n)
  /-- The action distribution at history `h` assigns zero mass outside `feasibleActions h.2`. -/
  admissible : ∀ n (h : History X A n), actKernel n h (↑(feasibleActions h.2) : Set A)ᶜ = 0

attribute [instance] RandPolicy.isMarkov

/-- A deterministic Markov policy with state-dependent finite feasible action sets. -/
@[ext]
structure MarkovPolicy {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (feasibleActions : X → Finset A) where
  /-- Deterministic decision rule at epoch `n` as a function of the current state. -/
  act : (n : ℕ) → X → A
  /-- Measurability of the decision rule at each epoch `n`. -/
  measurable_act : ∀ n, Measurable (act n)
  /-- Feasibility of the selected action at every epoch and state. -/
  mem_feasible : ∀ n x, act n x ∈ feasibleActions x

/-- A deterministic stationary policy with state-dependent finite feasible action sets. -/
@[ext]
structure StationaryPolicy {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (feasibleActions : X → Finset A) where
  /-- Time-homogeneous deterministic decision rule on `X`. -/
  act : X → A
  /-- Measurability of `act`. -/
  measurable_act : Measurable act
  /-- Feasibility of `act x` at every state `x`. -/
  mem_feasible : ∀ x, act x ∈ feasibleActions x

section Policies

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] {feasibleActions : X → Finset A}

/-- Shift a randomized policy by one epoch after initial state `x₀` and action `a₀`. -/
@[expose]
def RandPolicy.shift (ϕ : RandPolicy feasibleActions) (x₀ : X) (a₀ : A) :
    RandPolicy feasibleActions where
  actKernel n := (ϕ.actKernel (n + 1)).comap (History.cons x₀ a₀) (measurable_historyCons x₀ a₀)
  isMarkov _ := Kernel.IsMarkovKernel.comap _ (measurable_historyCons x₀ a₀)
  admissible n h := by simpa [Kernel.comap_apply] using ϕ.admissible (n + 1) (History.cons x₀ a₀ h)

@[simp, grind =]
lemma RandPolicy.shift_actKernel_apply (ϕ : RandPolicy feasibleActions) (x₀ : X) (a₀ : A)
    (n : ℕ) (h : History X A n) :
    (ϕ.shift x₀ a₀).actKernel n h = ϕ.actKernel (n + 1) (History.cons x₀ a₀ h) := rfl

/-- An admissible randomized policy assigns full probability `1` to `feasibleActions h.2`. -/
lemma RandPolicy.actKernel_feasible [MeasurableSingletonClass A]
    (ϕ : RandPolicy feasibleActions) (n : ℕ) (h : History X A n) :
    ϕ.actKernel n h (feasibleActions h.2) = 1 :=
  (prob_compl_eq_zero_iff (feasibleActions h.2).measurableSet).1 (ϕ.admissible n h)

/-- Shift a deterministic Markov policy forward by one decision epoch. -/
@[expose]
def MarkovPolicy.shift (π : MarkovPolicy feasibleActions) : MarkovPolicy feasibleActions where
  act n := π.act (n + 1)
  measurable_act n := π.measurable_act (n + 1)
  mem_feasible n := π.mem_feasible (n + 1)

@[simp, grind =]
lemma MarkovPolicy.shift_act (π : MarkovPolicy feasibleActions) (n : ℕ) (x : X) :
    π.shift.act n x = π.act (n + 1) x := rfl

/-- View a deterministic Markov policy as a randomized policy via Dirac kernels. -/
@[expose]
noncomputable def MarkovPolicy.toRandPolicy [MeasurableSingletonClass A]
    (π : MarkovPolicy feasibleActions) : RandPolicy feasibleActions where
  actKernel n :=
    Kernel.deterministic (fun h ↦ π.act n h.2) ((π.measurable_act n).comp measurable_snd)
  isMarkov _ := inferInstance
  admissible n h := by
    rw [Kernel.deterministic_apply,
      Measure.dirac_apply' _ (feasibleActions h.2).measurableSet.compl]
    simp [π.mem_feasible n h.2]

@[simp, grind =]
lemma MarkovPolicy.toRandPolicy_actKernel_apply [MeasurableSingletonClass A]
    (π : MarkovPolicy feasibleActions) (n : ℕ) (h : History X A n) :
    π.toRandPolicy.actKernel n h = Measure.dirac (π.act n h.2) := by
  rw [MarkovPolicy.toRandPolicy, Kernel.deterministic_apply]

@[simp, grind =]
lemma MarkovPolicy.toRandPolicy_shift [MeasurableSingletonClass A]
    (π : MarkovPolicy feasibleActions) (x₀ : X) (a₀ : A) :
    π.toRandPolicy.shift x₀ a₀ = π.shift.toRandPolicy := by
  ext n h s hs
  simp [MarkovPolicy.toRandPolicy, RandPolicy.shift, Kernel.comap_apply,
    Kernel.deterministic_apply' _ _ hs]

/-- Prepend a stationary first-step rule `σ` to a Markov policy `π` for subsequent epochs. -/
@[expose]
def MarkovPolicy.cons (σ : StationaryPolicy feasibleActions) (π : MarkovPolicy feasibleActions) :
    MarkovPolicy feasibleActions where
  act | 0 => σ.act | n + 1 => π.act n
  measurable_act | 0 => σ.measurable_act | n + 1 => π.measurable_act n
  mem_feasible | 0 => σ.mem_feasible | n + 1 => π.mem_feasible n

@[simp, grind =]
lemma MarkovPolicy.cons_act_zero (σ : StationaryPolicy feasibleActions)
    (π : MarkovPolicy feasibleActions) (x : X) : (MarkovPolicy.cons σ π).act 0 x = σ.act x := rfl

@[simp, grind =]
lemma MarkovPolicy.cons_act_succ (σ : StationaryPolicy feasibleActions)
    (π : MarkovPolicy feasibleActions) (n : ℕ) (x : X) :
    (MarkovPolicy.cons σ π).act (n + 1) x = π.act n x := rfl

@[simp, grind =]
lemma MarkovPolicy.shift_cons (σ : StationaryPolicy feasibleActions)
    (π : MarkovPolicy feasibleActions) : (MarkovPolicy.cons σ π).shift = π := by ext n x; rfl

/-- View a deterministic stationary policy as a deterministic Markov policy. -/
@[expose]
def StationaryPolicy.toMarkovPolicy (π : StationaryPolicy feasibleActions) :
    MarkovPolicy feasibleActions where
  act _ := π.act
  measurable_act _ := π.measurable_act
  mem_feasible _ := π.mem_feasible

@[simp, grind =]
lemma StationaryPolicy.toMarkovPolicy_act (π : StationaryPolicy feasibleActions) (n : ℕ) (x : X) :
    π.toMarkovPolicy.act n x = π.act x := rfl

@[simp, grind =]
lemma StationaryPolicy.toMarkovPolicy_shift (π : StationaryPolicy feasibleActions) :
    π.toMarkovPolicy.shift = π.toMarkovPolicy := rfl

/-- View a deterministic stationary policy as a randomized history-dependent policy. -/
@[expose]
noncomputable def StationaryPolicy.toRandPolicy [MeasurableSingletonClass A]
    (π : StationaryPolicy feasibleActions) : RandPolicy feasibleActions :=
  π.toMarkovPolicy.toRandPolicy

@[simp, grind =]
lemma StationaryPolicy.toRandPolicy_actKernel_apply [MeasurableSingletonClass A]
    (π : StationaryPolicy feasibleActions) (n : ℕ) (h : History X A n) :
    π.toRandPolicy.actKernel n h = Measure.dirac (π.act h.2) :=
  π.toMarkovPolicy.toRandPolicy_actKernel_apply n h

@[simp, grind =]
lemma StationaryPolicy.toRandPolicy_shift [MeasurableSingletonClass A]
    (π : StationaryPolicy feasibleActions) (x₀ : X) (a₀ : A) :
    π.toRandPolicy.shift x₀ a₀ = π.toRandPolicy := by
  rw [StationaryPolicy.toRandPolicy, MarkovPolicy.toRandPolicy_shift,
    StationaryPolicy.toMarkovPolicy_shift]

end Policies

/-! ### Ionescu–Tulcea trajectory measure and one-step shift theorem -/

/-- Prepend an initial state-action pair `xa₀` to an infinite trajectory `ω : ℕ → X × A`. -/
@[expose]
def prependTraj {X A : Type*} (xa₀ : X × A) (ω : ℕ → X × A) : ℕ → X × A
  | 0 => xa₀
  | i + 1 => ω i

@[simp, grind =]
lemma prependTraj_zero {X A : Type*} (xa₀ : X × A) (ω : ℕ → X × A) :
    prependTraj xa₀ ω 0 = xa₀ := rfl

@[simp, grind =]
lemma prependTraj_succ {X A : Type*} (xa₀ : X × A) (ω : ℕ → X × A) (i : ℕ) :
    prependTraj xa₀ ω (i + 1) = ω i := rfl

@[simp]
lemma prependTraj_head_tail {X A : Type*} (ω : ℕ → X × A) :
    prependTraj (ω 0) (fun i ↦ ω (i + 1)) = ω := by funext i; cases i <;> rfl

@[fun_prop]
lemma measurable_prependTraj_uncurry {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] :
    Measurable (fun p : (X × A) × (ℕ → X × A) ↦ prependTraj p.1 p.2) :=
  .of_eval fun | 0 => measurable_fst | k + 1 => (measurable_pi_apply k).comp measurable_snd

@[fun_prop]
lemma measurable_prependTraj {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] (xa₀ : X × A) :
    Measurable (prependTraj xa₀) :=
  measurable_prependTraj_uncurry.comp (measurable_const.prodMk measurable_id)

private lemma lintegral_partialTraj_succ_of_le {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (κ : (n : ℕ) → Kernel ((i : Iic n) → X × A) (X × A)) [∀ n, IsMarkovKernel (κ n)]
    {a m : ℕ} (ham : a ≤ m) (v : (i : Iic a) → X × A)
    {g : ((i : Iic (m + 1)) → X × A) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w, g w ∂Kernel.partialTraj (X := fun _ ↦ X × A) κ a (m + 1) v =
      ∫⁻ u, ∫⁻ z, g (IicProdIoc (X := fun _ ↦ X × A) m (m + 1)
          (u, MeasurableEquiv.piSingleton (X := fun _ ↦ X × A) m z))
        ∂κ m u ∂Kernel.partialTraj (X := fun _ ↦ X × A) κ a m v := by
  have := Kernel.IsMarkovKernel.map (κ m)
    (MeasurableEquiv.piSingleton (X := fun _ ↦ X × A) m).measurable
  have hg₁ : Measurable (g ∘ IicProdIoc (X := fun _ ↦ X × A) m (m + 1)) :=
    hg.comp (measurable_IicProdIoc (X := fun _ ↦ X × A))
  rw [Kernel.partialTraj_succ_of_le ham,
    Kernel.lintegral_map _ (measurable_IicProdIoc (X := fun _ ↦ X × A)) _ hg]
  change ∫⁻ p, (g ∘ IicProdIoc (X := fun _ ↦ X × A) m (m + 1)) p
    ∂((Kernel.id ×ₖ (κ m).map (MeasurableEquiv.piSingleton (X := fun _ ↦ X × A) m)) ∘ₖ
      Kernel.partialTraj (X := fun _ ↦ X × A) κ a m) v = _
  rw [Kernel.lintegral_comp _ _ _ hg₁]
  congr 1 with u
  rw [Kernel.lintegral_id_prod hg₁ _ _]
  change ∫⁻ y, (fun y ↦ g (IicProdIoc (X := fun _ ↦ X × A) m (m + 1) (u, y))) y
    ∂((κ m).map (MeasurableEquiv.piSingleton (X := fun _ ↦ X × A) m)) u = _
  rw [Kernel.lintegral_map _ (MeasurableEquiv.piSingleton (X := fun _ ↦ X × A) m).measurable _
    (g' := fun y ↦ g (IicProdIoc (X := fun _ ↦ X × A) m (m + 1) (u, y)))
    (hg₁.comp measurable_prodMk_left)]

private lemma eq_traj_apply_of_forall_frestrictLe {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)]
    (κ : (n : ℕ) → Kernel ((i : Iic n) → Y i) (Y (n + 1))) [∀ n, IsMarkovKernel (κ n)]
    (a m₀ : ℕ) (v : (i : Iic a) → Y i) (μ : Measure ((n : ℕ) → Y n))
    (hμ : ∀ m ≥ m₀, μ.map (frestrictLe m) = Kernel.partialTraj κ a m v) :
    Kernel.traj κ a v = μ := by
  refine (Kernel.isProjectiveLimit_trajFun _ _ _).unique ?_
  rw [isProjectiveLimit_nat_iff' (Kernel.isProjectiveMeasureFamily_partialTraj κ v) _ m₀]
  intro m hm
  rw [inducedFamily_Iic, hμ m hm]

section Trajectory

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] {feasibleActions : X → Finset A}
  (trans : Kernel (X × A) X) [IsMarkovKernel trans]

/-- One-step state-action transition kernel from trajectory prefixes `Iic n → X × A` to `X × A`. -/
@[expose]
noncomputable def stepKernel (ϕ : RandPolicy feasibleActions) (n : ℕ) :
    Kernel ((i : Iic n) → X × A) (X × A) :=
  (trans.comap (fun u ↦ u ⟨n, mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)) ⊗ₖ
    ((ϕ.actKernel (n + 1)).comap
      (fun p : ((i : Iic n) → X × A) × X ↦
        (fun j : Fin (n + 1) ↦ p.1 ⟨j.1, mem_Iic.2 (Nat.lt_succ_iff.1 j.2)⟩, p.2))
      (Measurable.prodMk
        (.of_eval fun j : Fin (n + 1) ↦
          (measurable_pi_apply (⟨j.1, mem_Iic.2 (Nat.lt_succ_iff.1 j.2)⟩ : Iic n)).comp
            measurable_fst)
        measurable_snd))

/-- Each one-step trajectory kernel is a Markov kernel. -/
instance instIsMarkovKernelStepKernel (ϕ : RandPolicy feasibleActions) (n : ℕ) :
    IsMarkovKernel (stepKernel trans ϕ n) := by rw [stepKernel]; infer_instance

lemma lintegral_stepKernel (ϕ : RandPolicy feasibleActions) (n : ℕ) (u : (i : Iic n) → X × A)
    {f : X × A → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ xa, f xa ∂stepKernel trans ϕ n u =
      ∫⁻ x', ∫⁻ a', f (x', a')
        ∂ϕ.actKernel (n + 1) (fun j : Fin (n + 1) ↦ u ⟨j.1, mem_Iic.2 (Nat.lt_succ_iff.1 j.2)⟩, x')
        ∂trans (u ⟨n, mem_Iic.2 le_rfl⟩) := by
  rw [stepKernel, Kernel.lintegral_compProd _ _ _ hf]; rfl

/-- Infinite-horizon state-action trajectory probability measure on `ℕ → X × A` induced via the
Ionescu–Tulcea theorem by `trans`, policy `ϕ`, and initial state `x₀`. -/
@[expose]
noncomputable def trajLaw (ϕ : RandPolicy feasibleActions) (x₀ : X) : Measure (ℕ → X × A) :=
  Kernel.trajMeasure (X := fun _ ↦ X × A)
    ((Measure.dirac x₀).prod (ϕ.actKernel 0 (Fin.elim0, x₀))) (stepKernel trans ϕ)

lemma trajLaw_def (ϕ : RandPolicy feasibleActions) (x₀ : X) :
    trajLaw trans ϕ x₀ = Kernel.trajMeasure (X := fun _ ↦ X × A)
      ((Measure.dirac x₀).prod (ϕ.actKernel 0 (Fin.elim0, x₀))) (stepKernel trans ϕ) := rfl

/-- The trajectory measure `trajLaw trans ϕ x₀` is a probability measure. -/
instance instIsProbabilityMeasureTrajLaw (ϕ : RandPolicy feasibleActions) (x₀ : X) :
    IsProbabilityMeasure (trajLaw trans ϕ x₀) := by rw [trajLaw]; infer_instance

lemma measurable_lintegral_trajLaw (ϕ : RandPolicy feasibleActions)
    {F : (ℕ → X × A) → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun x₀ : X ↦ ∫⁻ ω, F ω ∂trajLaw trans ϕ x₀ := by
  let e₀ := (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ X × A)).symm
  let hfn : ((i : Iic 0) → X × A) → ℝ≥0∞ :=
    fun z₀ ↦ ∫⁻ ω, F ω ∂Kernel.traj (X := fun _ ↦ X × A) (stepKernel trans ϕ) 0 z₀
  have hm1 : Measurable hfn := hF.lintegral_kernel
  have heq : (fun x₀ : X ↦ ∫⁻ ω, F ω ∂trajLaw trans ϕ x₀) =
      fun x₀ ↦ ∫⁻ a, hfn (e₀ (x₀, a))
        ∂(ϕ.actKernel 0).comap (fun y : X ↦ (Fin.elim0, y))
          (measurable_const.prodMk measurable_id) x₀ := by
    funext x₀
    rw [trajLaw, Kernel.trajMeasure, Measure.dirac_prod,
      Measure.lintegral_bind (Kernel.aemeasurable _) hF.aemeasurable,
      lintegral_map hm1 e₀.measurable,
      lintegral_map (f := fun p ↦ hfn (e₀ p)) (hm1.comp e₀.measurable) measurable_prodMk_left,
      Kernel.comap_apply]
  rw [heq]
  exact Measurable.lintegral_kernel_prod_right' (hm1.comp e₀.measurable)

private def consIic (b : ℕ) (xa₀ : X × A) (u : (i : Iic b) → X × A) : (i : Iic (b + 1)) → X × A
  | ⟨0, _⟩ => xa₀
  | ⟨k + 1, hk⟩ => u ⟨k, mem_Iic.2 (Nat.le_of_succ_le_succ (mem_Iic.1 hk))⟩

private lemma measurable_consIic (b : ℕ) (xa₀ : X × A) : Measurable (consIic b xa₀) := by
  refine .of_eval fun idx ↦ ?_
  rcases idx with ⟨_ | k, hi⟩
  · exact measurable_const
  · exact measurable_pi_apply (⟨k, mem_Iic.2 (Nat.le_of_succ_le_succ (mem_Iic.1 hi))⟩ : Iic b)

private lemma consIic_IicProdIoc (b : ℕ) (xa₀ : X × A) (u : (i : Iic b) → X × A) (z : X × A) :
    IicProdIoc (X := fun _ ↦ X × A) (b + 1) (b + 2)
        (consIic b xa₀ u, MeasurableEquiv.piSingleton (X := fun _ ↦ X × A) (b + 1) z) =
      consIic (b + 1) xa₀ (IicProdIoc (X := fun _ ↦ X × A) b (b + 1)
        (u, MeasurableEquiv.piSingleton (X := fun _ ↦ X × A) b z)) := by
  funext ⟨i, hi⟩
  cases i with
  | zero => simp [IicProdIoc_def, consIic]
  | succ k =>
    by_cases hkb : k ≤ b
    · simp [IicProdIoc_def, consIic, hkb, Nat.succ_le_succ hkb]
    · have hkeq : k = b + 1 := by have := mem_Iic.1 hi; lia
      subst hkeq; simp [IicProdIoc_def, consIic, MeasurableEquiv.piSingleton]

private lemma stepKernel_consIic (ϕ : RandPolicy feasibleActions) (x₀ : X) (a₀ : A) (b : ℕ)
    (u : (i : Iic b) → X × A) :
    stepKernel trans ϕ (b + 1) (consIic b (x₀, a₀) u) = stepKernel trans (ϕ.shift x₀ a₀) b u := by
  ext s hs
  have hms : Measurable (s.indicator (1 : X × A → ℝ≥0∞)) := measurable_const.indicator hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    lintegral_stepKernel trans _ _ _ hms, lintegral_stepKernel trans _ _ _ hms]
  congr 1 with x'
  have hhist :
      (fun j : Fin (b + 2) ↦ consIic b (x₀, a₀) u ⟨j.1, mem_Iic.2 (Nat.lt_succ_iff.1 j.2)⟩, x') =
        History.cons x₀ a₀
          (fun k : Fin (b + 1) ↦ u ⟨k.1, mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩, x') :=
    Prod.ext (funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) rfl
  rw [hhist, ← RandPolicy.shift_actKernel_apply]

private lemma lintegral_partialTraj_consIic (ϕ : RandPolicy feasibleActions) (x₀ : X) (a₀ : A)
    (z₀ : (i : Iic 0) → X × A) :
    ∀ (b : ℕ) {g : ((i : Iic (b + 1)) → X × A) → ℝ≥0∞}, Measurable g →
      ∫⁻ w, g w ∂Kernel.partialTraj (X := fun _ ↦ X × A)
          (stepKernel trans ϕ) 1 (b + 1) (consIic 0 (x₀, a₀) z₀) =
        ∫⁻ u, g (consIic b (x₀, a₀) u) ∂Kernel.partialTraj (X := fun _ ↦ X × A)
          (stepKernel trans (ϕ.shift x₀ a₀)) 0 b z₀
  | 0, g, hg => by
    rw [Kernel.partialTraj_self, Kernel.partialTraj_self, Kernel.id_apply, Kernel.id_apply,
      lintegral_dirac' _ hg,
      lintegral_dirac' (f := fun u ↦ g (consIic 0 (x₀, a₀) u)) _
        (hg.comp (measurable_consIic 0 (x₀, a₀)))]
  | b + 1, g, hg => by
    rw [lintegral_partialTraj_succ_of_le (stepKernel trans ϕ) (Nat.le_add_left 1 b) _ hg,
      lintegral_partialTraj_succ_of_le (stepKernel trans (ϕ.shift x₀ a₀)) (Nat.zero_le b) _
        (g := fun u ↦ g (consIic (b + 1) (x₀, a₀) u))
        (hg.comp (measurable_consIic (b + 1) (x₀, a₀)))]
    have hinner : Measurable fun w : (i : Iic (b + 1)) → X × A ↦
        ∫⁻ z, g (IicProdIoc (X := fun _ ↦ X × A) (b + 1) (b + 2)
          (w, MeasurableEquiv.piSingleton (X := fun _ ↦ X × A) (b + 1) z))
        ∂stepKernel trans ϕ (b + 1) w :=
      Measurable.lintegral_kernel_prod_right' (κ := stepKernel trans ϕ (b + 1))
        (hg.comp ((measurable_IicProdIoc (X := fun _ ↦ X × A)).comp (measurable_fst.prodMk
          ((MeasurableEquiv.piSingleton (X := fun _ ↦ X × A) (b + 1)).measurable.comp
            measurable_snd))))
    rw [lintegral_partialTraj_consIic ϕ x₀ a₀ z₀ b hinner]
    congr 1 with u; rw [stepKernel_consIic]; congr 1 with z; rw [consIic_IicProdIoc]

private lemma traj_one_consIic (ϕ : RandPolicy feasibleActions) (x₀ : X) (a₀ : A)
    (z₀ : (i : Iic 0) → X × A) :
    Kernel.traj (X := fun _ ↦ X × A) (stepKernel trans ϕ) 1 (consIic 0 (x₀, a₀) z₀) =
      (Kernel.traj (X := fun _ ↦ X × A) (stepKernel trans (ϕ.shift x₀ a₀)) 0 z₀).map
        (prependTraj (x₀, a₀)) := by
  refine eq_traj_apply_of_forall_frestrictLe (Y := fun _ ↦ X × A)
    (stepKernel trans ϕ) 1 1 (consIic 0 (x₀, a₀) z₀) _ ?_
  intro m hm
  obtain ⟨b, rfl⟩ : ∃ b, m = b + 1 := ⟨m - 1, by lia⟩
  have hfr : (frestrictLe (π := fun _ : ℕ ↦ X × A) (b + 1)) ∘ prependTraj (x₀, a₀) =
      consIic b (x₀, a₀) ∘ frestrictLe (π := fun _ : ℕ ↦ X × A) b := by
    funext ω idx; rcases idx with ⟨_ | k, _⟩ <;> rfl
  rw [Measure.map_map (measurable_frestrictLe (b + 1)) (measurable_prependTraj (x₀, a₀)), hfr,
    ← Measure.map_map (measurable_consIic b (x₀, a₀)) (measurable_frestrictLe b),
    Kernel.traj_map_frestrictLe_apply]
  ext s hs
  rw [Measure.map_apply (measurable_consIic b (x₀, a₀)) hs, ← lintegral_indicator_one hs,
    ← lintegral_indicator_one (hs.preimage (measurable_consIic b (x₀, a₀))),
    lintegral_partialTraj_consIic trans ϕ x₀ a₀ z₀ b
      (g := s.indicator 1) (measurable_const.indicator hs)]
  rfl

/-- One-step Markovian trajectory shift identity for Lebesgue integration against `trajLaw`. -/
theorem lintegral_trajLaw_shift (ϕ : RandPolicy feasibleActions) (x₀ : X)
    {F : (ℕ → X × A) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F ω ∂trajLaw trans ϕ x₀ =
      ∫⁻ a, ∫⁻ x₁, ∫⁻ ω', F (prependTraj (x₀, a) ω')
        ∂trajLaw trans (ϕ.shift x₀ a) x₁ ∂trans (x₀, a) ∂ϕ.actKernel 0 (Fin.elim0, x₀) := by
  let e₀ := (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ X × A)).symm
  have hm_traj1 : Measurable fun w : (i : Iic 1) → X × A ↦
      ∫⁻ ω, F ω ∂Kernel.traj (X := fun _ ↦ X × A) (stepKernel trans ϕ) 1 w := hF.lintegral_kernel
  have hm_comp0 : Measurable fun z₀ : (i : Iic 0) → X × A ↦
      ∫⁻ ω, F ω ∂(Kernel.traj (X := fun _ ↦ X × A) (stepKernel trans ϕ) 1 ∘ₖ
        Kernel.partialTraj (X := fun _ ↦ X × A) (stepKernel trans ϕ) 0 1) z₀ := hF.lintegral_kernel
  rw [trajLaw, Kernel.trajMeasure,
    ← Kernel.traj_comp_partialTraj (X := fun _ ↦ X × A) (κ := stepKernel trans ϕ) (Nat.zero_le 1),
    Measure.lintegral_bind (Kernel.aemeasurable _) hF.aemeasurable,
    lintegral_map hm_comp0 e₀.measurable, Measure.dirac_prod,
    lintegral_map (f := fun p ↦ ∫⁻ ω, F ω ∂(Kernel.traj (X := fun _ ↦ X × A)
      (stepKernel trans ϕ) 1 ∘ₖ Kernel.partialTraj (X := fun _ ↦ X × A)
      (stepKernel trans ϕ) 0 1) (e₀ p)) (hm_comp0.comp e₀.measurable) measurable_prodMk_left]
  congr 1 with a
  have hm_outer : Measurable fun u : (i : Iic 0) → X × A ↦
      ∫⁻ z, ∫⁻ ω, F ω ∂Kernel.traj (X := fun _ ↦ X × A) (stepKernel trans ϕ) 1
        (IicProdIoc (X := fun _ ↦ X × A) 0 1
          (u, MeasurableEquiv.piSingleton (X := fun _ ↦ X × A) 0 z))
        ∂stepKernel trans ϕ 0 u :=
    Measurable.lintegral_kernel_prod_right' (κ := stepKernel trans ϕ 0)
      (hm_traj1.comp ((measurable_IicProdIoc (X := fun _ ↦ X × A)).comp (measurable_fst.prodMk
        ((MeasurableEquiv.piSingleton (X := fun _ ↦ X × A) 0).measurable.comp measurable_snd))))
  rw [Kernel.lintegral_comp _ _ _ hF,
    lintegral_partialTraj_succ_of_le (stepKernel trans ϕ) le_rfl (e₀ (x₀, a)) hm_traj1,
    Kernel.partialTraj_self, Kernel.id_apply, lintegral_dirac' _ hm_outer]
  have he₀ : e₀ (x₀, a) ⟨0, mem_Iic.2 le_rfl⟩ = (x₀, a) := by simp [e₀, MeasurableEquiv.piUnique]
  have hm_step : Measurable fun z : X × A ↦
      ∫⁻ ω, F ω ∂Kernel.traj (X := fun _ ↦ X × A) (stepKernel trans ϕ) 1
        (IicProdIoc (X := fun _ ↦ X × A) 0 1
          (e₀ (x₀, a), MeasurableEquiv.piSingleton (X := fun _ ↦ X × A) 0 z)) :=
    hm_traj1.comp ((measurable_IicProdIoc (X := fun _ ↦ X × A)).comp
      (measurable_const.prodMk (MeasurableEquiv.piSingleton (X := fun _ ↦ X × A) 0).measurable))
  rw [lintegral_stepKernel trans _ _ _ hm_step, he₀]
  congr 1 with x₁
  have hshift0 :
      ϕ.actKernel 1 (fun j : Fin 1 ↦ e₀ (x₀, a) ⟨j.1, mem_Iic.2 (Nat.lt_succ_iff.1 j.2)⟩, x₁) =
        (ϕ.shift x₀ a).actKernel 0 (Fin.elim0, x₁) := by
    rw [RandPolicy.shift_actKernel_apply]; congr 1
    refine Prod.ext (funext fun j ↦ ?_) rfl
    have hj : j = 0 := Subsingleton.elim j 0; subst hj; simpa using he₀
  rw [hshift0]; symm
  have hm_prep : Measurable fun ω' : ℕ → X × A ↦ F (prependTraj (x₀, a) ω') :=
    hF.comp (measurable_prependTraj (x₀, a))
  have hm_traj0 : Measurable fun z₀ : (i : Iic 0) → X × A ↦
      ∫⁻ ω', F (prependTraj (x₀, a) ω')
        ∂Kernel.traj (X := fun _ ↦ X × A) (stepKernel trans (ϕ.shift x₀ a)) 0 z₀ :=
    hm_prep.lintegral_kernel
  rw [trajLaw, Kernel.trajMeasure, Measure.dirac_prod,
    Measure.lintegral_bind (Kernel.aemeasurable _)
      (f := fun ω' ↦ F (prependTraj (x₀, a) ω')) hm_prep.aemeasurable,
    lintegral_map hm_traj0 e₀.measurable,
    lintegral_map (f := fun p ↦ ∫⁻ ω', F (prependTraj (x₀, a) ω')
      ∂Kernel.traj (X := fun _ ↦ X × A) (stepKernel trans (ϕ.shift x₀ a)) 0 (e₀ p))
      (hm_traj0.comp e₀.measurable) measurable_prodMk_left]
  congr 1 with a₁
  have hglue : IicProdIoc (X := fun _ ↦ X × A) 0 1
      (e₀ (x₀, a), MeasurableEquiv.piSingleton (X := fun _ ↦ X × A) 0 (x₁, a₁)) =
      consIic 0 (x₀, a) (e₀ (x₁, a₁)) := by
    funext ⟨i, hi⟩
    cases i with
    | zero => simpa [IicProdIoc_def, consIic] using he₀
    | succ k =>
      have hk : k = 0 := by have := mem_Iic.1 hi; lia
      subst hk
      simp [IicProdIoc_def, consIic, MeasurableEquiv.piSingleton, e₀, MeasurableEquiv.piUnique]
  rw [hglue, traj_one_consIic, lintegral_map hF (measurable_prependTraj (x₀, a))]

/-- Pushing `trajLaw trans ϕ x₀` forward to `ω 0` yields `dirac x₀ × ϕ.actKernel 0 (Fin.elim0, x₀)`.
-/
theorem map_trajLaw_zero (ϕ : RandPolicy feasibleActions) (x₀ : X) :
    (trajLaw trans ϕ x₀).map (fun ω ↦ ω 0) =
      (Measure.dirac x₀).prod (ϕ.actKernel 0 (Fin.elim0, x₀)) := by
  ext s hs
  have hs0 : MeasurableSet ((fun ω : ℕ → X × A ↦ ω 0) ⁻¹' s) := hs.preimage (measurable_pi_apply 0)
  rw [Measure.map_apply (measurable_pi_apply 0) hs, ← lintegral_indicator_one hs0,
    lintegral_trajLaw_shift trans ϕ x₀ (F := ((fun ω ↦ ω 0) ⁻¹' s).indicator 1)
      (measurable_const.indicator hs0),
    Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hs,
    ← lintegral_indicator_one (hs.preimage measurable_prodMk_left)]
  congr 1 with a
  by_cases h : (x₀, a) ∈ s <;> simp [h]

/-- Integrating a measurable function of `ω 0` against `trajLaw` reduces to `ϕ.actKernel 0`. -/
theorem lintegral_trajLaw_zero (ϕ : RandPolicy feasibleActions) (x₀ : X)
    {f : X × A → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (ω 0) ∂trajLaw trans ϕ x₀ = ∫⁻ a, f (x₀, a) ∂ϕ.actKernel 0 (Fin.elim0, x₀) := by
  rw [← lintegral_map hf (measurable_pi_apply 0), map_trajLaw_zero, Measure.dirac_prod,
    lintegral_map hf measurable_prodMk_left]

/-- Under `trajLaw`, the expectation of `u (ω (i + 1)).1` equals that of `∫⁻ x', u x' ∂trans (ω i)`.
-/
theorem lintegral_trajLaw_succ_fst (ϕ : RandPolicy feasibleActions) (x₀ : X) (i : ℕ)
    {u : X → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ ω, u (ω (i + 1)).1 ∂trajLaw trans ϕ x₀ =
      ∫⁻ ω, (∫⁻ x', u x' ∂trans (ω i)) ∂trajLaw trans ϕ x₀ := by
  induction i generalizing ϕ x₀ with
  | zero =>
    rw [lintegral_trajLaw_shift trans ϕ x₀ (F := fun ω ↦ u (ω 1).1)
        (hu.comp (measurable_fst.comp (measurable_pi_apply 1))),
      lintegral_trajLaw_zero trans ϕ x₀ (f := fun xa ↦ ∫⁻ x', u x' ∂trans xa) hu.lintegral_kernel]
    congr 1 with a; congr 1 with x₁
    simpa using lintegral_trajLaw_zero trans (ϕ.shift x₀ a) x₁
      (f := fun xa ↦ u xa.1) (hu.comp measurable_fst)
  | succ i ih =>
    rw [lintegral_trajLaw_shift trans ϕ x₀ (F := fun ω ↦ u (ω (i + 2)).1)
        (hu.comp (measurable_fst.comp (measurable_pi_apply (i + 2)))),
      lintegral_trajLaw_shift trans ϕ x₀ (F := fun ω ↦ ∫⁻ x', u x' ∂trans (ω (i + 1)))
        (hu.lintegral_kernel.comp (measurable_pi_apply (i + 1)))]
    congr 1 with a; congr 1 with x₁; exact ih (ϕ.shift x₀ a) x₁

/-- Bounding `f (ω i)` on feasible actions by `g (ω i).1` bounds its trajectory expectation. -/
theorem lintegral_trajLaw_le_of_feasible (ϕ : RandPolicy feasibleActions) (x₀ : X)
    {f : X × A → ℝ≥0∞} {g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ x, ∀ a ∈ feasibleActions x, f (x, a) ≤ g x) (i : ℕ) :
    ∫⁻ ω, f (ω i) ∂trajLaw trans ϕ x₀ ≤ ∫⁻ ω, g (ω i).1 ∂trajLaw trans ϕ x₀ := by
  induction i generalizing ϕ x₀ with
  | zero =>
    rw [lintegral_trajLaw_zero trans ϕ x₀ hf,
      lintegral_trajLaw_zero trans ϕ x₀ (f := fun xa ↦ g xa.1) (hg.comp measurable_fst)]
    have hae : (fun a ↦ f (x₀, a)) ≤ᵐ[ϕ.actKernel 0 (Fin.elim0, x₀)] fun _ ↦ g x₀ := by
      rw [EventuallyLE, ae_iff]
      refine measure_mono_null ?_ (ϕ.admissible 0 (Fin.elim0, x₀))
      intro a ha hmem
      exact ha (hfg x₀ a (Finset.mem_coe.1 hmem))
    exact (lintegral_mono_ae hae).trans (by rw [lintegral_const, measure_univ, mul_one])
  | succ i ih =>
    rw [lintegral_trajLaw_shift trans ϕ x₀ (F := fun ω ↦ f (ω (i + 1)))
        (hf.comp (measurable_pi_apply (i + 1))),
      lintegral_trajLaw_shift trans ϕ x₀ (F := fun ω ↦ g (ω (i + 1)).1)
        (hg.comp (measurable_fst.comp (measurable_pi_apply (i + 1))))]
    exact lintegral_mono fun a ↦ lintegral_mono fun x₁ ↦ ih (ϕ.shift x₀ a) x₁

end Trajectory

/-! ### Discounted total expected reward and Bellman operators -/

/-- Extended-nonnegative discounted reward at epoch `i` for state-action pair `xa`. -/
@[expose]
noncomputable def ennrealStepReward {X A : Type*} (reward : X → A → ℝ) (α : ℝ) (i : ℕ)
    (xa : X × A) : ℝ≥0∞ := ENNReal.ofReal (α ^ i * reward xa.1 xa.2)

lemma ennrealStepReward_def {X A : Type*} (reward : X → A → ℝ) (α : ℝ) (i : ℕ) (xa : X × A) :
    ennrealStepReward reward α i xa = ENNReal.ofReal (α ^ i * reward xa.1 xa.2) := rfl

@[simp, grind =]
lemma ennrealStepReward_zero {X A : Type*} (reward : X → A → ℝ) (α : ℝ) (xa : X × A) :
    ennrealStepReward reward α 0 xa = ENNReal.ofReal (reward xa.1 xa.2) := by
  simp [ennrealStepReward]

lemma ennrealStepReward_succ {X A : Type*} (reward : X → A → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (i : ℕ) (xa : X × A) :
    ennrealStepReward reward α (i + 1) xa = ENNReal.ofReal α * ennrealStepReward reward α i xa := by
  rw [ennrealStepReward, pow_succ', mul_assoc, ENNReal.ofReal_mul hα, ← ennrealStepReward]

private lemma measurable_ennrealStepReward {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    {reward : X → A → ℝ} (hr : Measurable (Function.uncurry reward)) (α : ℝ) (i : ℕ) :
    Measurable (ennrealStepReward reward α i) :=
  ENNReal.measurable_ofReal.comp (measurable_const.mul hr)

private lemma toReal_iSup_of_lt_top {ι : Sort*} [Nonempty ι] {f : ι → ℝ≥0∞}
    (hfin : (⨆ i, f i) < ⊤) : (⨆ i, f i).toReal = ⨆ i, (f i).toReal := by
  have hbdd : BddAbove (Set.range fun i ↦ (f i).toReal) :=
    ⟨(⨆ i, f i).toReal, by rintro _ ⟨i, rfl⟩; exact ENNReal.toReal_mono hfin.ne (le_iSup f i)⟩
  refine le_antisymm ?_ (ciSup_le fun i ↦ ENNReal.toReal_mono hfin.ne (le_iSup f i))
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hc_nn : 0 ≤ ⨆ i, (f i).toReal := ENNReal.toReal_nonneg.trans (le_ciSup hbdd i₀)
  have hle : (⨆ i, f i) ≤ ENNReal.ofReal (⨆ i, (f i).toReal) := iSup_le fun i ↦ by
    rw [← ENNReal.ofReal_toReal ((le_iSup f i).trans_lt hfin).ne]
    exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd i)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hc_nn)

section PolicyValues

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] {feasibleActions : X → Finset A}
  (trans : Kernel (X × A) X) [IsMarkovKernel trans]

/-- Finite-horizon `n`-step `α`-discounted expected reward in `ℝ≥0∞` under policy `ϕ`. -/
@[expose]
noncomputable def ennrealTruncPolicyValue (reward : X → A → ℝ) (α : ℝ)
    (ϕ : RandPolicy feasibleActions) (n : ℕ) (x : X) : ℝ≥0∞ :=
  ∫⁻ ω, ∑ i ∈ Finset.range n, ennrealStepReward reward α i (ω i) ∂trajLaw trans ϕ x

lemma ennrealTruncPolicyValue_def (reward : X → A → ℝ) (α : ℝ)
    (ϕ : RandPolicy feasibleActions) (n : ℕ) (x : X) :
    ennrealTruncPolicyValue trans reward α ϕ n x =
      ∫⁻ ω, ∑ i ∈ Finset.range n, ennrealStepReward reward α i (ω i) ∂trajLaw trans ϕ x := rfl

@[simp, grind =]
lemma ennrealTruncPolicyValue_zero (reward : X → A → ℝ) (α : ℝ)
    (ϕ : RandPolicy feasibleActions) (x : X) :
    ennrealTruncPolicyValue trans reward α ϕ 0 x = 0 := by simp [ennrealTruncPolicyValue]

/-- Infinite-horizon `α`-discounted total expected reward in `ℝ≥0∞` under policy `ϕ`. -/
@[expose]
noncomputable def ennrealPolicyValue (reward : X → A → ℝ) (α : ℝ)
    (ϕ : RandPolicy feasibleActions) (x : X) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' i : ℕ, ennrealStepReward reward α i (ω i) ∂trajLaw trans ϕ x

lemma ennrealPolicyValue_def (reward : X → A → ℝ) (α : ℝ)
    (ϕ : RandPolicy feasibleActions) (x : X) :
    ennrealPolicyValue trans reward α ϕ x =
      ∫⁻ ω, ∑' i : ℕ, ennrealStepReward reward α i (ω i) ∂trajLaw trans ϕ x := rfl

/-- Real-valued infinite-horizon `α`-discounted total expected reward under policy `ϕ`. -/
@[expose]
noncomputable def policyValue (reward : X → A → ℝ) (α : ℝ)
    (ϕ : RandPolicy feasibleActions) (x : X) : ℝ :=
  (ennrealPolicyValue trans reward α ϕ x).toReal

lemma policyValue_def (reward : X → A → ℝ) (α : ℝ) (ϕ : RandPolicy feasibleActions) (x : X) :
    policyValue trans reward α ϕ x = (ennrealPolicyValue trans reward α ϕ x).toReal := rfl

@[simp]
lemma policyValue_nonneg (reward : X → A → ℝ) (α : ℝ) (ϕ : RandPolicy feasibleActions) (x : X) :
    0 ≤ policyValue trans reward α ϕ x := ENNReal.toReal_nonneg

/-- Optimal infinite-horizon `α`-discounted expected reward in `ℝ≥0∞` over all policies. -/
@[expose]
noncomputable def ennrealOptValue (reward : X → A → ℝ) (α : ℝ) (x : X) : ℝ≥0∞ :=
  ⨆ ϕ : RandPolicy feasibleActions, ennrealPolicyValue trans reward α ϕ x

lemma ennrealOptValue_def (reward : X → A → ℝ) (α : ℝ) (x : X) :
    ennrealOptValue (feasibleActions := feasibleActions) trans reward α x =
      ⨆ ϕ : RandPolicy feasibleActions, ennrealPolicyValue trans reward α ϕ x := rfl

lemma ennrealPolicyValue_le_ennrealOptValue (reward : X → A → ℝ) (α : ℝ)
    (ϕ : RandPolicy feasibleActions) (x : X) :
    ennrealPolicyValue trans reward α ϕ x ≤
      ennrealOptValue (feasibleActions := feasibleActions) trans reward α x :=
  le_iSup (fun ψ : RandPolicy feasibleActions ↦ ennrealPolicyValue trans reward α ψ x) ϕ

/-- Real-valued optimal infinite-horizon `α`-discounted expected reward over all policies. -/
@[expose]
noncomputable def optValue (reward : X → A → ℝ) (α : ℝ) (x : X) : ℝ :=
  (ennrealOptValue (feasibleActions := feasibleActions) trans reward α x).toReal

lemma optValue_def (reward : X → A → ℝ) (α : ℝ) (x : X) :
    optValue (feasibleActions := feasibleActions) trans reward α x =
      (ennrealOptValue (feasibleActions := feasibleActions) trans reward α x).toReal := rfl

@[simp]
lemma optValue_nonneg (reward : X → A → ℝ) (α : ℝ) (x : X) :
    0 ≤ optValue (feasibleActions := feasibleActions) trans reward α x := ENNReal.toReal_nonneg

lemma policyValue_le_optValue (reward : X → A → ℝ) (α : ℝ) (ϕ : RandPolicy feasibleActions)
    {x : X} (hfin : ennrealOptValue (feasibleActions := feasibleActions) trans reward α x < ⊤) :
    policyValue trans reward α ϕ x ≤
      optValue (feasibleActions := feasibleActions) trans reward α x :=
  ENNReal.toReal_mono hfin.ne (ennrealPolicyValue_le_ennrealOptValue trans reward α ϕ x)

/-- When `ennrealOptValue` at `x` is finite and policies exist, `optValue` is the `⨆` of
`policyValue`. -/
theorem optValue_eq_iSup_policyValue (reward : X → A → ℝ) (α : ℝ)
    [Nonempty (RandPolicy feasibleActions)] {x : X}
    (hfin : ennrealOptValue (feasibleActions := feasibleActions) trans reward α x < ⊤) :
    optValue (feasibleActions := feasibleActions) trans reward α x =
      ⨆ ϕ : RandPolicy feasibleActions, policyValue trans reward α ϕ x :=
  toReal_iSup_of_lt_top hfin

lemma measurable_ennrealTruncPolicyValue {reward : X → A → ℝ}
    (hr_meas : Measurable (Function.uncurry reward)) (α : ℝ)
    (ϕ : RandPolicy feasibleActions) (n : ℕ) :
    Measurable (ennrealTruncPolicyValue trans reward α ϕ n) :=
  measurable_lintegral_trajLaw trans ϕ <| Finset.measurable_sum _ fun i _ ↦
    (measurable_ennrealStepReward hr_meas α i).comp (measurable_pi_apply i)

lemma measurable_ennrealPolicyValue {reward : X → A → ℝ}
    (hr_meas : Measurable (Function.uncurry reward)) (α : ℝ) (ϕ : RandPolicy feasibleActions) :
    Measurable (ennrealPolicyValue trans reward α ϕ) :=
  measurable_lintegral_trajLaw trans ϕ <| Measurable.tsum fun i ↦
    (measurable_ennrealStepReward hr_meas α i).comp (measurable_pi_apply i)

lemma ennrealTruncPolicyValue_mono (reward : X → A → ℝ) (α : ℝ)
    (ϕ : RandPolicy feasibleActions) (x : X) :
    Monotone (fun n ↦ ennrealTruncPolicyValue trans reward α ϕ n x) :=
  fun _ _ hmn ↦ lintegral_mono fun _ ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hmn)

lemma ennrealTruncPolicyValue_le_ennrealPolicyValue (reward : X → A → ℝ) (α : ℝ)
    (ϕ : RandPolicy feasibleActions) (n : ℕ) (x : X) :
    ennrealTruncPolicyValue trans reward α ϕ n x ≤ ennrealPolicyValue trans reward α ϕ x :=
  lintegral_mono fun ω ↦ ENNReal.tsum_eq_iSup_nat ▸
    le_iSup (fun k ↦ ∑ i ∈ Finset.range k, ennrealStepReward reward α i (ω i)) n

/-- Monotone convergence of finite-horizon expected rewards to `ennrealPolicyValue`. -/
theorem iSup_ennrealTruncPolicyValue {reward : X → A → ℝ}
    (hr_meas : Measurable (Function.uncurry reward)) (α : ℝ)
    (ϕ : RandPolicy feasibleActions) (x : X) :
    (⨆ n : ℕ, ennrealTruncPolicyValue trans reward α ϕ n x) =
      ennrealPolicyValue trans reward α ϕ x := by
  rw [ennrealPolicyValue]; simp_rw [ENNReal.tsum_eq_iSup_nat]; symm
  exact lintegral_iSup (fun n ↦ Finset.measurable_sum _ fun i _ ↦
    (measurable_ennrealStepReward hr_meas α i).comp (measurable_pi_apply i))
    (fun _ _ hmn _ ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hmn))

/-- Tonelli exchange expressing `ennrealPolicyValue` as the series of epochwise expected rewards. -/
theorem ennrealPolicyValue_eq_tsum_lintegral {reward : X → A → ℝ}
    (hr_meas : Measurable (Function.uncurry reward)) (α : ℝ)
    (ϕ : RandPolicy feasibleActions) (x : X) :
    ennrealPolicyValue trans reward α ϕ x =
      ∑' i : ℕ, ∫⁻ ω, ennrealStepReward reward α i (ω i) ∂trajLaw trans ϕ x :=
  lintegral_tsum fun i ↦
    ((measurable_ennrealStepReward hr_meas α i).comp (measurable_pi_apply i)).aemeasurable

/-- One-step recursion for finite-horizon `α`-discounted expected rewards under `ϕ`. -/
theorem ennrealTruncPolicyValue_succ {reward : X → A → ℝ}
    (hr_meas : Measurable (Function.uncurry reward)) {α : ℝ} (hα : 0 ≤ α)
    (ϕ : RandPolicy feasibleActions) (n : ℕ) (x : X) :
    ennrealTruncPolicyValue trans reward α ϕ (n + 1) x =
      ∫⁻ a, (ENNReal.ofReal (reward x a) +
        ENNReal.ofReal α * ∫⁻ x₁, ennrealTruncPolicyValue trans reward α (ϕ.shift x a) n x₁
          ∂trans (x, a)) ∂ϕ.actKernel 0 (Fin.elim0, x) := by
  have hmF : Measurable fun ω : ℕ → X × A ↦
      ∑ i ∈ Finset.range (n + 1), ennrealStepReward reward α i (ω i) :=
    Finset.measurable_sum _ fun i _ ↦
      (measurable_ennrealStepReward hr_meas α i).comp (measurable_pi_apply i)
  have hmG : Measurable fun ω' : ℕ → X × A ↦
      ∑ i ∈ Finset.range n, ennrealStepReward reward α i (ω' i) :=
    Finset.measurable_sum _ fun i _ ↦
      (measurable_ennrealStepReward hr_meas α i).comp (measurable_pi_apply i)
  rw [ennrealTruncPolicyValue, lintegral_trajLaw_shift trans ϕ x hmF]
  congr 1 with a
  have hsplit : ∀ ω' : ℕ → X × A,
      (∑ i ∈ Finset.range (n + 1), ennrealStepReward reward α i (prependTraj (x, a) ω' i)) =
        ENNReal.ofReal (reward x a) +
          ENNReal.ofReal α * ∑ i ∈ Finset.range n, ennrealStepReward reward α i (ω' i) := by
    intro ω'
    rw [Finset.sum_range_succ', prependTraj_zero, ennrealStepReward_zero, add_comm, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [prependTraj_succ, ennrealStepReward_succ reward hα]
  simp_rw [hsplit, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ hmG, ← ennrealTruncPolicyValue_def]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ (measurable_ennrealTruncPolicyValue trans hr_meas α (ϕ.shift x a) n)]

/-- One-step recursion for infinite-horizon `α`-discounted expected rewards under `ϕ`. -/
theorem ennrealPolicyValue_shift {reward : X → A → ℝ}
    (hr_meas : Measurable (Function.uncurry reward)) {α : ℝ} (hα : 0 ≤ α)
    (ϕ : RandPolicy feasibleActions) (x : X) :
    ennrealPolicyValue trans reward α ϕ x =
      ∫⁻ a, (ENNReal.ofReal (reward x a) +
        ENNReal.ofReal α * ∫⁻ x₁, ennrealPolicyValue trans reward α (ϕ.shift x a) x₁
          ∂trans (x, a)) ∂ϕ.actKernel 0 (Fin.elim0, x) := by
  have hmS : Measurable fun ω : ℕ → X × A ↦ ∑' i : ℕ, ennrealStepReward reward α i (ω i) :=
    Measurable.tsum fun i ↦
      (measurable_ennrealStepReward hr_meas α i).comp (measurable_pi_apply i)
  rw [ennrealPolicyValue, lintegral_trajLaw_shift trans ϕ x hmS]
  congr 1 with a
  have hsplit : ∀ ω' : ℕ → X × A,
      (∑' i : ℕ, ennrealStepReward reward α i (prependTraj (x, a) ω' i)) =
        ENNReal.ofReal (reward x a) +
          ENNReal.ofReal α * ∑' i : ℕ, ennrealStepReward reward α i (ω' i) := by
    intro ω'
    rw [tsum_eq_zero_add' CompleteLattice.summable, prependTraj_zero, ennrealStepReward_zero]
    simp_rw [prependTraj_succ, ennrealStepReward_succ reward hα, ENNReal.tsum_mul_left]
  simp_rw [hsplit, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ hmS, ← ennrealPolicyValue_def]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ (measurable_ennrealPolicyValue trans hr_meas α (ϕ.shift x a))]

private lemma ae_reward_nonneg_trajLaw {reward : X → A → ℝ}
    (hr_meas : Measurable (Function.uncurry reward))
    (hr_nonneg : ∀ x, ∀ a ∈ feasibleActions x, 0 ≤ reward x a)
    (ϕ : RandPolicy feasibleActions) (x : X) (i : ℕ) :
    ∀ᵐ ω ∂trajLaw trans ϕ x, 0 ≤ reward (ω i).1 (ω i).2 := by
  have hf : Measurable (fun xa : X × A ↦ ENNReal.ofReal (-reward xa.1 xa.2)) :=
    ENNReal.measurable_ofReal.comp hr_meas.neg
  have hle := lintegral_trajLaw_le_of_feasible trans ϕ x hf (g := 0) measurable_const
    (fun y a ha ↦ by simp [neg_nonpos.2 (hr_nonneg y a ha)]) i
  have hzero : ∫⁻ ω, ENNReal.ofReal (-reward (ω i).1 (ω i).2) ∂trajLaw trans ϕ x = 0 :=
    le_antisymm (hle.trans (by simp)) zero_le
  filter_upwards [(lintegral_eq_zero_iff (hf.comp (measurable_pi_apply i))).1 hzero] with ω hω
  linarith [ENNReal.ofReal_eq_zero.1 hω]

/-- When `0 ≤ α`, `reward` is nonnegative on feasible actions, and `ennrealPolicyValue < ⊤`,
`policyValue` coincides with the Bochner expectation of `∑' i, α ^ i * reward (ω i).1 (ω i).2`. -/
theorem policyValue_eq_integral_tsum {reward : X → A → ℝ}
    (hr_meas : Measurable (Function.uncurry reward)) {α : ℝ} (hα : 0 ≤ α)
    (hr_nonneg : ∀ x, ∀ a ∈ feasibleActions x, 0 ≤ reward x a)
    (ϕ : RandPolicy feasibleActions) {x : X} (hfin : ennrealPolicyValue trans reward α ϕ x < ⊤) :
    policyValue trans reward α ϕ x =
      ∫ ω, (∑' i : ℕ, α ^ i * reward (ω i).1 (ω i).2) ∂trajLaw trans ϕ x := by
  let F : (ℕ → X × A) → ℝ≥0∞ := fun ω ↦ ∑' i : ℕ, ennrealStepReward reward α i (ω i)
  have hmF : Measurable F := Measurable.tsum fun i ↦
    (measurable_ennrealStepReward hr_meas α i).comp (measurable_pi_apply i)
  have hF_lt : ∀ᵐ ω ∂trajLaw trans ϕ x, F ω < ⊤ := ae_lt_top hmF hfin.ne
  have hnn_all : ∀ᵐ ω ∂trajLaw trans ϕ x, ∀ i : ℕ, 0 ≤ α ^ i * reward (ω i).1 (ω i).2 :=
    ae_all_iff.2 fun i ↦ (ae_reward_nonneg_trajLaw trans hr_meas hr_nonneg ϕ x i).mono
      fun _ hω ↦ mul_nonneg (pow_nonneg hα i) hω
  have hae_eq : (fun ω ↦ (F ω).toReal) =ᵐ[trajLaw trans ϕ x]
      fun ω ↦ ∑' i : ℕ, α ^ i * reward (ω i).1 (ω i).2 := by
    filter_upwards [hF_lt, hnn_all] with ω hω_fin hω_nn
    have hne : ∀ i, ennrealStepReward reward α i (ω i) ≠ ⊤ := ne_top_of_tsum_ne_top hω_fin.ne
    let g : ℕ → ℝ≥0 := fun i ↦ (ennrealStepReward reward α i (ω i)).toNNReal
    have hg_coe : ∀ i, (g i : ℝ≥0∞) = ennrealStepReward reward α i (ω i) :=
      fun i ↦ ENNReal.coe_toNNReal (hne i)
    have hsum_g : Summable g :=
      ENNReal.tsum_coe_ne_top_iff_summable.1 (by simpa [hg_coe] using hω_fin.ne)
    have hF_coe : F ω = ↑(∑' i, g i) := by simp_rw [F, ← hg_coe, ENNReal.coe_tsum hsum_g]
    rw [hF_coe, ENNReal.coe_toReal, NNReal.coe_tsum]
    congr 1 with i
    exact ENNReal.toReal_ofReal (hω_nn i)
  rw [policyValue, ennrealPolicyValue, ← integral_toReal hmF.aemeasurable hF_lt]
  exact integral_congr_ae hae_eq

end PolicyValues

section BellmanOperators

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] {feasibleActions : X → Finset A}
  (h_ne : ∀ x, (feasibleActions x).Nonempty) (trans : Kernel (X × A) X)

/-- Extended-nonnegative Bellman optimality operator over finite state-dependent action sets. -/
@[expose]
noncomputable def ennrealBellmanOp (reward : X → A → ℝ) (α : ℝ) (u : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  (feasibleActions x).sup' (h_ne x) fun a ↦
    ENNReal.ofReal (reward x a) + ENNReal.ofReal α * ∫⁻ x', u x' ∂trans (x, a)

lemma ennrealBellmanOp_def (reward : X → A → ℝ) (α : ℝ) (u : X → ℝ≥0∞) (x : X) :
    ennrealBellmanOp h_ne trans reward α u x = (feasibleActions x).sup' (h_ne x) fun a ↦
      ENNReal.ofReal (reward x a) + ENNReal.ofReal α * ∫⁻ x', u x' ∂trans (x, a) := rfl

lemma le_ennrealBellmanOp (reward : X → A → ℝ) (α : ℝ) (u : X → ℝ≥0∞)
    {x : X} {a : A} (ha : a ∈ feasibleActions x) :
    ENNReal.ofReal (reward x a) + ENNReal.ofReal α * ∫⁻ x', u x' ∂trans (x, a) ≤
      ennrealBellmanOp h_ne trans reward α u x :=
  Finset.le_sup'
    (fun b ↦ ENNReal.ofReal (reward x b) + ENNReal.ofReal α * ∫⁻ x', u x' ∂trans (x, b)) ha

@[grind =]
lemma ennrealBellmanOp_le_iff (reward : X → A → ℝ) (α : ℝ) (u : X → ℝ≥0∞) (x : X) (c : ℝ≥0∞) :
    ennrealBellmanOp h_ne trans reward α u x ≤ c ↔
      ∀ a ∈ feasibleActions x,
        ENNReal.ofReal (reward x a) + ENNReal.ofReal α * ∫⁻ x', u x' ∂trans (x, a) ≤ c :=
  Finset.sup'_le_iff _ _

lemma ennrealBellmanOp_mono (reward : X → A → ℝ) (α : ℝ) {u w : X → ℝ≥0∞} (huw : u ≤ w) :
    ennrealBellmanOp h_ne trans reward α u ≤ ennrealBellmanOp h_ne trans reward α w := fun x ↦
  (ennrealBellmanOp_le_iff h_ne trans reward α u x _).2 fun _ ha ↦
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (lintegral_mono fun x' ↦ huw x') zero_le)).trans
      (le_ennrealBellmanOp h_ne trans reward α w ha)

/-- Extended-nonnegative dynamic programming value-iteration sequence (`v₀ = 0`,
`v_{n+1} = T v_n`). -/
@[expose]
noncomputable def ennrealDpIter (reward : X → A → ℝ) (α : ℝ) : ℕ → X → ℝ≥0∞
  | 0 => 0
  | n + 1 => ennrealBellmanOp h_ne trans reward α (ennrealDpIter reward α n)

@[simp, grind =]
lemma ennrealDpIter_zero (reward : X → A → ℝ) (α : ℝ) :
    ennrealDpIter h_ne trans reward α 0 = 0 := rfl

@[simp, grind =]
lemma ennrealDpIter_succ (reward : X → A → ℝ) (α : ℝ) (n : ℕ) :
    ennrealDpIter h_ne trans reward α (n + 1) =
      ennrealBellmanOp h_ne trans reward α (ennrealDpIter h_ne trans reward α n) := rfl

lemma ennrealDpIter_mono (reward : X → A → ℝ) (α : ℝ) :
    Monotone (ennrealDpIter h_ne trans reward α) :=
  monotone_nat_of_le_succ fun n ↦ by
    induction n with
    | zero => exact fun _ ↦ zero_le
    | succ k ih => exact ennrealBellmanOp_mono h_ne trans reward α ih

/-- Real-valued Bellman optimality operator over finite state-dependent action sets. -/
@[expose]
noncomputable def bellmanOp (reward : X → A → ℝ) (α : ℝ) (v : X → ℝ) (x : X) : ℝ :=
  (feasibleActions x).sup' (h_ne x) fun a ↦ reward x a + α * ∫ x', v x' ∂trans (x, a)

lemma bellmanOp_def (reward : X → A → ℝ) (α : ℝ) (v : X → ℝ) (x : X) :
    bellmanOp h_ne trans reward α v x =
      (feasibleActions x).sup' (h_ne x) fun a ↦ reward x a + α * ∫ x', v x' ∂trans (x, a) := rfl

lemma le_bellmanOp (reward : X → A → ℝ) (α : ℝ) (v : X → ℝ)
    {x : X} {a : A} (ha : a ∈ feasibleActions x) :
    reward x a + α * ∫ x', v x' ∂trans (x, a) ≤ bellmanOp h_ne trans reward α v x :=
  Finset.le_sup' (fun b ↦ reward x b + α * ∫ x', v x' ∂trans (x, b)) ha

@[grind =]
lemma bellmanOp_le_iff (reward : X → A → ℝ) (α : ℝ) (v : X → ℝ) (x : X) (c : ℝ) :
    bellmanOp h_ne trans reward α v x ≤ c ↔
      ∀ a ∈ feasibleActions x, reward x a + α * ∫ x', v x' ∂trans (x, a) ≤ c :=
  Finset.sup'_le_iff _ _

/-- Real-valued dynamic programming value-iteration sequence (`v₀ = 0`, `v_{n+1} = T v_n`). -/
@[expose]
noncomputable def dpIter (reward : X → A → ℝ) (α : ℝ) : ℕ → X → ℝ
  | 0 => 0
  | n + 1 => bellmanOp h_ne trans reward α (dpIter reward α n)

@[simp, grind =]
lemma dpIter_zero (reward : X → A → ℝ) (α : ℝ) : dpIter h_ne trans reward α 0 = 0 := rfl

@[simp, grind =]
lemma dpIter_succ (reward : X → A → ℝ) (α : ℝ) (n : ℕ) :
    dpIter h_ne trans reward α (n + 1) =
      bellmanOp h_ne trans reward α (dpIter h_ne trans reward α n) := rfl

lemma dpIter_nonneg {reward : X → A → ℝ} (hr_nonneg : ∀ x, ∀ a ∈ feasibleActions x, 0 ≤ reward x a)
    {α : ℝ} (hα : 0 ≤ α) : ∀ n x, 0 ≤ dpIter h_ne trans reward α n x
  | 0, _ => le_rfl
  | n + 1, x => by
    obtain ⟨a, ha⟩ := h_ne x
    have hnn := dpIter_nonneg (reward := reward) hr_nonneg hα n
    exact (add_nonneg (hr_nonneg x a ha)
      (mul_nonneg hα (integral_nonneg (μ := trans (x, a)) hnn))).trans
      (le_bellmanOp h_ne trans reward α _ ha)

/-- Compatibility between `ennrealBellmanOp` and `bellmanOp` for nonnegative functions. -/
theorem ennrealBellmanOp_ofReal {reward : X → A → ℝ}
    (hr_nonneg : ∀ x, ∀ a ∈ feasibleActions x, 0 ≤ reward x a) {α : ℝ} (hα : 0 ≤ α)
    {v : X → ℝ} (hv_nn : ∀ x, 0 ≤ v x)
    (hv_int : α ≠ 0 → ∀ x, ∀ a ∈ feasibleActions x, Integrable v (trans (x, a))) (x : X) :
    ennrealBellmanOp h_ne trans reward α (fun x' ↦ ENNReal.ofReal (v x')) x =
      ENNReal.ofReal (bellmanOp h_ne trans reward α v x) := by
  rw [ennrealBellmanOp, bellmanOp, Finset.apply_sup'_eq_sup'_comp (h_ne x) ENNReal.ofReal
    (fun r₁ r₂ ↦ Monotone.map_sup (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h) r₁ r₂)]
  refine Finset.sup'_congr (h_ne x) rfl fun a ha ↦ ?_
  rw [Function.comp_apply, ENNReal.ofReal_add (hr_nonneg x a ha)
    (mul_nonneg hα (integral_nonneg hv_nn)), ENNReal.ofReal_mul hα]
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simp
  · rw [ofReal_integral_eq_lintegral_ofReal (hv_int hα_pos.ne' x a ha) (Eventually.of_forall hv_nn)]

/-- When `dpIter` iterates are integrable along feasible transitions, `ennrealDpIter` equals
`ENNReal.ofReal ∘ dpIter`. -/
theorem ennrealDpIter_eq_ofReal_dpIter {reward : X → A → ℝ}
    (hr_nonneg : ∀ x, ∀ a ∈ feasibleActions x, 0 ≤ reward x a) {α : ℝ} (hα : 0 ≤ α) :
    ∀ n, (∀ k < n, ∀ x, ∀ a ∈ feasibleActions x,
        Integrable (dpIter h_ne trans reward α k) (trans (x, a))) →
      ∀ x, ennrealDpIter h_ne trans reward α n x = ENNReal.ofReal (dpIter h_ne trans reward α n x)
  | 0, _, _ => by simp
  | n + 1, hint, x => by
    have ih := ennrealDpIter_eq_ofReal_dpIter hr_nonneg hα n
      (fun k hk ↦ hint k (Nat.lt_succ_of_lt hk))
    rw [ennrealDpIter_succ, dpIter_succ, (funext ih : ennrealDpIter h_ne trans reward α n = _)]
    exact ennrealBellmanOp_ofReal h_ne trans hr_nonneg hα
      (dpIter_nonneg h_ne trans hr_nonneg hα n)
      (fun _ y a ha ↦ hint n (Nat.lt_succ_self n) y a ha) x

end BellmanOperators

/-! ### Bertsekas–Shreve Chapter 9 dynamic programming theorems -/

section UpperBounds

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] {feasibleActions : X → Finset A}
  (h_ne : ∀ x, (feasibleActions x).Nonempty) (trans : Kernel (X × A) X) [IsMarkovKernel trans]
  {reward : X → A → ℝ} (hr_meas : Measurable (Function.uncurry reward)) {α : ℝ} (hα : 0 ≤ α)

include hr_meas hα in
/-- For every randomized policy `ϕ`, the `n`-step expected reward is bounded by `ennrealDpIter n`.
-/
theorem ennrealTruncPolicyValue_le_ennrealDpIter (ϕ : RandPolicy feasibleActions) :
    ∀ n x, ennrealTruncPolicyValue trans reward α ϕ n x ≤ ennrealDpIter h_ne trans reward α n x
  | 0, _ => by simp
  | n + 1, x => by
    rw [ennrealTruncPolicyValue_succ trans hr_meas hα ϕ n x, ennrealDpIter_succ]
    have hae : (fun a ↦ ENNReal.ofReal (reward x a) +
        ENNReal.ofReal α * ∫⁻ x₁, ennrealTruncPolicyValue trans reward α (ϕ.shift x a) n x₁
          ∂trans (x, a)) ≤ᵐ[ϕ.actKernel 0 (Fin.elim0, x)]
        fun _ ↦ ennrealBellmanOp h_ne trans reward α (ennrealDpIter h_ne trans reward α n) x := by
      rw [EventuallyLE, ae_iff]
      refine measure_mono_null ?_ (ϕ.admissible 0 (Fin.elim0, x))
      intro a ha hmem
      refine ha ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (lintegral_mono fun x₁ ↦
        ennrealTruncPolicyValue_le_ennrealDpIter (ϕ.shift x a) n x₁) zero_le)).trans ?_)
      exact le_ennrealBellmanOp h_ne trans reward α _ (Finset.mem_coe.1 hmem)
    exact (lintegral_mono_ae hae).trans (by rw [lintegral_const, measure_univ, mul_one])

include hr_meas hα in
/-- Every randomized policy's infinite-horizon value is bounded by `⨆ n, ennrealDpIter n`. -/
theorem ennrealPolicyValue_le_iSup_ennrealDpIter (ϕ : RandPolicy feasibleActions) (x : X) :
    ennrealPolicyValue trans reward α ϕ x ≤ ⨆ n : ℕ, ennrealDpIter h_ne trans reward α n x := by
  rw [← iSup_ennrealTruncPolicyValue trans hr_meas α ϕ x]
  exact iSup_mono fun n ↦ ennrealTruncPolicyValue_le_ennrealDpIter h_ne trans hr_meas hα ϕ n x

include hr_meas hα in
/-- The optimal value over all randomized policies is bounded by `⨆ n, ennrealDpIter n`. -/
theorem ennrealOptValue_le_iSup_ennrealDpIter (x : X) :
    ennrealOptValue (feasibleActions := feasibleActions) trans reward α x ≤
      ⨆ n : ℕ, ennrealDpIter h_ne trans reward α n x :=
  iSup_le fun ϕ ↦ ennrealPolicyValue_le_iSup_ennrealDpIter h_ne trans hr_meas hα ϕ x

end UpperBounds

private lemma integrable_toReal_of_mul_lintegral_lt_top {X A : Type*} [MeasurableSpace X]
    [MeasurableSpace A] (trans : Kernel (X × A) X) {α : ℝ} (hα : 0 ≤ α)
    {u : X → ℝ≥0∞} (hu_meas : Measurable u) (hu_fin : ∀ x, u x < ⊤) (hα0 : α ≠ 0)
    {x : X} {a : A} (hbnd : ENNReal.ofReal α * ∫⁻ x', u x' ∂trans (x, a) < ⊤) :
    Integrable (fun x' ↦ (u x').toReal) (trans (x, a)) := by
  have hα_ne : ENNReal.ofReal α ≠ 0 :=
    (ENNReal.ofReal_pos.2 (lt_of_le_of_ne hα hα0.symm)).ne'
  have hint_lt : ∫⁻ x', u x' ∂trans (x, a) < ⊤ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hα_ne] at hbnd; exact lt_irrefl ⊤ hbnd
  refine ⟨(ENNReal.measurable_toReal.comp hu_meas).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
  simpa [fun x' ↦ ENNReal.ofReal_toReal (hu_fin x').ne] using hint_lt

private lemma lintegral_le_const_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ≥0∞} {c : ℝ≥0∞} (hf : ∀ ω, f ω ≤ c) :
    ∫⁻ ω, f ω ∂μ ≤ c :=
  (lintegral_mono hf).trans_eq (by rw [lintegral_const, measure_univ, mul_one])

section MeasurableBellman

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] {feasibleActions : X → Finset A}
  (h_ne : ∀ x, (feasibleActions x).Nonempty) (trans : Kernel (X × A) X)
  {reward : X → A → ℝ} (hr_meas : Measurable (Function.uncurry reward)) {α : ℝ}
  (hSel : ∀ u : X → ℝ≥0∞, Measurable u → ∃ π : StationaryPolicy feasibleActions, ∀ x,
    ENNReal.ofReal (reward x (π.act x)) + ENNReal.ofReal α * ∫⁻ x', u x' ∂trans (x, π.act x) =
      ennrealBellmanOp h_ne trans reward α u x)

include hr_meas hSel in
/-- Under measurable greedy selection, `ennrealBellmanOp` preserves measurability. -/
theorem measurable_ennrealBellmanOp {u : X → ℝ≥0∞} (hu : Measurable u) :
    Measurable (ennrealBellmanOp h_ne trans reward α u) := by
  obtain ⟨π, hπ⟩ := hSel u hu
  rw [show ennrealBellmanOp h_ne trans reward α u = fun x ↦ ENNReal.ofReal (reward x (π.act x)) +
    ENNReal.ofReal α * ∫⁻ x', u x' ∂trans (x, π.act x) from funext fun x ↦ (hπ x).symm]
  have hp : Measurable fun x : X ↦ (x, π.act x) := measurable_id.prodMk π.measurable_act
  exact (ENNReal.measurable_ofReal.comp (hr_meas.comp hp)).add
    (measurable_const.mul (hu.lintegral_kernel.comp hp))

include hr_meas hSel in
/-- Under measurable greedy selection, every `ennrealDpIter n` is measurable. -/
theorem measurable_ennrealDpIter : ∀ n, Measurable (ennrealDpIter h_ne trans reward α n)
  | 0 => measurable_const
  | n + 1 => measurable_ennrealBellmanOp h_ne trans hr_meas hSel
      (measurable_ennrealDpIter n)

end MeasurableBellman

section StationaryPolicyEquations

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSingletonClass A]
  {feasibleActions : X → Finset A} (trans : Kernel (X × A) X) [IsMarkovKernel trans]
  {reward : X → A → ℝ} (hr_meas : Measurable (Function.uncurry reward)) {α : ℝ} (hα : 0 ≤ α)

include hr_meas hα in
/-- Policy Bellman equation in `ℝ≥0∞` for a deterministic stationary policy `π`. -/
theorem ennrealPolicyValue_stationaryPolicy_eq (π : StationaryPolicy feasibleActions) (x : X) :
    ennrealPolicyValue trans reward α π.toRandPolicy x =
      ENNReal.ofReal (reward x (π.act x)) +
        ENNReal.ofReal α *
          ∫⁻ x', ennrealPolicyValue trans reward α π.toRandPolicy x' ∂trans (x, π.act x) := by
  rw [ennrealPolicyValue_shift trans hr_meas hα π.toRandPolicy x,
    StationaryPolicy.toRandPolicy_actKernel_apply]
  simp_rw [StationaryPolicy.toRandPolicy_shift]
  have hp : Measurable fun a : A ↦ (x, a) := measurable_const.prodMk measurable_id
  exact lintegral_dirac' _ ((ENNReal.measurable_ofReal.comp (hr_meas.comp hp)).add
    (measurable_const.mul
      ((measurable_ennrealPolicyValue trans hr_meas α π.toRandPolicy).lintegral_kernel.comp hp)))

include hr_meas hα in
/-- Real-valued policy Bellman equation for a deterministic stationary policy `π` when its value
function is finite everywhere. -/
theorem policyValue_stationaryPolicy_eq (hr_nonneg : ∀ x, ∀ a ∈ feasibleActions x, 0 ≤ reward x a)
    (π : StationaryPolicy feasibleActions)
    (hfin : ∀ y, ennrealPolicyValue trans reward α π.toRandPolicy y < ⊤) (x : X) :
    policyValue trans reward α π.toRandPolicy x =
      reward x (π.act x) +
        α * ∫ x', policyValue trans reward α π.toRandPolicy x' ∂trans (x, π.act x) := by
  have heq := ennrealPolicyValue_stationaryPolicy_eq trans hr_meas hα π x
  have hr_x : 0 ≤ reward x (π.act x) := hr_nonneg x (π.act x) (π.mem_feasible x)
  have hv_nn : ∀ y, 0 ≤ policyValue trans reward α π.toRandPolicy y :=
    fun y ↦ policyValue_nonneg trans reward α π.toRandPolicy y
  have hrhs_nn : 0 ≤ reward x (π.act x) +
      α * ∫ x', policyValue trans reward α π.toRandPolicy x' ∂trans (x, π.act x) :=
    add_nonneg hr_x (mul_nonneg hα (integral_nonneg hv_nn))
  have hconv : ENNReal.ofReal (reward x (π.act x)) + ENNReal.ofReal α *
        ∫⁻ x', ennrealPolicyValue trans reward α π.toRandPolicy x' ∂trans (x, π.act x) =
      ENNReal.ofReal (reward x (π.act x) +
        α * ∫ x', policyValue trans reward α π.toRandPolicy x' ∂trans (x, π.act x)) := by
    rw [ENNReal.ofReal_add hr_x (mul_nonneg hα (integral_nonneg hv_nn)), ENNReal.ofReal_mul hα]
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · simp
    · have hint : Integrable (policyValue trans reward α π.toRandPolicy) (trans (x, π.act x)) :=
        integrable_toReal_of_mul_lintegral_lt_top trans hα
          (measurable_ennrealPolicyValue trans hr_meas α π.toRandPolicy) hfin hα_pos.ne'
          (le_add_self.trans_lt (heq ▸ hfin x))
      rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hv_nn)]
      simp_rw [policyValue, fun x' ↦ ENNReal.ofReal_toReal (hfin x').ne]
  rw [policyValue, heq, hconv, ENNReal.toReal_ofReal hrhs_nn]

include hr_meas hα in
/-- Exact `k`-step unrolling of any measurable fixed point `u` of the stationary `π`-operator. -/
theorem ennreal_stationary_unroll (π : StationaryPolicy feasibleActions)
    {u : X → ℝ≥0∞} (hu_meas : Measurable u)
    (hu : ∀ x, u x = ENNReal.ofReal (reward x (π.act x)) +
      ENNReal.ofReal α * ∫⁻ x', u x' ∂trans (x, π.act x)) :
    ∀ k x, u x = ennrealTruncPolicyValue trans reward α π.toRandPolicy k x +
      ENNReal.ofReal α ^ k * ∫⁻ ω, u (ω k).1 ∂trajLaw trans π.toRandPolicy x
  | 0, x => by
    rw [ennrealTruncPolicyValue_zero, zero_add, pow_zero, one_mul,
      lintegral_trajLaw_zero trans π.toRandPolicy x (f := fun xa ↦ u xa.1)
        (hu_meas.comp measurable_fst),
      StationaryPolicy.toRandPolicy_actKernel_apply]
    exact (lintegral_dirac' _ (f := fun _ : A ↦ u x) measurable_const).symm
  | k + 1, x => by
    have ih := ennreal_stationary_unroll π hu_meas hu k
    have hm_trunc := measurable_ennrealTruncPolicyValue trans hr_meas α π.toRandPolicy k
    have hm_tail : Measurable fun x₁ : X ↦
        ∫⁻ ω', u (ω' k).1 ∂trajLaw trans π.toRandPolicy x₁ :=
      measurable_lintegral_trajLaw trans π.toRandPolicy
        (hu_meas.comp (measurable_fst.comp (measurable_pi_apply k)))
    rw [hu x, lintegral_congr ih, lintegral_add_left hm_trunc, lintegral_const_mul _ hm_tail,
      mul_add, ← add_assoc, ← mul_assoc, ← pow_succ']
    have hp : Measurable fun a : A ↦ (x, a) := measurable_const.prodMk measurable_id
    congr 1
    · rw [ennrealTruncPolicyValue_succ trans hr_meas hα π.toRandPolicy k x,
        StationaryPolicy.toRandPolicy_actKernel_apply]
      simp_rw [StationaryPolicy.toRandPolicy_shift]
      exact (lintegral_dirac' _ ((ENNReal.measurable_ofReal.comp (hr_meas.comp hp)).add
        (measurable_const.mul (hm_trunc.lintegral_kernel.comp hp)))).symm
    · congr 1
      rw [lintegral_trajLaw_shift trans π.toRandPolicy x (F := fun ω ↦ u (ω (k + 1)).1)
          (hu_meas.comp (measurable_fst.comp (measurable_pi_apply (k + 1)))),
        StationaryPolicy.toRandPolicy_actKernel_apply]
      simp_rw [StationaryPolicy.toRandPolicy_shift, prependTraj_succ]
      exact (lintegral_dirac' _ (hm_tail.lintegral_kernel.comp hp)).symm

end StationaryPolicyEquations

section DynamicProgramming

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSingletonClass A]
  {feasibleActions : X → Finset A} (h_ne : ∀ x, (feasibleActions x).Nonempty)
  (trans : Kernel (X × A) X) [IsMarkovKernel trans]
  {reward : X → A → ℝ} (hr_meas : Measurable (Function.uncurry reward)) {α : ℝ} (hα : 0 ≤ α)
  (hSel : ∀ u : X → ℝ≥0∞, Measurable u → ∃ π : StationaryPolicy feasibleActions, ∀ x,
    ENNReal.ofReal (reward x (π.act x)) + ENNReal.ofReal α * ∫⁻ x', u x' ∂trans (x, π.act x) =
      ennrealBellmanOp h_ne trans reward α u x)

include hr_meas hα hSel in
/-- Under measurable greedy selection, each `ennrealDpIter n` is attained by a Markov policy. -/
theorem exists_markovPolicy_ennrealTruncPolicyValue_eq_ennrealDpIter :
    ∀ n, ∃ π : MarkovPolicy feasibleActions, ∀ x,
      ennrealTruncPolicyValue trans reward α π.toRandPolicy n x =
        ennrealDpIter h_ne trans reward α n x
  | 0 => let ⟨σ, _⟩ := hSel 0 measurable_const; ⟨σ.toMarkovPolicy, fun _ ↦ by simp⟩
  | n + 1 => by
    obtain ⟨π, hπ⟩ := exists_markovPolicy_ennrealTruncPolicyValue_eq_ennrealDpIter n
    obtain ⟨σ, hσ⟩ := hSel _ (measurable_ennrealDpIter h_ne trans hr_meas hSel n)
    refine ⟨MarkovPolicy.cons σ π, fun x ↦ ?_⟩
    have hp : Measurable fun a : A ↦ (x, a) := measurable_const.prodMk measurable_id
    have hm_int : Measurable fun a : A ↦ ENNReal.ofReal (reward x a) + ENNReal.ofReal α *
        ∫⁻ x₁, ennrealDpIter h_ne trans reward α n x₁ ∂trans (x, a) :=
      (ENNReal.measurable_ofReal.comp (hr_meas.comp hp)).add (measurable_const.mul
        ((measurable_ennrealDpIter h_ne trans hr_meas hSel n).lintegral_kernel.comp hp))
    rw [ennrealTruncPolicyValue_succ trans hr_meas hα _ n x,
      MarkovPolicy.toRandPolicy_actKernel_apply, MarkovPolicy.cons_act_zero]
    simp_rw [MarkovPolicy.toRandPolicy_shift, MarkovPolicy.shift_cons, hπ]
    rw [lintegral_dirac' _ hm_int, hσ x, ennrealDpIter_succ]

include hr_meas hα hSel in
/-- Sufficiency of deterministic Markov policies for the optimal `ℝ≥0∞` value function. -/
theorem ennrealOptValue_eq_iSup_markovPolicy (x : X) :
    ennrealOptValue (feasibleActions := feasibleActions) trans reward α x =
      ⨆ π : MarkovPolicy feasibleActions, ennrealPolicyValue trans reward α π.toRandPolicy x := by
  refine le_antisymm ?_ (iSup_le fun π ↦
    ennrealPolicyValue_le_ennrealOptValue trans reward α π.toRandPolicy x)
  refine (ennrealOptValue_le_iSup_ennrealDpIter h_ne trans hr_meas hα x).trans (iSup_le fun n ↦ ?_)
  obtain ⟨π, hπ⟩ := exists_markovPolicy_ennrealTruncPolicyValue_eq_ennrealDpIter
    h_ne trans hr_meas hα hSel n
  exact (hπ x).symm.trans_le <|
    (ennrealTruncPolicyValue_le_ennrealPolicyValue trans reward α π.toRandPolicy n x).trans
      (le_iSup (fun ρ : MarkovPolicy feasibleActions ↦
        ennrealPolicyValue trans reward α ρ.toRandPolicy x) π)

include hr_meas hα hSel in
/-- Real-valued sufficiency of deterministic Markov policies when `ennrealOptValue` is finite. -/
theorem optValue_eq_iSup_markovPolicy {x : X}
    (hfin : ennrealOptValue (feasibleActions := feasibleActions) trans reward α x < ⊤) :
    optValue (feasibleActions := feasibleActions) trans reward α x =
      ⨆ π : MarkovPolicy feasibleActions, policyValue trans reward α π.toRandPolicy x := by
  obtain ⟨σ, _⟩ := hSel 0 measurable_const
  have : Nonempty (MarkovPolicy feasibleActions) := ⟨σ.toMarkovPolicy⟩
  have heq := ennrealOptValue_eq_iSup_markovPolicy h_ne trans hr_meas hα hSel x
  rw [optValue, heq]; exact toReal_iSup_of_lt_top (heq ▸ hfin)

include hr_meas hα hSel in
/-- Dynamic programming value-iteration convergence in `ℝ≥0∞`. -/
theorem iSup_ennrealDpIter_eq_ennrealOptValue (x : X) :
    (⨆ n : ℕ, ennrealDpIter h_ne trans reward α n x) =
      ennrealOptValue (feasibleActions := feasibleActions) trans reward α x := by
  refine le_antisymm (iSup_le fun n ↦ ?_)
    (ennrealOptValue_le_iSup_ennrealDpIter h_ne trans hr_meas hα x)
  obtain ⟨π, hπ⟩ := exists_markovPolicy_ennrealTruncPolicyValue_eq_ennrealDpIter
    h_ne trans hr_meas hα hSel n
  exact (hπ x).symm.trans_le <|
    (ennrealTruncPolicyValue_le_ennrealPolicyValue trans reward α π.toRandPolicy n x).trans
      (ennrealPolicyValue_le_ennrealOptValue trans reward α π.toRandPolicy x)

include hr_meas hα hSel in
/-- Under measurable greedy selection, `ennrealOptValue` is measurable. -/
theorem measurable_ennrealOptValue :
    Measurable (ennrealOptValue (feasibleActions := feasibleActions) trans reward α) := by
  rw [show ennrealOptValue (feasibleActions := feasibleActions) trans reward α =
    fun x ↦ ⨆ n : ℕ, ennrealDpIter h_ne trans reward α n x from
    funext fun x ↦ (iSup_ennrealDpIter_eq_ennrealOptValue h_ne trans hr_meas hα hSel x).symm]
  exact .iSup (measurable_ennrealDpIter h_ne trans hr_meas hSel)

include hr_meas hα hSel in
/-- Bellman optimality equation in `ℝ≥0∞`. -/
theorem ennrealOptValue_eq_ennrealBellmanOp (x : X) :
    ennrealOptValue (feasibleActions := feasibleActions) trans reward α x =
      ennrealBellmanOp h_ne trans reward α
        (ennrealOptValue (feasibleActions := feasibleActions) trans reward α) x := by
  have hopt : ∀ y, ennrealOptValue (feasibleActions := feasibleActions) trans reward α y =
      ⨆ n : ℕ, ennrealDpIter h_ne trans reward α n y :=
    fun y ↦ (iSup_ennrealDpIter_eq_ennrealOptValue h_ne trans hr_meas hα hSel y).symm
  have hshift : (⨆ n : ℕ, ennrealDpIter h_ne trans reward α n x) =
      ⨆ n : ℕ, ennrealDpIter h_ne trans reward α (n + 1) x :=
    le_antisymm
      (iSup_le fun n ↦ (ennrealDpIter_mono h_ne trans reward α (Nat.le_succ n) x).trans
        (le_iSup (fun k ↦ ennrealDpIter h_ne trans reward α (k + 1) x) n))
      (iSup_le fun n ↦ le_iSup (fun k ↦ ennrealDpIter h_ne trans reward α k x) (n + 1))
  rw [hopt x, hshift]; simp_rw [ennrealDpIter_succ, ennrealBellmanOp]
  let Q : ℕ → A → ℝ≥0∞ := fun n a ↦ ENNReal.ofReal (reward x a) +
    ENNReal.ofReal α * ∫⁻ x', ennrealDpIter h_ne trans reward α n x' ∂trans (x, a)
  have hcomm : (⨆ n : ℕ, (feasibleActions x).sup' (h_ne x) (Q n)) =
      (feasibleActions x).sup' (h_ne x) (fun a ↦ ⨆ n : ℕ, Q n a) :=
    le_antisymm
      (iSup_le fun n ↦ (Finset.sup'_le_iff _ _).2 fun a ha ↦
        (le_iSup (fun m ↦ Q m a) n).trans (Finset.le_sup' (fun b ↦ ⨆ m, Q m b) ha))
      ((Finset.sup'_le_iff _ _).2 fun a ha ↦ iSup_mono fun n ↦ Finset.le_sup' (Q n) ha)
  rw [hcomm]; refine Finset.sup'_congr (h_ne x) rfl fun a _ ↦ ?_
  simp_rw [Q, ← ENNReal.add_iSup, ← ENNReal.mul_iSup]
  rw [← lintegral_iSup (measurable_ennrealDpIter h_ne trans hr_meas hSel)
    (ennrealDpIter_mono h_ne trans reward α)]
  simp_rw [← hopt]

include hr_meas hα hSel in
/-- When `ennrealOptValue` is finite everywhere, `ennrealDpIter n = ENNReal.ofReal ∘ dpIter n`. -/
theorem ennrealDpIter_eq_ofReal_dpIter_of_optValue_lt_top
    (hr_nonneg : ∀ x, ∀ a ∈ feasibleActions x, 0 ≤ reward x a)
    (hfin : ∀ x, ennrealOptValue (feasibleActions := feasibleActions) trans reward α x < ⊤) :
    ∀ n x, ennrealDpIter h_ne trans reward α n x = ENNReal.ofReal (dpIter h_ne trans reward α n x)
  | 0, _ => by simp
  | n + 1, x => by
    have ih := ennrealDpIter_eq_ofReal_dpIter_of_optValue_lt_top hr_nonneg hfin n
    have hdp_lt : ∀ m y, ennrealDpIter h_ne trans reward α m y < ⊤ := fun m y ↦
      ((le_iSup (fun k ↦ ennrealDpIter h_ne trans reward α k y) m).trans_eq
        (iSup_ennrealDpIter_eq_ennrealOptValue h_ne trans hr_meas hα hSel y)).trans_lt (hfin y)
    have htoReal : dpIter h_ne trans reward α n =
        fun y ↦ (ennrealDpIter h_ne trans reward α n y).toReal := funext fun y ↦ by
      rw [ih y, ENNReal.toReal_ofReal (dpIter_nonneg h_ne trans hr_nonneg hα n y)]
    rw [ennrealDpIter_succ, dpIter_succ, (funext ih : ennrealDpIter h_ne trans reward α n = _)]
    refine ennrealBellmanOp_ofReal h_ne trans hr_nonneg hα
      (dpIter_nonneg h_ne trans hr_nonneg hα n) (fun hα0 y a ha ↦ ?_) x
    rw [htoReal]
    exact integrable_toReal_of_mul_lintegral_lt_top trans hα
      (measurable_ennrealDpIter h_ne trans hr_meas hSel n) (hdp_lt n) hα0
      ((le_add_self.trans (le_ennrealBellmanOp h_ne trans reward α _ ha)).trans_lt
        (hdp_lt (n + 1) y))

include hr_meas hα hSel in
/-- Real-valued dynamic programming value-iteration convergence. -/
theorem tendsto_dpIter_optValue (hr_nonneg : ∀ x, ∀ a ∈ feasibleActions x, 0 ≤ reward x a)
    (hfin : ∀ x, ennrealOptValue (feasibleActions := feasibleActions) trans reward α x < ⊤)
    (x : X) :
    Tendsto (fun n ↦ dpIter h_ne trans reward α n x) atTop
      (𝓝 (optValue (feasibleActions := feasibleActions) trans reward α x)) := by
  have h1 : Tendsto (fun n ↦ ennrealDpIter h_ne trans reward α n x) atTop
      (𝓝 (ennrealOptValue (feasibleActions := feasibleActions) trans reward α x)) := by
    rw [← iSup_ennrealDpIter_eq_ennrealOptValue h_ne trans hr_meas hα hSel x]
    exact tendsto_atTop_iSup fun _ _ hmn ↦ ennrealDpIter_mono h_ne trans reward α hmn x
  have h2 := (ENNReal.tendsto_toReal (hfin x).ne).comp h1
  have hfn : (fun n ↦ (ennrealDpIter h_ne trans reward α n x).toReal) =
      fun n ↦ dpIter h_ne trans reward α n x := funext fun n ↦ by
    rw [ennrealDpIter_eq_ofReal_dpIter_of_optValue_lt_top
      h_ne trans hr_meas hα hSel hr_nonneg hfin n x,
      ENNReal.toReal_ofReal (dpIter_nonneg h_ne trans hr_nonneg hα n x)]
  simpa [Function.comp_def, hfn, optValue] using h2

include hr_meas hα hSel in
/-- Real-valued Bellman optimality equation. -/
theorem optValue_eq_bellmanOp (hr_nonneg : ∀ x, ∀ a ∈ feasibleActions x, 0 ≤ reward x a)
    (hfin : ∀ x, ennrealOptValue (feasibleActions := feasibleActions) trans reward α x < ⊤)
    (x : X) :
    optValue (feasibleActions := feasibleActions) trans reward α x =
      bellmanOp h_ne trans reward α
        (optValue (feasibleActions := feasibleActions) trans reward α) x := by
  let u := ennrealOptValue (feasibleActions := feasibleActions) trans reward α
  let v := optValue (feasibleActions := feasibleActions) trans reward α
  have hv_nn : ∀ y, 0 ≤ v y := fun y ↦ optValue_nonneg (feasibleActions := feasibleActions)
    trans reward α y
  have hbell := ennrealOptValue_eq_ennrealBellmanOp h_ne trans hr_meas hα hSel x
  have hreal := ennrealBellmanOp_ofReal h_ne trans hr_nonneg hα hv_nn (fun hα0 y a ha ↦ ?_) x
  · simp_rw [show ∀ y, ENNReal.ofReal (v y) = u y from fun y ↦ ENNReal.ofReal_toReal (hfin y).ne]
      at hreal
    obtain ⟨a₀, ha₀⟩ := h_ne x
    have hb_nn : 0 ≤ bellmanOp h_ne trans reward α v x :=
      (add_nonneg (hr_nonneg x a₀ ha₀) (mul_nonneg hα (integral_nonneg hv_nn))).trans
        (le_bellmanOp h_ne trans reward α v ha₀)
    rw [optValue, hbell, hreal, ENNReal.toReal_ofReal hb_nn]
  · exact integrable_toReal_of_mul_lintegral_lt_top trans hα
      (measurable_ennrealOptValue h_ne trans hr_meas hα hSel) hfin hα0
      ((le_add_self.trans (le_ennrealBellmanOp h_ne trans reward α u ha)).trans_lt
        ((ennrealOptValue_eq_ennrealBellmanOp h_ne trans hr_meas hα hSel y) ▸ hfin y))

include hr_meas hα hSel in
/-- Necessary and sufficient Bellman optimality criterion for a deterministic stationary policy in
`ℝ≥0∞`. -/
theorem ennrealPolicyValue_stationaryPolicy_eq_ennrealOptValue_iff
    (π : StationaryPolicy feasibleActions) :
    (∀ x, ennrealPolicyValue trans reward α π.toRandPolicy x =
        ennrealOptValue (feasibleActions := feasibleActions) trans reward α x) ↔
      (∀ x, ennrealPolicyValue trans reward α π.toRandPolicy x =
        ennrealBellmanOp h_ne trans reward α
          (ennrealPolicyValue trans reward α π.toRandPolicy) x) := by
  refine ⟨fun h x ↦ funext h ▸ ennrealOptValue_eq_ennrealBellmanOp h_ne trans hr_meas hα hSel x,
    fun h x ↦ ?_⟩
  refine le_antisymm (ennrealPolicyValue_le_ennrealOptValue trans reward α π.toRandPolicy x) ?_
  rw [← iSup_ennrealDpIter_eq_ennrealOptValue h_ne trans hr_meas hα hSel x]
  refine iSup_le fun n ↦ ?_
  have hle : ∀ m y, ennrealDpIter h_ne trans reward α m y ≤
      ennrealPolicyValue trans reward α π.toRandPolicy y := by
    intro m; induction m with
    | zero => exact fun _ ↦ zero_le
    | succ k ih =>
      intro y; rw [ennrealDpIter_succ, h y]
      exact ennrealBellmanOp_mono h_ne trans _ _ ih y
  exact hle n x

include hr_meas hα hSel in
/-- Real-valued Bellman optimality criterion for a deterministic stationary policy. -/
theorem policyValue_stationaryPolicy_eq_optValue_iff
    (hr_nonneg : ∀ x, ∀ a ∈ feasibleActions x, 0 ≤ reward x a)
    (hfin : ∀ x, ennrealOptValue (feasibleActions := feasibleActions) trans reward α x < ⊤)
    (π : StationaryPolicy feasibleActions) :
    (∀ x, policyValue trans reward α π.toRandPolicy x =
        optValue (feasibleActions := feasibleActions) trans reward α x) ↔
      (∀ x, policyValue trans reward α π.toRandPolicy x =
        bellmanOp h_ne trans reward α (policyValue trans reward α π.toRandPolicy) x) := by
  have hp_lt : ∀ y, ennrealPolicyValue trans reward α π.toRandPolicy y < ⊤ := fun y ↦
    (ennrealPolicyValue_le_ennrealOptValue trans reward α π.toRandPolicy y).trans_lt (hfin y)
  refine ⟨fun h x ↦ funext h ▸ optValue_eq_bellmanOp h_ne trans hr_meas hα hSel hr_nonneg hfin x,
    fun h x ↦ ?_⟩
  have henn : ∀ y, ennrealPolicyValue trans reward α π.toRandPolicy y =
      ennrealBellmanOp h_ne trans reward α
        (ennrealPolicyValue trans reward α π.toRandPolicy) y := by
    intro y
    have hreal := ennrealBellmanOp_ofReal h_ne trans hr_nonneg hα
      (v := policyValue trans reward α π.toRandPolicy)
      (fun z ↦ policyValue_nonneg trans reward α π.toRandPolicy z) (fun hα0 z a ha ↦ ?_) y
    · simp_rw [policyValue, fun z ↦ ENNReal.ofReal_toReal (hp_lt z).ne] at hreal
      rw [hreal, ← h y, policyValue, ENNReal.ofReal_toReal (hp_lt y).ne]
    · exact integrable_toReal_of_mul_lintegral_lt_top trans hα
        (measurable_ennrealPolicyValue trans hr_meas α π.toRandPolicy) hp_lt hα0
        ((mul_le_mul_of_nonneg_left (lintegral_mono fun x' ↦
          ennrealPolicyValue_le_ennrealOptValue trans reward α π.toRandPolicy x') zero_le).trans_lt
          ((le_add_self.trans (le_ennrealBellmanOp h_ne trans reward α _ ha)).trans_lt
            ((ennrealOptValue_eq_ennrealBellmanOp h_ne trans hr_meas hα hSel z) ▸ hfin z)))
  rw [policyValue, optValue, (ennrealPolicyValue_stationaryPolicy_eq_ennrealOptValue_iff
    h_ne trans hr_meas hα hSel π).2 henn x]

include hr_meas hα hSel in
/-- Existence of an optimal deterministic stationary policy in the uniformly bounded `(D)` regime
with `0 ≤ α < 1`. -/
theorem exists_optimal_stationaryPolicy_of_bdd (hα₁ : α < 1)
    (hbdd : ∃ M : ℝ≥0, ∀ x,
      ennrealOptValue (feasibleActions := feasibleActions) trans reward α x ≤ M) :
    ∃ π : StationaryPolicy feasibleActions,
      (∀ x, ennrealPolicyValue trans reward α π.toRandPolicy x =
        ennrealOptValue (feasibleActions := feasibleActions) trans reward α x) ∧
      (∀ x, policyValue trans reward α π.toRandPolicy x =
        optValue (feasibleActions := feasibleActions) trans reward α x) := by
  obtain ⟨M, hM⟩ := hbdd
  have hu_meas : Measurable (ennrealOptValue (feasibleActions := feasibleActions) trans reward α) :=
    measurable_ennrealOptValue h_ne trans hr_meas hα hSel
  obtain ⟨π, hπ⟩ := hSel _ hu_meas
  have hu_eq : ∀ x, ennrealOptValue (feasibleActions := feasibleActions) trans reward α x =
      ENNReal.ofReal (reward x (π.act x)) + ENNReal.ofReal α *
        ∫⁻ x', ennrealOptValue (feasibleActions := feasibleActions) trans reward α x'
          ∂trans (x, π.act x) := fun x ↦
    (ennrealOptValue_eq_ennrealBellmanOp h_ne trans hr_meas hα hSel x).trans (hπ x).symm
  have hr_lt : Real.toNNReal α < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal α hα]; exact hα₁
  have hpow : Tendsto (fun k : ℕ ↦ ENNReal.ofReal α ^ k * (M : ℝ≥0∞)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0) * M = 0 := zero_mul M
    have hcoe := ENNReal.tendsto_coe.2
      (h0 ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one zero_le hr_lt).mul_const M)
    rw [ENNReal.coe_zero] at hcoe
    have hfn : (fun k : ℕ ↦ (((Real.toNNReal α) ^ k * M : ℝ≥0) : ℝ≥0∞)) =
        fun k : ℕ ↦ ENNReal.ofReal α ^ k * (M : ℝ≥0∞) :=
      funext fun k ↦ by rw [ENNReal.coe_mul, ENNReal.coe_pow]; rfl
    exact hfn ▸ hcoe
  have hopt_enn : ∀ x, ennrealPolicyValue trans reward α π.toRandPolicy x =
      ennrealOptValue (feasibleActions := feasibleActions) trans reward α x := by
    intro x
    refine le_antisymm (ennrealPolicyValue_le_ennrealOptValue trans reward α π.toRandPolicy x) ?_
    have hlim : Tendsto (fun k : ℕ ↦ ennrealPolicyValue trans reward α π.toRandPolicy x +
        ENNReal.ofReal α ^ k * (M : ℝ≥0∞)) atTop
        (𝓝 (ennrealPolicyValue trans reward α π.toRandPolicy x)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hpow
    refine ge_of_tendsto' hlim fun k ↦ ?_
    rw [ennreal_stationary_unroll trans hr_meas hα π hu_meas hu_eq k x]
    exact add_le_add
      (ennrealTruncPolicyValue_le_ennrealPolicyValue trans reward α π.toRandPolicy k x)
      (mul_le_mul_of_nonneg_left
        (lintegral_le_const_prob (trajLaw trans π.toRandPolicy x) fun ω ↦ hM (ω k).1) zero_le)
  exact ⟨π, hopt_enn, fun x ↦ by rw [policyValue, optValue, hopt_enn x]⟩

end DynamicProgramming

end Papers.arxiv_2309_03752
