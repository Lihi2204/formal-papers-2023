module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Song Bo, Bernard T. Agyeman, Xunyuan Yin,
and Jinfeng Liu, "Control invariant set enhanced safe reinforcement learning: improved sampling
efficiency, guaranteed stability and robustness", arXiv:2305.15602 (v1),
https://arxiv.org/abs/2305.15602. Original paper copyright (c) 2023 Song Bo, Bernard T. Agyeman,
Xunyuan Yin, and Jinfeng Liu, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2305_15602.Defs
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

import Mathlib.Tactic.Linarith

/-!
# Section 2 Preliminaries for CIS-Enhanced Safe RL (`arXiv:2305.15602v1`)

Formalization of Section 2 (`Main_v4.tex`) of Song Bo, Bernard T. Agyeman, Xunyuan Yin, and
Jinfeng Liu, *"Control invariant set enhanced safe reinforcement learning: improved sampling
efficiency, guaranteed stability and robustness"* (`arXiv:2305.15602v1`):
1. MDP kernels (`\label{eqn:state_transition}`, Eqs. (2)–(4), (8)), Ionescu–Tulcea trajectory
   measures, trajectory discounted returns, safe and optimal policy predicates, and a concrete
   3-state MDP witness.
2. Control invariant sets (`\label{def:cis}`) and robust control invariant sets
   (`\label{def:rcis}`), feedback trajectory invariance, policy existence, and polytope convexity
   and closedness.
3. Hamilton–Jacobi reachability (`\label{eqn:HJ}`, Remark 1): value function, safe set,
   boundedness/positivity bridges, boundary attainment gap, and constraint-vs.-CIS separation.
4. Concrete 2D coupled polytopic CIS and RCIS witness.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2305_15602

/-! ### 1. MDP Kernels, Trajectory Measures, and RL Problem Formulations -/

section ReinforcementLearningMDP

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section Kernels

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

/-- Deterministic feedback policy `π : X → U` embedded as a Markov kernel `Kernel X U`. -/
@[expose] noncomputable def deterministicPolicyKernel (π : X → U) (hπ : Measurable π) :
    Kernel X U := Kernel.deterministic π hπ

/-- Definitional identity for `deterministicPolicyKernel`. -/
theorem deterministicPolicyKernel_def (π : X → U) (hπ : Measurable π) :
    deterministicPolicyKernel π hπ = Kernel.deterministic π hπ := rfl

/-- Evaluation of `deterministicPolicyKernel` at `x : X`. -/
@[simp, grind =] lemma deterministicPolicyKernel_apply (π : X → U) (hπ : Measurable π)
    (x : X) : deterministicPolicyKernel π hπ x = Measure.dirac (π x) :=
  Kernel.deterministic_apply hπ x

/-- Every deterministic policy kernel is a Markov kernel. -/
instance isMarkovKernel_deterministicPolicyKernel (π : X → U) (hπ : Measurable π) :
    IsMarkovKernel (deterministicPolicyKernel π hπ) := by
  rw [deterministicPolicyKernel_def]; infer_instance

/-- One-step closed-loop distribution over RL data tuples `(x_k, u_k, r_{k+1}, x_{k+1})`. -/
@[expose] noncomputable def closedLoopTupleKernel (P : Kernel (X × U) (ℝ × X))
    (π : Kernel X U) : Kernel X (RLDataTuple X U) := Kernel.id ×ₖ (π ⊗ₖ P)

/-- Definitional identity for `closedLoopTupleKernel`. -/
theorem closedLoopTupleKernel_def (P : Kernel (X × U) (ℝ × X)) (π : Kernel X U) :
    closedLoopTupleKernel P π = Kernel.id ×ₖ (π ⊗ₖ P) := rfl

/-- Application of `closedLoopTupleKernel` to a state `x : X`. -/
@[simp, grind =] lemma closedLoopTupleKernel_apply (P : Kernel (X × U) (ℝ × X))
    (π : Kernel X U) (x : X) :
    closedLoopTupleKernel P π x = (Kernel.id ×ₖ (π ⊗ₖ P)) x := rfl

/-- Closed-loop RL data tuple kernel of Markov kernels is a Markov kernel. -/
instance isMarkovKernel_closedLoopTupleKernel (P : Kernel (X × U) (ℝ × X)) (π : Kernel X U)
    [IsMarkovKernel P] [IsMarkovKernel π] : IsMarkovKernel (closedLoopTupleKernel P π) := by
  rw [closedLoopTupleKernel_def]; infer_instance

/-- Closed-loop next-state transition kernel `Kernel X X` marginalizing onto `x_{k+1}`. -/
@[expose] noncomputable def closedLoopStateKernel (P : Kernel (X × U) (ℝ × X))
    (π : Kernel X U) : Kernel X X := (P ∘ₖ (Kernel.id ×ₖ π)).snd

/-- Definitional identity for `closedLoopStateKernel`. -/
theorem closedLoopStateKernel_def (P : Kernel (X × U) (ℝ × X)) (π : Kernel X U) :
    closedLoopStateKernel P π = (P ∘ₖ (Kernel.id ×ₖ π)).snd := rfl

/-- Application of `closedLoopStateKernel` to a state `x : X`. -/
@[simp, grind =] lemma closedLoopStateKernel_apply (P : Kernel (X × U) (ℝ × X))
    (π : Kernel X U) (x : X) :
    closedLoopStateKernel P π x = (P ∘ₖ (Kernel.id ×ₖ π)).snd x := rfl

/-- Closed-loop state transition kernel of Markov kernels is a Markov kernel. -/
instance isMarkovKernel_closedLoopStateKernel (P : Kernel (X × U) (ℝ × X)) (π : Kernel X U)
    [IsMarkovKernel P] [IsMarkovKernel π] : IsMarkovKernel (closedLoopStateKernel P π) := by
  rw [closedLoopStateKernel_def]; infer_instance

/-- Next-state marginal of `closedLoopTupleKernel` coincides with `closedLoopStateKernel`. -/
theorem closedLoopTupleKernel_map_nextState (P : Kernel (X × U) (ℝ × X)) (π : Kernel X U)
    [IsMarkovKernel P] [IsMarkovKernel π] (x : X) :
    (closedLoopTupleKernel P π x).map (fun d : RLDataTuple X U ↦ d.2.2.2) =
      closedLoopStateKernel P π x := by
  ext s hs
  have hm : Measurable (fun d : RLDataTuple X U ↦ d.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  rw [Measure.map_apply hm hs, closedLoopTupleKernel_apply, Kernel.id_prod_apply' _ _ (hm hs),
    closedLoopStateKernel_apply, Kernel.snd_apply' _ _ hs,
    Kernel.comp_apply' _ _ _ (measurable_snd hs),
    Kernel.lintegral_id_prod (Kernel.measurable_coe _ (measurable_snd hs)) π x]
  have hpre : Prod.mk x ⁻¹' ((fun d : RLDataTuple X U ↦ d.2.2.2) ⁻¹' s) =
      (Prod.snd ∘ Prod.snd) ⁻¹' s := rfl
  rw [hpre, Kernel.compProd_apply (measurable_snd.comp measurable_snd hs)]; rfl

/-- Action marginal of `closedLoopTupleKernel` coincides with the policy kernel `π`. -/
theorem closedLoopTupleKernel_map_action (P : Kernel (X × U) (ℝ × X)) (π : Kernel X U)
    [IsMarkovKernel P] [IsMarkovKernel π] (x : X) :
    (closedLoopTupleKernel P π x).map (fun d : RLDataTuple X U ↦ d.2.1) = π x := by
  ext s hs
  have hm : Measurable (fun d : RLDataTuple X U ↦ d.2.1) := measurable_fst.comp measurable_snd
  rw [Measure.map_apply hm hs, closedLoopTupleKernel_apply, Kernel.id_prod_apply' _ _ (hm hs)]
  have hpre : Prod.mk x ⁻¹' ((fun d : RLDataTuple X U ↦ d.2.1) ⁻¹' s) = Prod.fst ⁻¹' s := rfl
  rw [hpre, Kernel.compProd_preimage_fst hs]

/-- MDP transition kernel induced by nonlinear dynamics `f`, reward `r`, and disturbance `ν`. -/
@[expose] noncomputable def nonlinearEnvKernel {W : Type*} [MeasurableSpace W]
    (f : X → U → W → X) (r : X → U → X → ℝ) (ν : Kernel (X × U) W) :
    Kernel (X × U) (ℝ × X) :=
  (Kernel.id ×ₖ ν).map fun p ↦ (r p.1.1 p.1.2 (f p.1.1 p.1.2 p.2), f p.1.1 p.1.2 p.2)

/-- Definitional identity for `nonlinearEnvKernel`. -/
theorem nonlinearEnvKernel_def {W : Type*} [MeasurableSpace W]
    (f : X → U → W → X) (r : X → U → X → ℝ) (ν : Kernel (X × U) W) :
    nonlinearEnvKernel f r ν =
      (Kernel.id ×ₖ ν).map fun p ↦ (r p.1.1 p.1.2 (f p.1.1 p.1.2 p.2), f p.1.1 p.1.2 p.2) :=
  rfl

/-- Application of `nonlinearEnvKernel` to a state-action pair. -/
@[simp, grind =] lemma nonlinearEnvKernel_apply {W : Type*} [MeasurableSpace W]
    (f : X → U → W → X) (r : X → U → X → ℝ) (ν : Kernel (X × U) W) (xu : X × U) :
    nonlinearEnvKernel f r ν xu =
      ((Kernel.id ×ₖ ν).map fun p ↦ (r p.1.1 p.1.2 (f p.1.1 p.1.2 p.2), f p.1.1 p.1.2 p.2))
        xu := rfl

/-- Under measurable dynamics and reward, `nonlinearEnvKernel` of a Markov kernel is Markov. -/
theorem isMarkovKernel_nonlinearEnvKernel {W : Type*} [MeasurableSpace W]
    (f : X → U → W → X) (r : X → U → X → ℝ) (ν : Kernel (X × U) W) [IsMarkovKernel ν]
    (hf : Measurable fun p : (X × U) × W ↦ f p.1.1 p.1.2 p.2)
    (hr : Measurable fun p : (X × U) × W ↦ r p.1.1 p.1.2 (f p.1.1 p.1.2 p.2)) :
    IsMarkovKernel (nonlinearEnvKernel f r ν) := by
  rw [nonlinearEnvKernel_def]; exact Kernel.IsMarkovKernel.map _ (hr.prodMk hf)

/-- Closed-loop state transition kernel under deterministic policy `π` and zero disturbance
recovers `Measure.dirac (nominalStep f x (π x))`. -/
theorem closedLoopStateKernel_deterministic_zero {W : Type*} [MeasurableSpace W] [Zero W]
    (f : X → U → W → X) (r : X → U → X → ℝ) (π : X → U) (hπ : Measurable π)
    (hf : Measurable fun p : (X × U) × W ↦ f p.1.1 p.1.2 p.2)
    (hr : Measurable fun p : (X × U) × W ↦ r p.1.1 p.1.2 (f p.1.1 p.1.2 p.2)) (x : X) :
    closedLoopStateKernel
        (nonlinearEnvKernel f r (Kernel.deterministic (fun _ ↦ (0 : W)) measurable_const))
        (deterministicPolicyKernel π hπ) x = Measure.dirac (nominalStep f x (π x)) := by
  let tr : (X × U) × W → ℝ × X := fun p ↦ (r p.1.1 p.1.2 (f p.1.1 p.1.2 p.2), f p.1.1 p.1.2 p.2)
  have hm : Measurable tr := hr.prodMk hf
  ext s hs
  rw [closedLoopStateKernel_apply, Kernel.snd_apply' _ _ hs,
    Kernel.comp_apply' _ _ _ (measurable_snd hs)]
  have hpi : (Kernel.id ×ₖ deterministicPolicyKernel π hπ) x = Measure.dirac (x, π x) := by
    ext t ht
    rw [Kernel.id_prod_apply' _ _ ht, deterministicPolicyKernel_apply,
      Measure.dirac_apply' _ ht, Measure.dirac_apply' _ (measurable_prodMk_left ht)]; rfl
  rw [hpi, lintegral_dirac' _ (Kernel.measurable_coe _ (measurable_snd hs)),
    nonlinearEnvKernel_apply, Kernel.map_apply' _ hm _ (measurable_snd hs),
    Kernel.id_prod_apply' _ _ (hm (measurable_snd hs)),
    Kernel.deterministic_apply' measurable_const (x, π x)
      (measurable_prodMk_left (hm (measurable_snd hs)))]
  simp only [Set.preimage, Set.mem_ofPred_eq, tr, nominalStep_apply, Measure.dirac_apply' _ hs]; rfl

/-- **Multi-step closed-loop Markov invariance**: if `R` is measurable and
`closedLoopStateKernel P π x R = 1` for every `x ∈ R`, then starting from `x₀ ∈ R`, the `k`-step
closed-loop state kernel concentrates on `R` with probability `1` for all `k`. -/
theorem closedLoopStateKernel_pow_mem_eq_one (P : Kernel (X × U) (ℝ × X)) (π : Kernel X U)
    [IsMarkovKernel P] [IsMarkovKernel π] {R : Set X} (hR : MeasurableSet R)
    (hstep : ∀ x ∈ R, closedLoopStateKernel P π x R = 1) {x₀ : X} (hx₀ : x₀ ∈ R) (k : ℕ) :
    ((closedLoopStateKernel P π) ^ k) x₀ R = 1 := by
  have hmk : ∀ m : ℕ, IsMarkovKernel ((closedLoopStateKernel P π) ^ m) := by
    intro m; induction m with
    | zero => change IsMarkovKernel (Kernel.id : Kernel X X); infer_instance
    | succ m hm =>
      have : IsMarkovKernel ((closedLoopStateKernel P π) ^ m) := hm
      rw [pow_succ']
      change IsMarkovKernel (closedLoopStateKernel P π ∘ₖ ((closedLoopStateKernel P π) ^ m))
      infer_instance
  induction k with
  | zero =>
    change (Kernel.id : Kernel X X) x₀ R = 1
    simp [Kernel.id_apply, Measure.dirac_apply' _ hR, hx₀]
  | succ k ih =>
    have hprob : IsProbabilityMeasure (((closedLoopStateKernel P π) ^ k) x₀) :=
      (hmk k).isProbabilityMeasure x₀
    rw [Kernel.pow_succ_apply_eq_lintegral _ k x₀ hR, ← lintegral_add_compl _ hR,
      setLIntegral_congr_fun hR (fun y hy ↦ hstep y hy), setLIntegral_one]
    have hμc : (((closedLoopStateKernel P π) ^ k) x₀) Rᶜ = 0 := by
      rw [prob_compl_eq_one_sub hR, ih, tsub_self]
    simp [Measure.restrict_eq_zero.mpr hμc, ih]

end Kernels

section TrajectoryAndRLFormulation

/-- History-indexed transition kernel for Ionescu–Tulcea construction on RL data tuples. -/
@[expose] noncomputable def closedLoopTupleStepKernel {X U : Type*} [MeasurableSpace X]
    [MeasurableSpace U] (P : Kernel (X × U) (ℝ × X)) (π : Kernel X U) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, RLDataTuple X U) (RLDataTuple X U) :=
  (closedLoopTupleKernel P π).comap (fun h ↦ (h ⟨n, Finset.mem_Iic.2 le_rfl⟩).2.2.2)
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply _))))

/-- Definitional identity for `closedLoopTupleStepKernel`. -/
theorem closedLoopTupleStepKernel_def {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (P : Kernel (X × U) (ℝ × X)) (π : Kernel X U) (n : ℕ) :
    closedLoopTupleStepKernel P π n =
      (closedLoopTupleKernel P π).comap (fun h ↦ (h ⟨n, Finset.mem_Iic.2 le_rfl⟩).2.2.2)
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply _)))) :=
  rfl

/-- Application of `closedLoopTupleStepKernel` to a finite trajectory history. -/
@[simp, grind =] lemma closedLoopTupleStepKernel_apply {X U : Type*} [MeasurableSpace X]
    [MeasurableSpace U] (P : Kernel (X × U) (ℝ × X)) (π : Kernel X U) (n : ℕ)
    (h : Π _ : Finset.Iic n, RLDataTuple X U) :
    closedLoopTupleStepKernel P π n h =
      closedLoopTupleKernel P π (h ⟨n, Finset.mem_Iic.2 le_rfl⟩).2.2.2 := rfl

/-- Each `closedLoopTupleStepKernel` is a Markov kernel when `P` and `π` are Markov kernels. -/
instance isMarkovKernel_closedLoopTupleStepKernel {X U : Type*} [MeasurableSpace X]
    [MeasurableSpace U] (P : Kernel (X × U) (ℝ × X)) (π : Kernel X U)
    [IsMarkovKernel P] [IsMarkovKernel π] (n : ℕ) :
    IsMarkovKernel (closedLoopTupleStepKernel P π n) := by
  rw [closedLoopTupleStepKernel_def]; infer_instance

/-- Closed-loop probability measure over infinite RL tuple trajectories starting from `x₀`. -/
@[expose] noncomputable def closedLoopTupleTrajMeasure {X U : Type*} [MeasurableSpace X]
    [MeasurableSpace U] (P : Kernel (X × U) (ℝ × X)) (π : Kernel X U)
    [IsMarkovKernel P] [IsMarkovKernel π] (x₀ : X) : Measure (ℕ → RLDataTuple X U) :=
  Kernel.trajMeasure (closedLoopTupleKernel P π x₀) (closedLoopTupleStepKernel P π)

/-- Definitional identity for `closedLoopTupleTrajMeasure`. -/
theorem closedLoopTupleTrajMeasure_def {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (P : Kernel (X × U) (ℝ × X)) (π : Kernel X U) [IsMarkovKernel P] [IsMarkovKernel π]
    (x₀ : X) :
    closedLoopTupleTrajMeasure P π x₀ =
      Kernel.trajMeasure (closedLoopTupleKernel P π x₀) (closedLoopTupleStepKernel P π) := rfl

/-- `closedLoopTupleTrajMeasure` is a probability measure. -/
instance isProbabilityMeasure_closedLoopTupleTrajMeasure {X U : Type*} [MeasurableSpace X]
    [MeasurableSpace U] (P : Kernel (X × U) (ℝ × X)) (π : Kernel X U)
    [IsMarkovKernel P] [IsMarkovKernel π] (x₀ : X) :
    IsProbabilityMeasure (closedLoopTupleTrajMeasure P π x₀) := by
  rw [closedLoopTupleTrajMeasure_def]; infer_instance

/-- Conditional trajectory measure given an initial state-action pair `(x₀, u₀) : X × U`. -/
@[expose] noncomputable def stateActionTupleTrajMeasure {X U : Type*} [MeasurableSpace X]
    [MeasurableSpace U] (P : Kernel (X × U) (ℝ × X)) (π : Kernel X U)
    [IsMarkovKernel P] [IsMarkovKernel π] (x₀ : X) (u₀ : U) : Measure (ℕ → RLDataTuple X U) :=
  Kernel.trajMeasure ((P (x₀, u₀)).map (fun rx ↦ (x₀, u₀, rx.1, rx.2)))
    (closedLoopTupleStepKernel P π)

/-- Definitional identity for `stateActionTupleTrajMeasure`. -/
theorem stateActionTupleTrajMeasure_def {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (P : Kernel (X × U) (ℝ × X)) (π : Kernel X U) [IsMarkovKernel P] [IsMarkovKernel π]
    (x₀ : X) (u₀ : U) :
    stateActionTupleTrajMeasure P π x₀ u₀ =
      Kernel.trajMeasure ((P (x₀, u₀)).map (fun rx ↦ (x₀, u₀, rx.1, rx.2)))
        (closedLoopTupleStepKernel P π) := rfl

/-- `stateActionTupleTrajMeasure` is a probability measure. -/
instance isProbabilityMeasure_stateActionTupleTrajMeasure {X U : Type*} [MeasurableSpace X]
    [MeasurableSpace U] (P : Kernel (X × U) (ℝ × X)) (π : Kernel X U)
    [IsMarkovKernel P] [IsMarkovKernel π] (x₀ : X) (u₀ : U) :
    IsProbabilityMeasure (stateActionTupleTrajMeasure P π x₀ u₀) := by
  have hm : Measurable (fun rx : ℝ × X ↦ (x₀, u₀, rx.1, rx.2)) :=
    measurable_const.prodMk (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  have : IsProbabilityMeasure ((P (x₀, u₀)).map (fun rx ↦ (x₀, u₀, rx.1, rx.2))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  rw [stateActionTupleTrajMeasure_def]; infer_instance

/-- Discounted return along a trajectory `ω : ℕ → RLDataTuple X U` from step `k`. -/
@[expose] noncomputable def trajDiscountedReturn {X U : Type*} (γ : ℝ)
    (ω : ℕ → RLDataTuple X U) (k : ℕ) : ℝ :=
  ∑' t : ℕ, γ ^ t * (ω (k + t)).2.2.1

/-- Function-level definitional identity for `trajDiscountedReturn`. -/
theorem trajDiscountedReturn_def {X U : Type*} (γ : ℝ) (ω : ℕ → RLDataTuple X U) :
    trajDiscountedReturn γ ω = fun k ↦ ∑' t : ℕ, γ ^ t * (ω (k + t)).2.2.1 := rfl

/-- Pointwise evaluation of `trajDiscountedReturn`. -/
@[simp, grind =] lemma trajDiscountedReturn_apply {X U : Type*} (γ : ℝ)
    (ω : ℕ → RLDataTuple X U) (k : ℕ) :
    trajDiscountedReturn γ ω k = ∑' t : ℕ, γ ^ t * (ω (k + t)).2.2.1 := rfl

/-- `trajDiscountedReturn` coincides with `discountedReturn` on the shifted reward stream. -/
theorem trajDiscountedReturn_eq_discountedReturn {X U : Type*} (γ : ℝ)
    (ω : ℕ → RLDataTuple X U) (k : ℕ) :
    trajDiscountedReturn γ ω k =
      discountedReturn γ (fun t ↦ match t with | 0 => 0 | t + 1 => (ω t).2.2.1) k := by
  rw [trajDiscountedReturn_apply, discountedReturn_apply]
  refine tsum_congr fun t ↦ ?_
  have hidx : k + 1 + t = (k + t) + 1 := by omega
  rw [hidx]

/-- Expected discounted return starting from state `x₀` under policy `π` (Eq. (8) objective). -/
@[expose] noncomputable def expectedDiscountedReturn {X U : Type*} [MeasurableSpace X]
    [MeasurableSpace U] (P : Kernel (X × U) (ℝ × X)) (π : Kernel X U)
    [IsMarkovKernel P] [IsMarkovKernel π] (γ : ℝ) (x₀ : X) : ℝ :=
  ∫ ω, trajDiscountedReturn γ ω 0 ∂(closedLoopTupleTrajMeasure P π x₀)

/-- Definitional identity for `expectedDiscountedReturn`. -/
theorem expectedDiscountedReturn_def {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (P : Kernel (X × U) (ℝ × X)) (π : Kernel X U) [IsMarkovKernel P] [IsMarkovKernel π]
    (γ : ℝ) (x₀ : X) :
    expectedDiscountedReturn P π γ x₀ =
      ∫ ω, trajDiscountedReturn γ ω 0 ∂(closedLoopTupleTrajMeasure P π x₀) := rfl

/-- Pointwise evaluation of `expectedDiscountedReturn`. -/
@[simp, grind =] lemma expectedDiscountedReturn_apply {X U : Type*} [MeasurableSpace X]
    [MeasurableSpace U] (P : Kernel (X × U) (ℝ × X)) (π : Kernel X U)
    [IsMarkovKernel P] [IsMarkovKernel π] (γ : ℝ) (x₀ : X) :
    expectedDiscountedReturn P π γ x₀ =
      ∫ ω, trajDiscountedReturn γ ω 0 ∂(closedLoopTupleTrajMeasure P π x₀) := rfl

/-- Expected discounted return conditioned on `(x₀, u₀)` (Eq. (4) objective). -/
@[expose] noncomputable def expectedStateActionReturn {X U : Type*} [MeasurableSpace X]
    [MeasurableSpace U] (P : Kernel (X × U) (ℝ × X)) (π : Kernel X U)
    [IsMarkovKernel P] [IsMarkovKernel π] (γ : ℝ) (x₀ : X) (u₀ : U) : ℝ :=
  ∫ ω, trajDiscountedReturn γ ω 0 ∂(stateActionTupleTrajMeasure P π x₀ u₀)

/-- Definitional identity for `expectedStateActionReturn`. -/
theorem expectedStateActionReturn_def {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (P : Kernel (X × U) (ℝ × X)) (π : Kernel X U) [IsMarkovKernel P] [IsMarkovKernel π]
    (γ : ℝ) (x₀ : X) (u₀ : U) :
    expectedStateActionReturn P π γ x₀ u₀ =
      ∫ ω, trajDiscountedReturn γ ω 0 ∂(stateActionTupleTrajMeasure P π x₀ u₀) := rfl

/-- Pointwise evaluation of `expectedStateActionReturn`. -/
@[simp, grind =] lemma expectedStateActionReturn_apply {X U : Type*} [MeasurableSpace X]
    [MeasurableSpace U] (P : Kernel (X × U) (ℝ × X)) (π : Kernel X U)
    [IsMarkovKernel P] [IsMarkovKernel π] (γ : ℝ) (x₀ : X) (u₀ : U) :
    expectedStateActionReturn P π γ x₀ u₀ =
      ∫ ω, trajDiscountedReturn γ ω 0 ∂(stateActionTupleTrajMeasure P π x₀ u₀) := rfl

section PolicyPredicates

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

/-- Unconstrained RL optimality (Eq. (4)). -/
def IsOptimalUnconstrainedPolicy (P : Kernel (X × U) (ℝ × X)) [IsMarkovKernel P]
    (γ : ℝ) (π : Kernel X U) [IsMarkovKernel π] : Prop :=
  ∀ (π' : Kernel X U) [IsMarkovKernel π'],
    (∀ x₀ : X, expectedDiscountedReturn P π' γ x₀ ≤ expectedDiscountedReturn P π γ x₀) ∧
    (∀ (x₀ : X) (u₀ : U),
      expectedStateActionReturn P π' γ x₀ u₀ ≤ expectedStateActionReturn P π γ x₀ u₀)

/-- Characterization of `IsOptimalUnconstrainedPolicy`. -/
theorem isOptimalUnconstrainedPolicy_iff (P : Kernel (X × U) (ℝ × X)) [IsMarkovKernel P]
    (γ : ℝ) (π : Kernel X U) [IsMarkovKernel π] :
    IsOptimalUnconstrainedPolicy P γ π ↔
      ∀ (π' : Kernel X U) [IsMarkovKernel π'],
        (∀ x₀ : X, expectedDiscountedReturn P π' γ x₀ ≤ expectedDiscountedReturn P π γ x₀) ∧
        (∀ (x₀ : X) (u₀ : U),
          expectedStateActionReturn P π' γ x₀ u₀ ≤ expectedStateActionReturn P π γ x₀ u₀) :=
  Iff.rfl

/-- Safety of an MDP policy `π` with respect to `(R, U_set)`. -/
def IsSafeMDPPolicy (P : Kernel (X × U) (ℝ × X)) (R : Set X) (U_set : Set U)
    (π : Kernel X U) : Prop :=
  (∀ x ∈ R, closedLoopStateKernel P π x R = 1) ∧ (∀ x ∈ R, ∀ᵐ u ∂(π x), u ∈ U_set)

/-- Characterization of `IsSafeMDPPolicy`. -/
@[simp, grind =] lemma isSafeMDPPolicy_iff (P : Kernel (X × U) (ℝ × X)) (R : Set X)
    (U_set : Set U) (π : Kernel X U) :
    IsSafeMDPPolicy P R U_set π ↔
      (∀ x ∈ R, closedLoopStateKernel P π x R = 1) ∧ (∀ x ∈ R, ∀ᵐ u ∂(π x), u ∈ U_set) :=
  Iff.rfl

/-- CIS-constrained optimal safe RL policy (Eq. (8)). -/
def IsOptimalSafeMDPPolicy (P : Kernel (X × U) (ℝ × X)) [IsMarkovKernel P]
    (R : Set X) (U_set : Set U) (γ : ℝ) (π : Kernel X U) [IsMarkovKernel π] : Prop :=
  IsSafeMDPPolicy P R U_set π ∧
    ∀ (π' : Kernel X U) [IsMarkovKernel π'],
      IsSafeMDPPolicy P R U_set π' →
        ∀ x₀ ∈ R, expectedDiscountedReturn P π' γ x₀ ≤ expectedDiscountedReturn P π γ x₀

/-- Characterization of `IsOptimalSafeMDPPolicy`. -/
theorem isOptimalSafeMDPPolicy_iff (P : Kernel (X × U) (ℝ × X)) [IsMarkovKernel P]
    (R : Set X) (U_set : Set U) (γ : ℝ) (π : Kernel X U) [IsMarkovKernel π] :
    IsOptimalSafeMDPPolicy P R U_set γ π ↔
      IsSafeMDPPolicy P R U_set π ∧
        ∀ (π' : Kernel X U) [IsMarkovKernel π'],
          IsSafeMDPPolicy P R U_set π' →
            ∀ x₀ ∈ R, expectedDiscountedReturn P π' γ x₀ ≤ expectedDiscountedReturn P π γ x₀ :=
  Iff.rfl

/-- A deterministic feedback policy `π` making `R` positively invariant under nominal dynamics
and mapping `R` into `U_set` induces a safe MDP policy `IsSafeMDPPolicy`. -/
theorem isSafeMDPPolicy_deterministic_of_isPositiveInvariantSet {W : Type*} [MeasurableSpace W]
    [Zero W] {f : X → U → W → X} {r : X → U → X → ℝ} {X_set R : Set X} {U_set : Set U}
    {π : X → U} (hπ : Measurable π)
    (hf : Measurable fun p : (X × U) × W ↦ f p.1.1 p.1.2 p.2)
    (hr : Measurable fun p : (X × U) × W ↦ r p.1.1 p.1.2 (f p.1.1 p.1.2 p.2))
    (hinv : Dynamics.IsPositiveInvariantSet (fun x ↦ nominalStep f x (π x)) X_set R)
    (hπU : ∀ x ∈ R, π x ∈ U_set) (hR : MeasurableSet R) (hU : MeasurableSet U_set) :
    IsSafeMDPPolicy
      (nonlinearEnvKernel f r (Kernel.deterministic (fun _ ↦ (0 : W)) measurable_const))
      R U_set (deterministicPolicyKernel π hπ) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [closedLoopStateKernel_deterministic_zero f r π hπ hf hr x,
      Measure.dirac_apply' _ hR, Set.indicator_of_mem (hinv.mapsTo hx), Pi.one_apply]
  · rw [deterministicPolicyKernel_apply]
    change U_set ∈ ae (Measure.dirac (π x))
    rw [mem_ae_iff, Measure.dirac_apply' _ hU.compl]
    exact Set.indicator_of_notMem (not_not.mpr (hπU x hx)) _

private lemma map_zero_trajMeasure {Y : Type*} [MeasurableSpace Y]
    (μ₀ : Measure Y)
    (κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, Y) Y) [∀ n, IsMarkovKernel (κ n)] :
    (Kernel.trajMeasure (X := fun _ ↦ Y) μ₀ κ).map (fun ω ↦ ω 0) = μ₀ := by
  have heq : (fun ω : ℕ → Y ↦ ω 0) =
      (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Y)) ∘ Preorder.frestrictLe 0 := by
    ext ω; rfl
  rw [heq, Kernel.trajMeasure, ← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe, Kernel.partialTraj_self,
    Measure.id_comp, Measure.map_map (by fun_prop) (by fun_prop)]
  have hid : ((MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Y) :
      (Π _ : Finset.Iic 0, Y) → Y) ∘
      (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Y)).symm) = id := by ext x; simp
  rw [hid, Measure.map_id]

private lemma trajMeasure_succ_proj_eq_compProd {Y : Type*} [MeasurableSpace Y]
    (μ₀ : Measure Y) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, Y) Y) [∀ n, IsMarkovKernel (κ n)]
    (k : ℕ) {s : Set Y} (hs : MeasurableSet s) :
    (Kernel.trajMeasure (X := fun _ ↦ Y) μ₀ κ) {ω | ω (k + 1) ∈ s} =
      (((Kernel.trajMeasure (X := fun _ ↦ Y) μ₀ κ).map (Preorder.frestrictLe k)) ⊗ₘ κ k)
        (Prod.snd ⁻¹' s) := by
  rw [Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    Measure.map_apply (by fun_prop) (measurable_snd hs)]; rfl

private lemma trajMeasure_step0_ae {Y : Type*} [MeasurableSpace Y]
    (μ₀ : Measure Y) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, Y) Y) [∀ n, IsMarkovKernel (κ n)]
    {S : Set Y} (hS : MeasurableSet S) (h0 : ∀ᵐ y ∂μ₀, y ∈ S) :
    ∀ᵐ ω ∂(Kernel.trajMeasure (X := fun _ ↦ Y) μ₀ κ), ω 0 ∈ S := by
  have h1 : (Kernel.trajMeasure (X := fun _ ↦ Y) μ₀ κ) ((fun ω : ℕ → Y ↦ ω 0) ⁻¹' S) = 1 := by
    rw [← Measure.map_apply (measurable_pi_apply 0) hS, map_zero_trajMeasure]
    exact (mem_ae_iff_prob_eq_one hS).mp h0
  exact (mem_ae_iff_prob_eq_one (measurable_pi_apply 0 hS)).mpr h1

private lemma trajMeasure_step_mem_ae {Y : Type*} [MeasurableSpace Y]
    (μ₀ : Measure Y) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, Y) Y) [∀ n, IsMarkovKernel (κ n)]
    {S : Set Y} (hS : MeasurableSet S) (h0 : ∀ᵐ y ∂μ₀, y ∈ S)
    (hstep : ∀ k : ℕ,
      ∀ᵐ h ∂((Kernel.trajMeasure (X := fun _ ↦ Y) μ₀ κ).map (Preorder.frestrictLe k)),
        κ k h S = 1) (t : ℕ) :
    ∀ᵐ ω ∂(Kernel.trajMeasure (X := fun _ ↦ Y) μ₀ κ), ω t ∈ S := by
  let ν := Kernel.trajMeasure (X := fun _ ↦ Y) μ₀ κ
  have hprob : ∀ k : ℕ, ν {ω | ω k ∈ S} = 1 := by
    intro k; induction k with
    | zero =>
      exact (mem_ae_iff_prob_eq_one (measurable_pi_apply 0 hS)).mp
        (trajMeasure_step0_ae μ₀ κ hS h0)
    | succ k _ =>
      rw [trajMeasure_succ_proj_eq_compProd μ₀ κ k hS, Measure.compProd_apply (measurable_snd hS)]
      have hpre : ∀ h : Π _ : Finset.Iic k, Y,
          κ k h (Prod.mk h ⁻¹' (Prod.snd ⁻¹' S)) = κ k h S := fun _ ↦ rfl
      simp_rw [hpre]
      rw [lintegral_congr_ae (hstep k), lintegral_one, measure_univ]
  exact (mem_ae_iff_prob_eq_one (measurable_pi_apply t hS)).mpr (hprob t)

/-- **Trajectory state invariance under a safe MDP policy**: if `π` is safe on `(R, U_set)`,
`R` is measurable, and `x₀ ∈ R`, then `(ω t).2.2.2 ∈ R` almost surely for all `t`. -/
theorem ae_traj_mem_of_isSafeMDPPolicy (P : Kernel (X × U) (ℝ × X)) (π : Kernel X U)
    [IsMarkovKernel P] [IsMarkovKernel π] {R : Set X} {U_set : Set U}
    (hsafe : IsSafeMDPPolicy P R U_set π) (hR : MeasurableSet R) {x₀ : X} (hx₀ : x₀ ∈ R)
    (t : ℕ) :
    ∀ᵐ ω ∂(closedLoopTupleTrajMeasure P π x₀), (ω t).2.2.2 ∈ R := by
  let S : Set (RLDataTuple X U) := {d | d.2.2.2 ∈ R}
  have hm_d : MeasurableSet S := (measurable_snd.comp (measurable_snd.comp measurable_snd)) hR
  have hmap_eq : ∀ x : X, closedLoopTupleKernel P π x S = closedLoopStateKernel P π x R :=
    fun x ↦ by
    have h1 : (closedLoopTupleKernel P π x).map (fun d : RLDataTuple X U ↦ d.2.2.2) R =
        closedLoopTupleKernel P π x S :=
      Measure.map_apply (measurable_snd.comp (measurable_snd.comp measurable_snd)) hR
    rw [← h1, closedLoopTupleKernel_map_nextState]
  have h0 : ∀ᵐ d ∂(closedLoopTupleKernel P π x₀), d ∈ S :=
    (mem_ae_iff_prob_eq_one hm_d).mpr (by rw [hmap_eq x₀]; exact hsafe.1 x₀ hx₀)
  let ν := Kernel.trajMeasure (X := fun _ ↦ RLDataTuple X U)
    (closedLoopTupleKernel P π x₀) (closedLoopTupleStepKernel P π)
  have hall : ∀ k : ℕ, ν {ω | ω k ∈ S} = 1 := by
    intro k; induction k with
    | zero =>
      exact (mem_ae_iff_prob_eq_one (measurable_pi_apply 0 hm_d)).mp
        (trajMeasure_step0_ae _ _ hm_d h0)
    | succ k ih =>
      rw [trajMeasure_succ_proj_eq_compProd _ _ k hm_d,
        Measure.compProd_apply (measurable_snd hm_d)]
      have hpre : ∀ h : Π _ : Finset.Iic k, RLDataTuple X U,
          closedLoopTupleStepKernel P π k h (Prod.mk h ⁻¹' (Prod.snd ⁻¹' S)) =
            closedLoopStateKernel P π (h ⟨k, Finset.mem_Iic.2 le_rfl⟩).2.2.2 R := fun h ↦ by
        have heq : Prod.mk h ⁻¹' (Prod.snd ⁻¹' S) = S := rfl
        rw [closedLoopTupleStepKernel_apply, heq, hmap_eq]
      simp_rw [hpre]
      have hm_f : Measurable (fun h : Π _ : Finset.Iic k, RLDataTuple X U ↦
          closedLoopStateKernel P π (h ⟨k, Finset.mem_Iic.2 le_rfl⟩).2.2.2 R) :=
        (Kernel.measurable_coe _ hR).comp
          (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply _))))
      rw [lintegral_map hm_f (Preorder.measurable_frestrictLe k)]
      have ih_ae : ∀ᵐ ω ∂ν, ω k ∈ S :=
        (mem_ae_iff_prob_eq_one (measurable_pi_apply k hm_d)).mpr ih
      have hae : (fun ω : ℕ → RLDataTuple X U ↦ closedLoopStateKernel P π
          ((Preorder.frestrictLe k ω) ⟨k, Finset.mem_Iic.2 le_rfl⟩).2.2.2 R) =ᵐ[ν]
          fun _ ↦ 1 := by filter_upwards [ih_ae] with ω hω; exact hsafe.1 _ hω
      rw [lintegral_congr_ae hae, lintegral_one, measure_univ]
  rw [closedLoopTupleTrajMeasure_def]
  exact (mem_ae_iff_prob_eq_one (measurable_pi_apply t hm_d)).mpr (hall t)

private def fin3Rw (u : Fin 3) : ℝ := if u = 0 then 1 else if u = 1 then 0 else 2

private lemma fin3Rw_mem_Icc (u : Fin 3) : fin3Rw u ∈ Set.Icc (0 : ℝ) 2 := by
  fin_cases u <;> norm_num [fin3Rw]

private noncomputable def fin3Env : Kernel (Fin 3 × Fin 3) (ℝ × Fin 3) :=
  Kernel.deterministic (fun xu : Fin 3 × Fin 3 ↦ (fin3Rw xu.2, xu.2)) (measurable_of_countable _)

private instance : IsMarkovKernel fin3Env := by dsimp only [fin3Env]; infer_instance

private lemma fin3ClosedLoopStateKernel_eq (π : Kernel (Fin 3) (Fin 3)) [IsMarkovKernel π]
    (x : Fin 3) : closedLoopStateKernel fin3Env π x = π x := by
  ext s hs
  rw [closedLoopStateKernel_apply, Kernel.snd_apply' _ _ hs,
    Kernel.comp_apply' _ _ _ (measurable_snd hs),
    Kernel.lintegral_id_prod (Kernel.measurable_coe _ (measurable_snd hs)) π x]
  have hpt : ∀ u : Fin 3, fin3Env (x, u) (Prod.snd ⁻¹' s) = s.indicator 1 u := fun u ↦ by
    dsimp only [fin3Env]; rw [Kernel.deterministic_apply' _ _ (measurable_snd hs)]; rfl
  simp_rw [hpt, lintegral_indicator_one hs]

private lemma fin3Init_ae_mem (π : Kernel (Fin 3) (Fin 3)) [IsMarkovKernel π] (x₀ : Fin 3)
    (S : Set ℝ) (hS : MeasurableSet S) (hπ : ∀ᵐ u ∂(π x₀), fin3Rw u ∈ S) :
    ∀ᵐ d ∂(closedLoopTupleKernel fin3Env π x₀), d.2.2.1 ∈ S := by
  have hm : MeasurableSet {d : RLDataTuple (Fin 3) (Fin 3) | d.2.2.1 ∈ S} :=
    (measurable_fst.comp (measurable_snd.comp measurable_snd)) hS
  change {d : RLDataTuple (Fin 3) (Fin 3) | d.2.2.1 ∈ S} ∈ ae (closedLoopTupleKernel fin3Env π x₀)
  rw [mem_ae_iff, closedLoopTupleKernel_apply, Kernel.id_prod_apply' _ _ hm.compl]
  have hpre : Prod.mk x₀ ⁻¹' {d : RLDataTuple (Fin 3) (Fin 3) | d.2.2.1 ∈ S}ᶜ =
      (Prod.fst ∘ Prod.snd) ⁻¹' Sᶜ := rfl
  have hm_pre : MeasurableSet ((Prod.fst ∘ Prod.snd : Fin 3 × ℝ × Fin 3 → ℝ) ⁻¹' Sᶜ) :=
    (measurable_fst.comp measurable_snd) hS.compl
  rw [hpre, (Kernel.compProd_null x₀ hm_pre).mpr ?_]
  filter_upwards [hπ] with u hu
  have hpre2 : (Prod.mk u ⁻¹' ((Prod.fst ∘ Prod.snd : Fin 3 × ℝ × Fin 3 → ℝ) ⁻¹' Sᶜ)) =
      (Prod.fst ⁻¹' Sᶜ : Set (ℝ × Fin 3)) := rfl
  dsimp only [fin3Env]
  rw [hpre2, Kernel.deterministic_apply, Measure.dirac_apply' _ (measurable_fst hS.compl)]
  exact Set.indicator_of_notMem (by simp [hu]) _

private lemma fin3Traj_ae_mem (μ₀ : Measure (RLDataTuple (Fin 3) (Fin 3)))
    [IsProbabilityMeasure μ₀] (π : Kernel (Fin 3) (Fin 3)) [IsMarkovKernel π]
    (S : Set ℝ) (hS : MeasurableSet S) (h0 : ∀ᵐ d ∂μ₀, d.2.2.1 ∈ S)
    (hπ : ∀ x : Fin 3, ∀ᵐ u ∂(π x), fin3Rw u ∈ S) (t : ℕ) :
    ∀ᵐ ω ∂(Kernel.trajMeasure (X := fun _ ↦ RLDataTuple (Fin 3) (Fin 3))
      μ₀ (closedLoopTupleStepKernel fin3Env π)), (ω t).2.2.1 ∈ S := by
  have hm_d : MeasurableSet {d : RLDataTuple (Fin 3) (Fin 3) | d.2.2.1 ∈ S} :=
    (measurable_fst.comp (measurable_snd.comp measurable_snd)) hS
  refine trajMeasure_step_mem_ae μ₀ (closedLoopTupleStepKernel fin3Env π) hm_d h0 (fun k ↦ ?_) t
  refine ae_of_all _ fun h ↦ ?_
  rw [closedLoopTupleStepKernel_apply]
  exact (mem_ae_iff_prob_eq_one hm_d).mp (fin3Init_ae_mem π _ S hS (hπ _))

private lemma tsum_nat_split_zero {f : ℕ → ℝ} (hf : Summable f) :
    ∑' t : ℕ, f t = f 0 + ∑' t : ℕ, f (t + 1) := by
  have hs := hf.hasSum
  have htail : Summable (fun t : ℕ ↦ f (t + 1)) := (summable_nat_add_iff 1).mpr hf
  have hs' : HasSum f (f 0 + ∑' t : ℕ, f (t + 1)) := by
    rw [← hasSum_nat_add_iff' 1]; simp only [Finset.sum_range_one]
    rw [add_sub_cancel_left]; exact htail.hasSum
  exact hs.unique hs'

private lemma traj_integral_le_of_reward_bounds
    (ν : Measure (ℕ → RLDataTuple (Fin 3) (Fin 3))) [IsProbabilityMeasure ν] (r₀ c : ℝ)
    (h0 : ∀ᵐ ω ∂ν, (ω 0).2.2.1 ≤ r₀)
    (hnonneg : ∀ t : ℕ, ∀ᵐ ω ∂ν, 0 ≤ (ω t).2.2.1)
    (hsucc : ∀ t : ℕ, ∀ᵐ ω ∂ν, (ω (t + 1)).2.2.1 ≤ c) :
    ∫ ω, trajDiscountedReturn (1 / 2) ω 0 ∂ν ≤ c + r₀ := by
  have hmeas : Measurable (fun ω : ℕ → RLDataTuple (Fin 3) (Fin 3) ↦
      trajDiscountedReturn (1 / 2) ω 0) :=
    Measurable.tsum fun t ↦ measurable_const.mul
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply _))))
  have hall_nn : ∀ᵐ ω ∂ν, ∀ t : ℕ, 0 ≤ (ω t).2.2.1 := ae_all_iff.mpr hnonneg
  have hall_succ : ∀ᵐ ω ∂ν, ∀ t : ℕ, (ω (t + 1)).2.2.1 ≤ c := ae_all_iff.mpr hsucc
  have hle : ∀ᵐ ω ∂ν, trajDiscountedReturn (1 / 2) ω 0 ≤ c + r₀ := by
    filter_upwards [h0, hall_nn, hall_succ] with ω hω0 hωnn hωs
    rw [trajDiscountedReturn_apply]; simp_rw [zero_add]
    have hsum_all : Summable (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * (ω t).2.2.1) := by
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (max r₀ c)) fun t ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
        abs_of_nonneg (hωnn t), mul_comm (max r₀ c)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases t with _ | t
      · exact hω0.trans (le_max_left r₀ c)
      · exact (hωs t).trans (le_max_right r₀ c)
    rw [tsum_nat_split_zero hsum_all]; simp only [pow_zero, one_mul]
    have htail : ∑' t : ℕ, (1 / 2 : ℝ) ^ (t + 1) * (ω (t + 1)).2.2.1 ≤ c := by
      calc
        ∑' t : ℕ, (1 / 2 : ℝ) ^ (t + 1) * (ω (t + 1)).2.2.1 ≤
            ∑' t : ℕ, (1 / 2 : ℝ) ^ t * (c / 2) := by
          refine Summable.tsum_le_tsum (fun t ↦ ?_) ((summable_nat_add_iff 1).mpr hsum_all)
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right (c / 2))
          have h1 := hωs t; have hp : (0 : ℝ) ≤ (1 / 2) ^ t := by positivity
          rw [pow_succ']; nlinarith
        _ = c := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    linarith
  have hint : Integrable (fun ω ↦ trajDiscountedReturn (1 / 2) ω 0) ν := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable (c + r₀) ?_
    filter_upwards [hall_nn, hle] with ω hωnn hleω
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      rw [trajDiscountedReturn_apply]
      exact tsum_nonneg fun t ↦ mul_nonneg (by positivity) (hωnn (0 + t)))]
    exact hleω
  calc
    ∫ ω, trajDiscountedReturn (1 / 2) ω 0 ∂ν ≤
        ∫ _ : ℕ → RLDataTuple (Fin 3) (Fin 3), (c + r₀) ∂ν :=
      integral_mono_ae hint (integrable_const (c + r₀)) hle
    _ = c + r₀ := by simp

private lemma fin3Const_return (π : Kernel (Fin 3) (Fin 3)) [IsMarkovKernel π] (c : ℝ)
    (hπ : ∀ x : Fin 3, ∀ᵐ u ∂(π x), fin3Rw u = c) (x₀ : Fin 3) :
    expectedDiscountedReturn fin3Env π (1 / 2) x₀ = 2 * c := by
  rw [expectedDiscountedReturn_apply, closedLoopTupleTrajMeasure_def]
  refine integral_eq_const ?_
  have h0 := fin3Init_ae_mem π x₀ {c} (measurableSet_singleton c) (hπ x₀)
  have hall := ae_all_iff.mpr fun t ↦
    fin3Traj_ae_mem _ π {c} (measurableSet_singleton c) h0 hπ t
  filter_upwards [hall] with ω hω
  rw [trajDiscountedReturn_apply]
  have hcongr : (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * (ω (0 + t)).2.2.1) =
      fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * c := funext fun t ↦ by rw [zero_add, hω t]
  rw [hcongr, tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

private noncomputable def fin3InitSA (x₀ u₀ : Fin 3) : Measure (RLDataTuple (Fin 3) (Fin 3)) :=
  (fin3Env (x₀, u₀)).map (fun rx ↦ (x₀, u₀, rx.1, rx.2))

private instance (x₀ u₀ : Fin 3) : IsProbabilityMeasure (fin3InitSA x₀ u₀) := by
  dsimp only [fin3InitSA]
  have hm : Measurable (fun rx : ℝ × Fin 3 ↦ (x₀, u₀, rx.1, rx.2)) :=
    measurable_const.prodMk (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

private lemma fin3InitSA_ae_eq (x₀ u₀ : Fin 3) :
    ∀ᵐ d ∂(fin3InitSA x₀ u₀), d.2.2.1 = fin3Rw u₀ := by
  have hm : Measurable (fun rx : ℝ × Fin 3 ↦ (x₀, u₀, rx.1, rx.2)) :=
    measurable_const.prodMk (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  have hm0 : MeasurableSet {d : RLDataTuple (Fin 3) (Fin 3) | d.2.2.1 = fin3Rw u₀} :=
    (measurable_fst.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton _)
  have hpre : ((fun rx : ℝ × Fin 3 ↦ (x₀, u₀, rx.1, rx.2)) ⁻¹'
      {d : RLDataTuple (Fin 3) (Fin 3) | d.2.2.1 = fin3Rw u₀}ᶜ) =
      (Prod.fst ⁻¹' {fin3Rw u₀}ᶜ : Set (ℝ × Fin 3)) := rfl
  change {d : RLDataTuple (Fin 3) (Fin 3) | d.2.2.1 = fin3Rw u₀} ∈ ae (fin3InitSA x₀ u₀)
  rw [mem_ae_iff]; dsimp only [fin3InitSA, fin3Env]
  rw [Measure.map_apply hm hm0.compl, hpre, Kernel.deterministic_apply,
    Measure.dirac_apply' _ (measurable_fst (measurableSet_singleton _).compl)]
  exact Set.indicator_of_notMem (by simp) _

private lemma fin3Unc_stateAction_le (π' : Kernel (Fin 3) (Fin 3)) [IsMarkovKernel π']
    (x₀ u₀ : Fin 3) :
    expectedStateActionReturn fin3Env π' (1 / 2) x₀ u₀ ≤ 2 + fin3Rw u₀ := by
  rw [expectedStateActionReturn_apply, stateActionTupleTrajMeasure_def]
  have h0_eq : ∀ᵐ d ∂(fin3InitSA x₀ u₀), d.2.2.1 = fin3Rw u₀ := fin3InitSA_ae_eq x₀ u₀
  have h0_2 : ∀ᵐ d ∂(fin3InitSA x₀ u₀), d.2.2.1 ∈ Set.Icc (0 : ℝ) 2 := by
    filter_upwards [h0_eq] with d hd; rw [hd]; exact fin3Rw_mem_Icc u₀
  have hm0 : MeasurableSet {d : RLDataTuple (Fin 3) (Fin 3) | d.2.2.1 = fin3Rw u₀} :=
    (measurable_fst.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton _)
  have hz0' := trajMeasure_step0_ae (fin3InitSA x₀ u₀)
    (closedLoopTupleStepKernel fin3Env π') hm0 h0_eq
  have hall' := fun t ↦ fin3Traj_ae_mem (fin3InitSA x₀ u₀) π'
    (Set.Icc 0 2) measurableSet_Icc h0_2 (fun _ ↦ ae_of_all _ fin3Rw_mem_Icc) t
  exact (traj_integral_le_of_reward_bounds _ (fin3Rw u₀) 2
    (by filter_upwards [hz0'] with ω hω; exact le_of_eq hω)
    (fun t ↦ by filter_upwards [hall' t] with ω hω; exact hω.1)
    (fun t ↦ by filter_upwards [hall' (t + 1)] with ω hω; exact hω.2)).trans_eq (by ring)

private noncomputable def fin3UncPi : Kernel (Fin 3) (Fin 3) :=
  deterministicPolicyKernel (fun _ ↦ (2 : Fin 3)) measurable_const

private instance : IsMarkovKernel fin3UncPi := by dsimp only [fin3UncPi]; infer_instance

private lemma fin3Unc_succ_ae (x₀ u₀ : Fin 3) (t : ℕ) :
    ∀ᵐ ω ∂(Kernel.trajMeasure (X := fun _ ↦ RLDataTuple (Fin 3) (Fin 3))
      (fin3InitSA x₀ u₀) (closedLoopTupleStepKernel fin3Env fin3UncPi)),
      (ω (t + 1)).2.2.1 = 2 := by
  have hm_d : MeasurableSet {d : RLDataTuple (Fin 3) (Fin 3) | d.2.2.1 = 2} :=
    (measurable_fst.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton 2)
  have hprob : (Kernel.trajMeasure (X := fun _ ↦ RLDataTuple (Fin 3) (Fin 3))
      (fin3InitSA x₀ u₀) (closedLoopTupleStepKernel fin3Env fin3UncPi))
      {ω | ω (t + 1) ∈ {d : RLDataTuple (Fin 3) (Fin 3) | d.2.2.1 = 2}} = 1 := by
    rw [trajMeasure_succ_proj_eq_compProd _ _ t hm_d, Measure.compProd_apply (measurable_snd hm_d)]
    have h1 : ∀ h : Π _ : Finset.Iic t, RLDataTuple (Fin 3) (Fin 3),
        closedLoopTupleStepKernel fin3Env fin3UncPi t h
          (Prod.mk h ⁻¹' (Prod.snd ⁻¹' {d : RLDataTuple (Fin 3) (Fin 3) | d.2.2.1 = 2})) =
          1 := fun h ↦ by
      have heq : Prod.mk h ⁻¹' (Prod.snd ⁻¹'
          {d : RLDataTuple (Fin 3) (Fin 3) | d.2.2.1 = 2}) = {d | d.2.2.1 = 2} := rfl
      rw [closedLoopTupleStepKernel_apply, heq]
      have hae2 := fin3Init_ae_mem fin3UncPi (h ⟨t, Finset.mem_Iic.2 le_rfl⟩).2.2.2 {2}
        (measurableSet_singleton 2) (by simp [fin3UncPi, fin3Rw])
      exact (mem_ae_iff_prob_eq_one hm_d).mp hae2
    simp_rw [h1]; rw [lintegral_one, measure_univ]
  exact (mem_ae_iff_prob_eq_one (measurable_pi_apply (t + 1) hm_d)).mpr hprob

private lemma fin3Unc_stateAction_eq (x₀ u₀ : Fin 3) :
    expectedStateActionReturn fin3Env fin3UncPi (1 / 2) x₀ u₀ = 2 + fin3Rw u₀ := by
  rw [expectedStateActionReturn_apply, stateActionTupleTrajMeasure_def]
  refine integral_eq_const ?_
  have h0_eq : ∀ᵐ d ∂(fin3InitSA x₀ u₀), d.2.2.1 = fin3Rw u₀ := fin3InitSA_ae_eq x₀ u₀
  have hm0 : MeasurableSet {d : RLDataTuple (Fin 3) (Fin 3) | d.2.2.1 = fin3Rw u₀} :=
    (measurable_fst.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton _)
  have hz0_unc := trajMeasure_step0_ae (fin3InitSA x₀ u₀)
    (closedLoopTupleStepKernel fin3Env fin3UncPi) hm0 h0_eq
  filter_upwards [hz0_unc, ae_all_iff.mpr (fin3Unc_succ_ae x₀ u₀)] with ω hω0 hωs
  have hω0' : (ω 0).2.2.1 = fin3Rw u₀ := hω0
  rw [trajDiscountedReturn_apply]; simp_rw [zero_add]
  have hsum_all : Summable (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * (ω t).2.2.1) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left 2) fun t ↦ ?_
    rcases t with _ | t
    · simp only [pow_zero, one_mul, hω0', Real.norm_eq_abs, mul_one]
      exact abs_le.mpr ⟨by linarith [(fin3Rw_mem_Icc u₀).1], (fin3Rw_mem_Icc u₀).2⟩
    · simp only [hωs t, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ (t + 1)),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      ring_nf; exact le_rfl
  rw [tsum_nat_split_zero hsum_all]; simp only [pow_zero, one_mul, hω0']
  have htail : ∑' t : ℕ, (1 / 2 : ℝ) ^ (t + 1) * (ω (t + 1)).2.2.1 = 2 := by
    have hcongr : (fun t : ℕ ↦ (1 / 2 : ℝ) ^ (t + 1) * (ω (t + 1)).2.2.1) =
        fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * 1 := by ext t; rw [hωs t]; ring
    rw [hcongr, tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  rw [htail]; ring

/-- **Concrete unconditional non-degenerate MDP optimality witness**: on `Fin 3` with safe set
`R = {0, 1}`, admissible action set `U_set = {0, 1}`, discount `γ = 1 / 2`, dynamics
`f(x, u, w) = u`, and reward `r` giving `1` on `u = 0`, `0` on `u = 1`, and `2` on `u = 2`,
`πSafe ≡ 0` is safe and safe-optimal whereas `πUnc ≡ 2` is unconstrained-optimal and unsafe. -/
theorem exists_nontrivial_optimalSafeMDPPolicy :
    ∃ (P : Kernel (Fin 3 × Fin 3) (ℝ × Fin 3)) (_ : IsMarkovKernel P)
      (R U_set : Set (Fin 3)) (πSafe πUnc : Kernel (Fin 3) (Fin 3))
      (_ : IsMarkovKernel πSafe) (_ : IsMarkovKernel πUnc),
      (0 : Fin 3) ∈ R ∧ (1 : Fin 3) ∈ R ∧ (2 : Fin 3) ∉ R ∧
      (0 : Fin 3) ∈ U_set ∧ (1 : Fin 3) ∈ U_set ∧ (2 : Fin 3) ∉ U_set ∧
      IsSafeMDPPolicy P R U_set πSafe ∧
      IsOptimalSafeMDPPolicy P R U_set (1 / 2) πSafe ∧
      IsOptimalUnconstrainedPolicy P (1 / 2) πUnc ∧
      ¬ IsSafeMDPPolicy P R U_set πUnc ∧
      ¬ IsOptimalUnconstrainedPolicy P (1 / 2) πSafe := by
  let R : Set (Fin 3) := {x | x = 0 ∨ x = 1}
  let U_set : Set (Fin 3) := {u | u = 0 ∨ u = 1}
  let πSafe : Kernel (Fin 3) (Fin 3) :=
    deterministicPolicyKernel (fun _ ↦ (0 : Fin 3)) measurable_const
  have hsafe_safe : IsSafeMDPPolicy fin3Env R U_set πSafe := by
    refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩
    · rw [fin3ClosedLoopStateKernel_eq, deterministicPolicyKernel_apply,
        Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_mem (Or.inl rfl)]; rfl
    · simp [πSafe, U_set]
  have hnot_unc : ¬ IsSafeMDPPolicy fin3Env R U_set fin3UncPi := fun h ↦ by
    have h0 := h.1 0 (Or.inl rfl)
    rw [fin3ClosedLoopStateKernel_eq] at h0; dsimp only [fin3UncPi] at h0
    rw [deterministicPolicyKernel_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator_of_notMem (by rintro (h | h) <;> cases h)] at h0
    exact zero_ne_one h0
  have hsafe_val : ∀ x₀ : Fin 3,
      expectedDiscountedReturn fin3Env πSafe (1 / 2) x₀ = 2 := fun x₀ ↦ by
    have h1 : ∀ x : Fin 3, ∀ᵐ u ∂(πSafe x), fin3Rw u = 1 := fun x ↦ by simp [πSafe, fin3Rw]
    simpa [one_mul, mul_one] using fin3Const_return πSafe 1 h1 x₀
  have hunc_val : ∀ x₀ : Fin 3,
      expectedDiscountedReturn fin3Env fin3UncPi (1 / 2) x₀ = 4 := fun x₀ ↦ by
    have h2 : ∀ x : Fin 3, ∀ᵐ u ∂(fin3UncPi x), fin3Rw u = 2 := fun x ↦ by
      simp [fin3UncPi, fin3Rw]
    exact (fin3Const_return fin3UncPi 2 h2 x₀).trans (by norm_num)
  have hopt_safe : IsOptimalSafeMDPPolicy fin3Env R U_set (1 / 2) πSafe := by
    refine ⟨hsafe_safe, fun π' _ hsafe' x₀ hx₀ ↦ ?_⟩
    rw [hsafe_val x₀, expectedDiscountedReturn_apply, closedLoopTupleTrajMeasure_def]
    have hm_d : MeasurableSet {d : RLDataTuple (Fin 3) (Fin 3) | d.2.2.1 ∈ Set.Icc (0 : ℝ) 1} :=
      (measurable_fst.comp (measurable_snd.comp measurable_snd)) measurableSet_Icc
    have hmap_x : ∀ x ∈ R, closedLoopTupleKernel fin3Env π' x
        {d : RLDataTuple (Fin 3) (Fin 3) | d.2.2.1 ∈ Set.Icc (0 : ℝ) 1} = 1 := fun x hx ↦ by
      refine (mem_ae_iff_prob_eq_one hm_d).mp (fin3Init_ae_mem π' x _ measurableSet_Icc ?_)
      filter_upwards [hsafe'.2 x hx] with u hu
      rcases hu with rfl | rfl <;> norm_num [fin3Rw]
    have hstep_ae : ∀ t : ℕ, ∀ᵐ ω ∂(closedLoopTupleTrajMeasure fin3Env π' x₀),
        (ω t).2.2.1 ∈ Set.Icc (0 : ℝ) 1 := by
      intro t
      refine trajMeasure_step_mem_ae _ (closedLoopTupleStepKernel fin3Env π') hm_d
        ((mem_ae_iff_prob_eq_one hm_d).mpr (hmap_x x₀ hx₀)) (fun k ↦ ?_) t
      have ht_mem := ae_traj_mem_of_isSafeMDPPolicy fin3Env π' hsafe'
        MeasurableSet.of_discrete hx₀ k
      have hm_set : MeasurableSet {h : Π _ : Finset.Iic k, RLDataTuple (Fin 3) (Fin 3) |
          closedLoopTupleStepKernel fin3Env π' k h
            {d : RLDataTuple (Fin 3) (Fin 3) | d.2.2.1 ∈ Set.Icc (0 : ℝ) 1} = 1} :=
        measurableSet_eq_fun (Kernel.measurable_coe _ hm_d) measurable_const
      change {h : Π _ : Finset.Iic k, RLDataTuple (Fin 3) (Fin 3) |
          closedLoopTupleStepKernel fin3Env π' k h
            {d : RLDataTuple (Fin 3) (Fin 3) | d.2.2.1 ∈ Set.Icc (0 : ℝ) 1} = 1} ∈
        ae ((Kernel.trajMeasure (X := fun _ ↦ RLDataTuple (Fin 3) (Fin 3))
          (closedLoopTupleKernel fin3Env π' x₀) (closedLoopTupleStepKernel fin3Env π')).map
            (Preorder.frestrictLe k))
      rw [mem_ae_map_iff (Preorder.measurable_frestrictLe k).aemeasurable hm_set]
      filter_upwards [ht_mem] with ω hω
      change closedLoopTupleStepKernel fin3Env π' k (Preorder.frestrictLe k ω)
        {d : RLDataTuple (Fin 3) (Fin 3) | d.2.2.1 ∈ Set.Icc (0 : ℝ) 1} = 1
      rw [closedLoopTupleStepKernel_apply]; exact hmap_x _ hω
    exact (traj_integral_le_of_reward_bounds
      (Kernel.trajMeasure (X := fun _ ↦ RLDataTuple (Fin 3) (Fin 3))
        (closedLoopTupleKernel fin3Env π' x₀) (closedLoopTupleStepKernel fin3Env π'))
      1 1
      (by filter_upwards [hstep_ae 0] with ω hω; exact hω.2)
      (fun t ↦ by filter_upwards [hstep_ae t] with ω hω; exact hω.1)
      (fun t ↦ by filter_upwards [hstep_ae (t + 1)] with ω hω; exact hω.2)).trans_eq
      (by norm_num)
  have hopt_unc : IsOptimalUnconstrainedPolicy fin3Env (1 / 2) fin3UncPi := fun π' _ ↦
    ⟨fun x₀ ↦ by
      rw [hunc_val x₀, expectedDiscountedReturn_apply, closedLoopTupleTrajMeasure_def]
      have h0_2 := fin3Init_ae_mem π' x₀ (Set.Icc 0 2) measurableSet_Icc
        (ae_of_all _ fin3Rw_mem_Icc)
      have hall := fun t ↦ fin3Traj_ae_mem (closedLoopTupleKernel fin3Env π' x₀) π'
        (Set.Icc 0 2) measurableSet_Icc h0_2 (fun _ ↦ ae_of_all _ fin3Rw_mem_Icc) t
      exact (traj_integral_le_of_reward_bounds
        (Kernel.trajMeasure (X := fun _ ↦ RLDataTuple (Fin 3) (Fin 3))
          (closedLoopTupleKernel fin3Env π' x₀) (closedLoopTupleStepKernel fin3Env π'))
        2 2
        (by filter_upwards [hall 0] with ω hω; exact hω.2)
        (fun t ↦ by filter_upwards [hall t] with ω hω; exact hω.1)
        (fun t ↦ by filter_upwards [hall (t + 1)] with ω hω; exact hω.2)).trans_eq
        (by norm_num),
      fun x₀ u₀ ↦ (fin3Unc_stateAction_le π' x₀ u₀).trans_eq (fin3Unc_stateAction_eq x₀ u₀).symm⟩
  have hnot_opt_safe : ¬ IsOptimalUnconstrainedPolicy fin3Env (1 / 2) πSafe := fun hopt ↦ by
    have h0 := (hopt fin3UncPi).1 0
    rw [hsafe_val 0, hunc_val 0] at h0; norm_num at h0
  refine ⟨fin3Env, inferInstance, R, U_set, πSafe, fin3UncPi, inferInstance, inferInstance,
    Or.inl rfl, Or.inr rfl, ?_, Or.inl rfl, Or.inr rfl, ?_,
    hsafe_safe, hopt_safe, hopt_unc, hnot_unc, hnot_opt_safe⟩
  · rintro (h | h) <;> cases h
  · rintro (h | h) <;> cases h

end PolicyPredicates
end TrajectoryAndRLFormulation
end ReinforcementLearningMDP

/-! ### 2. Control Invariant Sets (`\label{def:cis}`) and RCIS (`\label{def:rcis}`) -/

section ControlInvariantSets
section Bridges

variable {X U W : Type*}

/-- Nominal control invariance `Dynamics.IsControlInvariantSet (nominalStep f) X_set U_set R`
characterizes Definition `\label{def:cis}`. -/
theorem isControlInvariantSet_nominal_iff [Zero W] (f : X → U → W → X) (X_set : Set X)
    (U_set : Set U) (R : Set X) :
    Dynamics.IsControlInvariantSet (nominalStep f) X_set U_set R ↔
      R ⊆ X_set ∧ ∀ x ∈ R, ∃ u ∈ U_set, f x u 0 ∈ R := by
  simp only [Dynamics.isControlInvariantSet_iff, nominalStep_apply]

/-- Nominal control invariance coincides with robust control invariance under `{0}`. -/
theorem isControlInvariantSet_nominal_iff_rcis_singleton_zero [Zero W] (f : X → U → W → X)
    (X_set : Set X) (U_set : Set U) (R : Set X) :
    Dynamics.IsControlInvariantSet (nominalStep f) X_set U_set R ↔
      Dynamics.IsRobustControlInvariantSet f X_set U_set {0} R := by
  rw [nominalStep_def, ← Dynamics.isRobustControlInvariantSet_singleton_zero_iff]

/-- Every RCIS `R_r` for `(f, X_set, U_set, W_set)` is a CIS for every frozen `w ∈ W_set`. -/
theorem isRobustControlInvariantSet_implies_forall_cis {f : X → U → W → X} {X_set R_r : Set X}
    {U_set : Set U} {W_set : Set W}
    (hrcis : Dynamics.IsRobustControlInvariantSet f X_set U_set W_set R_r) :
    ∀ w ∈ W_set, Dynamics.IsControlInvariantSet (fun x u ↦ f x u w) X_set U_set R_r := by
  intro w hw; rw [Dynamics.isControlInvariantSet_iff]
  refine ⟨hrcis.subset, fun x hx ↦ ?_⟩
  rcases hrcis.exists_step_mem hx with ⟨u, hu, hstep⟩; exact ⟨u, hu, hstep w hw⟩

/-- Any RCIS whose disturbance set contains `0` is nominally control invariant. -/
theorem isControlInvariantSet_nominal_of_rcis [Zero W] {f : X → U → W → X} {X_set R_r : Set X}
    {U_set : Set U} {W_set : Set W}
    (hrcis : Dynamics.IsRobustControlInvariantSet f X_set U_set W_set R_r) (h0 : (0 : W) ∈ W_set) :
    Dynamics.IsControlInvariantSet (nominalStep f) X_set U_set R_r := by
  rw [isControlInvariantSet_nominal_iff_rcis_singleton_zero]
  exact hrcis.mono_disturbance (Set.singleton_subset_iff.mpr h0)

end Bridges

/-- **Quantifier-order separation (`\label{def:rcis}`)**: a set `R` can be a CIS for every
fixed `w ∈ W_set` without being a causal RCIS. -/
theorem exists_forall_cis_not_rcis :
    ∃ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (X_set R : Set (Fin 2 → ℝ)) (U_set : Set (Fin 2 → ℝ)) (W_set : Set (Fin 2 → ℝ)),
      (∀ w ∈ W_set, Dynamics.IsControlInvariantSet (fun x u ↦ f x u w) X_set U_set R) ∧
        ¬ Dynamics.IsRobustControlInvariantSet f X_set U_set W_set R := by
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ u w ↦ u + w
  let U_set : Set (Fin 2 → ℝ) := {u | ∀ i, |u i| ≤ 1}
  let W_set : Set (Fin 2 → ℝ) := {w | ∀ i, |w i| ≤ 1}
  refine ⟨f, Set.univ, {0}, U_set, W_set, ?_, ?_⟩
  · intro w hw; rw [Dynamics.isControlInvariantSet_iff]
    refine ⟨Set.subset_univ _, fun x hx ↦ ⟨-w, fun i ↦ by simpa [abs_neg] using hw i, ?_⟩⟩
    rw [Set.mem_singleton_iff.mp hx]; simp [f]
  · intro hrcis
    rcases hrcis.exists_step_mem (Set.mem_singleton (0 : Fin 2 → ℝ)) with ⟨u, _, hstep⟩
    have hp := congr_fun (Set.mem_singleton_iff.mp (hstep (fun _ ↦ 1) fun _ ↦ by norm_num)) 0
    have hn := congr_fun (Set.mem_singleton_iff.mp (hstep (fun _ ↦ -1) fun _ ↦ by norm_num)) 0
    simp only [f, Pi.add_apply, Pi.zero_apply] at hp hn; linarith

section FeedbackTrajectories

variable {X U W : Type*}

/-- Closed-loop feedback invariance along `nominalTrajectory`. -/
theorem nominalTrajectory_mem_of_policy [Zero W] {f : X → U → W → X} {X_set R : Set X}
    {U_set : Set U} {π : X → U}
    (hinv : Dynamics.IsPositiveInvariantSet (fun x ↦ nominalStep f x (π x)) X_set R)
    (hπ : ∀ x ∈ R, π x ∈ U_set) {x₀ : X} (hx₀ : x₀ ∈ R) {u : ℕ → U}
    (hu : ∀ k, u k = π (nominalTrajectory f x₀ u k)) (k : ℕ) :
    nominalTrajectory f x₀ u k ∈ R ∧ nominalTrajectory f x₀ u k ∈ X_set ∧ u k ∈ U_set := by
  have hmem : ∀ n, nominalTrajectory f x₀ u n ∈ R := by
    intro n; induction n with
    | zero => simpa using hx₀
    | succ n ih => rw [nominalTrajectory_succ, hu n]; exact hinv.mapsTo ih
  refine ⟨hmem k, hinv.subset (hmem k), ?_⟩; rw [hu k]; exact hπ _ (hmem k)

/-- Closed-loop nominal policy trajectory stays in `R ⊆ X_set` with inputs in `U_set`. -/
theorem closedLoopNominalTrajectory_mem_of_policy [Zero W] {f : X → U → W → X} {X_set R : Set X}
    {U_set : Set U} {π : X → U}
    (hinv : Dynamics.IsPositiveInvariantSet (fun x ↦ nominalStep f x (π x)) X_set R)
    (hπ : ∀ x ∈ R, π x ∈ U_set) {x₀ : X} (hx₀ : x₀ ∈ R) (k : ℕ) :
    closedLoopNominalTrajectory f π x₀ k ∈ R ∧
      closedLoopNominalTrajectory f π x₀ k ∈ X_set ∧
      π (closedLoopNominalTrajectory f π x₀ k) ∈ U_set := by
  have hmem := nominalTrajectory_mem_of_policy hinv hπ hx₀
    (u := fun j ↦ π (closedLoopNominalTrajectory f π x₀ j))
    (fun j ↦ by rw [← closedLoopNominalTrajectory_eq_nominalTrajectory]) k
  rwa [← closedLoopNominalTrajectory_eq_nominalTrajectory] at hmem

/-- Closed-loop feedback invariance along `uncertainTrajectory`. -/
theorem uncertainTrajectory_mem_of_policy {f : X → U → W → X} {X_set R_r : Set X}
    {U_set : Set U} {W_set : Set W} {π : X → U}
    (hinv : Dynamics.IsRobustPositiveInvariantSet (fun x w ↦ f x (π x) w) X_set W_set R_r)
    (hπ : ∀ x ∈ R_r, π x ∈ U_set) {x₀ : X} (hx₀ : x₀ ∈ R_r) {u : ℕ → U} {w : ℕ → W}
    (hu : ∀ k, u k = π (uncertainTrajectory f x₀ u w k)) (hw : ∀ k, w k ∈ W_set) (k : ℕ) :
    uncertainTrajectory f x₀ u w k ∈ R_r ∧
      uncertainTrajectory f x₀ u w k ∈ X_set ∧ u k ∈ U_set := by
  have hmem : ∀ n, uncertainTrajectory f x₀ u w n ∈ R_r := by
    intro n; induction n with
    | zero => simpa using hx₀
    | succ n ih => rw [uncertainTrajectory_succ, hu n]; exact hinv.step_mem ih (hw n)
  refine ⟨hmem k, hinv.subset (hmem k), ?_⟩; rw [hu k]; exact hπ _ (hmem k)

/-- Closed-loop uncertain policy trajectory stays in `R_r ⊆ X_set` with inputs in `U_set`. -/
theorem closedLoopUncertainTrajectory_mem_of_policy {f : X → U → W → X} {X_set R_r : Set X}
    {U_set : Set U} {W_set : Set W} {π : X → U}
    (hinv : Dynamics.IsRobustPositiveInvariantSet (fun x w ↦ f x (π x) w) X_set W_set R_r)
    (hπ : ∀ x ∈ R_r, π x ∈ U_set) {x₀ : X} (hx₀ : x₀ ∈ R_r) {w : ℕ → W}
    (hw : ∀ k, w k ∈ W_set) (k : ℕ) :
    closedLoopUncertainTrajectory f π x₀ w k ∈ R_r ∧
      closedLoopUncertainTrajectory f π x₀ w k ∈ X_set ∧
      π (closedLoopUncertainTrajectory f π x₀ w k) ∈ U_set := by
  have hmem := uncertainTrajectory_mem_of_policy hinv hπ hx₀
    (u := fun j ↦ π (closedLoopUncertainTrajectory f π x₀ w j))
    (fun j ↦ by rw [← closedLoopUncertainTrajectory_eq_uncertainTrajectory]) hw k
  rwa [← closedLoopUncertainTrajectory_eq_uncertainTrajectory] at hmem

/-- Every control invariant set (with `[Nonempty U]`) admits a stationary feedback policy. -/
theorem exists_policy_of_isControlInvariantSet [Zero W] [Nonempty U] {f : X → U → W → X}
    {X_set R : Set X} {U_set : Set U}
    (hcis : Dynamics.IsControlInvariantSet (nominalStep f) X_set U_set R) :
    ∃ π : X → U, (∀ x ∈ R, π x ∈ U_set) ∧
      Dynamics.IsPositiveInvariantSet (fun x ↦ nominalStep f x (π x)) X_set R := by
  classical
  let π : X → U := fun x ↦
    if hx : x ∈ R then (hcis.exists_step_mem hx).choose else Classical.arbitrary U
  refine ⟨π, fun x hx ↦ ?_, Dynamics.isPositiveInvariantSet_iff.mpr ⟨hcis.subset, fun x hx ↦ ?_⟩⟩
  · simp only [π, hx, ↓reduceDIte]; exact (hcis.exists_step_mem hx).choose_spec.1
  · simp only [π, hx, ↓reduceDIte]; exact (hcis.exists_step_mem hx).choose_spec.2

/-- Every robust control invariant set (with `[Nonempty U]`) admits a stationary policy. -/
theorem exists_policy_of_isRobustControlInvariantSet [Nonempty U] {f : X → U → W → X}
    {X_set R_r : Set X} {U_set : Set U} {W_set : Set W}
    (hrcis : Dynamics.IsRobustControlInvariantSet f X_set U_set W_set R_r) :
    ∃ π : X → U, (∀ x ∈ R_r, π x ∈ U_set) ∧
      Dynamics.IsRobustPositiveInvariantSet (fun x w ↦ f x (π x) w) X_set W_set R_r := by
  classical
  let π : X → U := fun x ↦
    if hx : x ∈ R_r then (hrcis.exists_step_mem hx).choose else Classical.arbitrary U
  refine ⟨π, fun x hx ↦ ?_,
    Dynamics.isRobustPositiveInvariantSet_iff.mpr ⟨hrcis.subset, fun x hx w hw ↦ ?_⟩⟩
  · simp only [π, hx, ↓reduceDIte]; exact (hrcis.exists_step_mem hx).choose_spec.1
  · simp only [π, hx, ↓reduceDIte]; exact (hrcis.exists_step_mem hx).choose_spec.2 w hw

end FeedbackTrajectories

/-- Every polytopic set `polytopicSet A b` is convex in `Fin n → ℝ`. -/
theorem polytopicSet_convex {c n : ℕ} (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ) :
    Convex ℝ (polytopicSet A b) := by
  rw [polytopicSet_def]; exact Matrix.convex_matrixPolyhedron A b

/-- Every polytopic set `polytopicSet A b` is closed in `Fin n → ℝ`. -/
theorem polytopicSet_closed {c n : ℕ} (A : Matrix (Fin c) (Fin n) ℝ) (b : Fin c → ℝ) :
    IsClosed (polytopicSet A b) := by
  rw [polytopicSet_def]; exact Matrix.isClosed_matrixPolyhedron A b

end ControlInvariantSets

/-! ### 3. Hamilton–Jacobi Value Function and Safe Region (Remark 1, `\label{eqn:HJ}`) -/

section HamiltonJacobi

section HJDefs

variable {X U W : Type*}

/-- Infinite-horizon trajectory infimum $\inf_{k \ge 0} h(f(x_k, u_k, w_k))$. -/
@[expose] noncomputable def hjTrajectoryInf (f : X → U → W → X) (h : X → ℝ) (x₀ : X)
    (u : ℕ → U) (w : ℕ → W) : ℝ :=
  sInf (Set.range fun k : ℕ ↦ h (uncertainTrajectory f x₀ u w (k + 1)))

/-- Function-level definitional identity for `hjTrajectoryInf`. -/
theorem hjTrajectoryInf_def (f : X → U → W → X) (h : X → ℝ) (x₀ : X) (u : ℕ → U) :
    hjTrajectoryInf f h x₀ u =
      fun w ↦ sInf (Set.range fun k : ℕ ↦ h (uncertainTrajectory f x₀ u w (k + 1))) := rfl

/-- Pointwise evaluation of `hjTrajectoryInf`. -/
@[simp, grind =] lemma hjTrajectoryInf_apply (f : X → U → W → X) (h : X → ℝ) (x₀ : X)
    (u : ℕ → U) (w : ℕ → W) :
    hjTrajectoryInf f h x₀ u w =
      sInf (Set.range fun k : ℕ ↦ h (uncertainTrajectory f x₀ u w (k + 1))) := rfl

/-- Worst-case disturbance infimum $\inf_{w \in W^\mathbb{N}} \inf_{k \ge 0} h(x_{k+1})$. -/
@[expose] noncomputable def hjDisturbanceInf (f : X → U → W → X) (W_set : Set W) (h : X → ℝ)
    (x₀ : X) (u : ℕ → U) : ℝ :=
  sInf ((fun w ↦ hjTrajectoryInf f h x₀ u w) '' {w : ℕ → W | ∀ k, w k ∈ W_set})

/-- Function-level definitional identity for `hjDisturbanceInf`. -/
theorem hjDisturbanceInf_def (f : X → U → W → X) (W_set : Set W) (h : X → ℝ) (x₀ : X) :
    hjDisturbanceInf f W_set h x₀ =
      fun u ↦ sInf ((fun w ↦ hjTrajectoryInf f h x₀ u w) '' {w : ℕ → W | ∀ k, w k ∈ W_set}) :=
  rfl

/-- Pointwise evaluation of `hjDisturbanceInf`. -/
@[simp, grind =] lemma hjDisturbanceInf_apply (f : X → U → W → X) (W_set : Set W) (h : X → ℝ)
    (x₀ : X) (u : ℕ → U) :
    hjDisturbanceInf f W_set h x₀ u =
      sInf ((fun w ↦ hjTrajectoryInf f h x₀ u w) '' {w : ℕ → W | ∀ k, w k ∈ W_set}) := rfl

/-- Guarded Hamilton–Jacobi value function (`\label{eqn:HJ}`). -/
@[expose] noncomputable def hjValue (f : X → U → W → X) (U_set : Set U) (W_set : Set W)
    (h : X → ℝ) (x₀ : X) : ℝ :=
  sSup ((fun u ↦ hjDisturbanceInf f W_set h x₀ u) '' {u : ℕ → U | ∀ k, u k ∈ U_set})

/-- Function-level definitional identity for `hjValue`. -/
theorem hjValue_def (f : X → U → W → X) (U_set : Set U) (W_set : Set W) (h : X → ℝ) :
    hjValue f U_set W_set h = fun x₀ ↦
      sSup ((fun u ↦ hjDisturbanceInf f W_set h x₀ u) '' {u : ℕ → U | ∀ k, u k ∈ U_set}) := rfl

/-- Pointwise evaluation of `hjValue`. -/
@[simp, grind =] lemma hjValue_apply (f : X → U → W → X) (U_set : Set U) (W_set : Set W)
    (h : X → ℝ) (x₀ : X) :
    hjValue f U_set W_set h x₀ =
      sSup ((fun u ↦ hjDisturbanceInf f W_set h x₀ u) '' {u : ℕ → U | ∀ k, u k ∈ U_set}) := rfl

/-- Hamilton–Jacobi safe region of initial states admitting a control sequence keeping `0 ≤ h`. -/
@[expose] def hjSafeSet (f : X → U → W → X) (U_set : Set U) (W_set : Set W) (h : X → ℝ) :
    Set X :=
  {x₀ : X | ∃ u : ℕ → U, (∀ k, u k ∈ U_set) ∧
    ∀ w : ℕ → W, (∀ k, w k ∈ W_set) → ∀ k, 0 ≤ h (uncertainTrajectory f x₀ u w (k + 1))}

/-- Definitional identity for `hjSafeSet`. -/
theorem hjSafeSet_def (f : X → U → W → X) (U_set : Set U) (W_set : Set W) (h : X → ℝ) :
    hjSafeSet f U_set W_set h = {x₀ : X | ∃ u : ℕ → U, (∀ k, u k ∈ U_set) ∧
      ∀ w : ℕ → W, (∀ k, w k ∈ W_set) → ∀ k, 0 ≤ h (uncertainTrajectory f x₀ u w (k + 1))} :=
  rfl

/-- Membership characterization for `hjSafeSet`. -/
@[simp, grind =] lemma mem_hjSafeSet_iff {f : X → U → W → X} {U_set : Set U} {W_set : Set W}
    {h : X → ℝ} {x₀ : X} :
    x₀ ∈ hjSafeSet f U_set W_set h ↔ ∃ u : ℕ → U, (∀ k, u k ∈ U_set) ∧
      ∀ w : ℕ → W, (∀ k, w k ∈ W_set) → ∀ k, 0 ≤ h (uncertainTrajectory f x₀ u w (k + 1)) :=
  Iff.rfl

/-- Lower boundedness of `h` gives lower boundedness of `hjTrajectoryInf`'s range. -/
theorem bddBelow_hjTrajectoryInf_range {f : X → U → W → X} {h : X → ℝ}
    (hbdd : BddBelow (Set.range h)) (x₀ : X) (u : ℕ → U) (w : ℕ → W) :
    BddBelow (Set.range fun k : ℕ ↦ h (uncertainTrajectory f x₀ u w (k + 1))) :=
  let ⟨m, hm⟩ := hbdd; ⟨m, by rintro _ ⟨k, rfl⟩; exact hm ⟨_, rfl⟩⟩

/-- Upper boundedness of `h` gives upper boundedness of `hjTrajectoryInf` by `max M 0`. -/
theorem hjTrajectoryInf_le_of_bddAbove {f : X → U → W → X} {h : X → ℝ} {M : ℝ}
    (hM : ∀ x, h x ≤ M) (x₀ : X) (u : ℕ → U) (w : ℕ → W) :
    hjTrajectoryInf f h x₀ u w ≤ max M 0 := by
  rw [hjTrajectoryInf_apply]
  by_cases hbb : BddBelow (Set.range fun k : ℕ ↦ h (uncertainTrajectory f x₀ u w (k + 1)))
  · exact (csInf_le hbb ⟨0, rfl⟩).trans ((hM _).trans (le_max_left M 0))
  · rw [Real.sInf_of_not_bddBelow hbb]; exact le_max_right M 0

/-- Lower boundedness of `h` gives lower boundedness of `hjDisturbanceInf`'s image set. -/
theorem bddBelow_hjDisturbanceInf_image {f : X → U → W → X} {W_set : Set W} {h : X → ℝ}
    (hbdd : BddBelow (Set.range h)) (x₀ : X) (u : ℕ → U) :
    BddBelow ((fun w ↦ hjTrajectoryInf f h x₀ u w) '' {w : ℕ → W | ∀ k, w k ∈ W_set}) := by
  obtain ⟨m, hm⟩ := hbdd
  refine ⟨m, by
    rintro _ ⟨w, _, rfl⟩; dsimp only; rw [hjTrajectoryInf_apply]
    exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact hm ⟨_, rfl⟩)⟩

/-- Upper boundedness of `h` gives upper boundedness of `hjValue`'s image set. -/
theorem bddAbove_hjValue_image {f : X → U → W → X} {U_set : Set U} {W_set : Set W} {h : X → ℝ}
    (hbdd : BddAbove (Set.range h)) (x₀ : X) :
    BddAbove ((fun u ↦ hjDisturbanceInf f W_set h x₀ u) '' {u : ℕ → U | ∀ k, u k ∈ U_set}) := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨max M 0, by
    rintro _ ⟨u, _, rfl⟩; dsimp only; rw [hjDisturbanceInf_apply]
    by_cases hne : ((fun w ↦ hjTrajectoryInf f h x₀ u w) '' {w | ∀ k, w k ∈ W_set}).Nonempty
    · by_cases hbb : BddBelow ((fun w ↦ hjTrajectoryInf f h x₀ u w) '' {w | ∀ k, w k ∈ W_set})
      · obtain ⟨_, ⟨w, hw, rfl⟩⟩ := hne
        exact (csInf_le hbb ⟨w, hw, rfl⟩).trans
          (hjTrajectoryInf_le_of_bddAbove (fun x ↦ hM ⟨x, rfl⟩) x₀ u w)
      · rw [Real.sInf_of_not_bddBelow hbb]; exact le_max_right M 0
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]; exact le_max_right M 0⟩

/-- Guarded bounds on `hjValue` when `U_set` and `W_set` are nonempty and `h` maps into `[m, M]`. -/
theorem hjValue_bounds_of_bdd {f : X → U → W → X} {U_set : Set U} {W_set : Set W}
    (hU : U_set.Nonempty) (hW : W_set.Nonempty) {h : X → ℝ} {m M : ℝ}
    (hmM : ∀ x, m ≤ h x ∧ h x ≤ M) (x₀ : X) :
    m ≤ hjValue f U_set W_set h x₀ ∧ hjValue f U_set W_set h x₀ ≤ M := by
  obtain ⟨u₀, hu₀⟩ := hU; obtain ⟨w₀, hw₀⟩ := hW
  have hbelow : BddBelow (Set.range h) := ⟨m, by rintro _ ⟨x, rfl⟩; exact (hmM x).1⟩
  have htraj : ∀ u w, m ≤ hjTrajectoryInf f h x₀ u w ∧ hjTrajectoryInf f h x₀ u w ≤ M :=
    fun u w ↦ by
      rw [hjTrajectoryInf_apply]
      exact ⟨le_csInf (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact (hmM _).1),
        (csInf_le (bddBelow_hjTrajectoryInf_range hbelow x₀ u w) ⟨0, rfl⟩).trans (hmM _).2⟩
  have hdist : ∀ u, m ≤ hjDisturbanceInf f W_set h x₀ u ∧
      hjDisturbanceInf f W_set h x₀ u ≤ M := fun u ↦ by
    rw [hjDisturbanceInf_apply]
    have hne : ((fun w ↦ hjTrajectoryInf f h x₀ u w) '' {w | ∀ k, w k ∈ W_set}).Nonempty :=
      ⟨_, ⟨fun _ ↦ w₀, fun _ ↦ hw₀, rfl⟩⟩
    exact ⟨le_csInf hne (by rintro _ ⟨w, _, rfl⟩; exact (htraj u w).1),
      (csInf_le (bddBelow_hjDisturbanceInf_image hbelow x₀ u)
        ⟨fun _ ↦ w₀, fun _ ↦ hw₀, rfl⟩).trans (htraj u (fun _ ↦ w₀)).2⟩
  have hneU : ((fun u ↦ hjDisturbanceInf f W_set h x₀ u) '' {u | ∀ k, u k ∈ U_set}).Nonempty :=
    ⟨_, ⟨fun _ ↦ u₀, fun _ ↦ hu₀, rfl⟩⟩
  have hbddU : BddAbove ((fun u ↦ hjDisturbanceInf f W_set h x₀ u) ''
      {u : ℕ → U | ∀ k, u k ∈ U_set}) := ⟨M, by rintro _ ⟨u, _, rfl⟩; exact (hdist u).2⟩
  rw [hjValue_apply]
  exact ⟨(hdist (fun _ ↦ u₀)).1.trans (le_csSup hbddU ⟨fun _ ↦ u₀, fun _ ↦ hu₀, rfl⟩),
    csSup_le hneU (by rintro _ ⟨u, _, rfl⟩; exact (hdist u).2)⟩

/-- If `x₀ ∈ hjSafeSet f U_set W_set h` and `h` is bounded above, then `0 ≤ hjValue`. -/
theorem hjValue_nonneg_of_mem_hjSafeSet {f : X → U → W → X} {U_set : Set U} {W_set : Set W}
    {h : X → ℝ} {x₀ : X} (hx₀ : x₀ ∈ hjSafeSet f U_set W_set h)
    (hbdd : BddAbove (Set.range h)) : 0 ≤ hjValue f U_set W_set h x₀ := by
  rcases (mem_hjSafeSet_iff.mp hx₀) with ⟨u, hu, hsafe⟩
  have hdist : 0 ≤ hjDisturbanceInf f W_set h x₀ u := by
    rw [hjDisturbanceInf_apply]
    by_cases hW : W_set.Nonempty
    · obtain ⟨w₀, hw₀⟩ := hW
      have hne : ((fun w ↦ hjTrajectoryInf f h x₀ u w) '' {w | ∀ k, w k ∈ W_set}).Nonempty :=
        ⟨_, ⟨fun _ ↦ w₀, fun _ ↦ hw₀, rfl⟩⟩
      refine le_csInf hne ?_; rintro _ ⟨w, hw, rfl⟩; dsimp only; rw [hjTrajectoryInf_apply]
      exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact hsafe w hw k)
    · have hempty : {w : ℕ → W | ∀ k, w k ∈ W_set} = ∅ := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hw ↦ hW ⟨w 0, hw 0⟩
      simp [hempty]
  rw [hjValue_apply]
  exact hdist.trans (le_csSup (bddAbove_hjValue_image hbdd x₀) ⟨u, hu, rfl⟩)

private lemma bddBelow_of_zero_lt_sInf {s : Set ℝ} (hpos : 0 < sInf s) : BddBelow s := by
  by_contra hnbb; rw [Real.sInf_of_not_bddBelow hnbb] at hpos; exact lt_irrefl 0 hpos

/-- Strict positivity `0 < hjValue f U_set W_set h x₀` implies `x₀ ∈ hjSafeSet f U_set W_set h`. -/
theorem mem_hjSafeSet_of_hjValue_pos {f : X → U → W → X} {U_set : Set U} {W_set : Set W}
    {h : X → ℝ} {x₀ : X} (hpos : 0 < hjValue f U_set W_set h x₀) :
    x₀ ∈ hjSafeSet f U_set W_set h := by
  rw [hjValue_apply] at hpos
  have hneU : ((fun u ↦ hjDisturbanceInf f W_set h x₀ u) '' {u | ∀ k, u k ∈ U_set}).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty.mp hempty, Real.sSup_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨_, ⟨u, hu, rfl⟩, hu_pos⟩ := exists_lt_of_lt_csSup hneU hpos
  dsimp only at hu_pos; refine mem_hjSafeSet_iff.mpr ⟨u, hu, fun w hw k ↦ ?_⟩
  rw [hjDisturbanceInf_apply] at hu_pos
  have htraj_pos : 0 < hjTrajectoryInf f h x₀ u w :=
    hu_pos.trans_le (csInf_le (bddBelow_of_zero_lt_sInf hu_pos) ⟨w, hw, rfl⟩)
  rw [hjTrajectoryInf_apply] at htraj_pos
  exact (htraj_pos.trans_le (csInf_le (bddBelow_of_zero_lt_sInf htraj_pos) ⟨k, rfl⟩)).le

/-- Any nominal CIS contained in `{x | 0 ≤ h x}` lies in `hjSafeSet f U_set {0} h`. -/
theorem isControlInvariantSet_subset_hjSafeSet_singleton_zero [Zero W] [Nonempty U]
    {f : X → U → W → X} {X_set R : Set X} {U_set : Set U} {h : X → ℝ}
    (hcis : Dynamics.IsControlInvariantSet (nominalStep f) X_set U_set R)
    (hh : ∀ x ∈ R, 0 ≤ h x) : R ⊆ hjSafeSet f U_set {0} h := by
  intro x₀ hx₀
  obtain ⟨π, hπU, hinv⟩ := exists_policy_of_isControlInvariantSet hcis
  refine mem_hjSafeSet_iff.mpr
    ⟨fun k ↦ π (closedLoopNominalTrajectory f π x₀ k),
      fun k ↦ (closedLoopNominalTrajectory_mem_of_policy hinv hπU hx₀ k).2.2,
      fun w hw k ↦ ?_⟩
  have hw0 : w = 0 := funext fun t ↦ Set.mem_singleton_iff.mp (hw t)
  rw [hw0, uncertainTrajectory_zero_disturbance, ← closedLoopNominalTrajectory_eq_nominalTrajectory]
  exact hh _ (closedLoopNominalTrajectory_mem_of_policy hinv hπU hx₀ (k + 1)).1

/-- **HJ boundary attainment gap (`\label{eqn:HJ}`)**: even with compact nonempty `U_set`, `W_set`
and bounded `h`, `hjValue f U_set W_set h x₀ =
  0` does not imply `x₀ ∈ hjSafeSet f U_set W_set h`. -/
theorem exists_hjValue_zero_notMem_hjSafeSet :
    ∃ (f : ℝ → ℝ → ℝ → ℝ) (U_set W_set : Set ℝ) (h : ℝ → ℝ) (x₀ : ℝ),
      IsCompact U_set ∧ U_set.Nonempty ∧ IsCompact W_set ∧ W_set.Nonempty ∧
      BddBelow (Set.range h) ∧ BddAbove (Set.range h) ∧
      hjValue f U_set W_set h x₀ = 0 ∧ x₀ ∉ hjSafeSet f U_set W_set h := by
  let f : ℝ → ℝ → ℝ → ℝ := fun _ u _ ↦ u
  let U_set : Set ℝ := Set.Icc 0 1
  let W_set : Set ℝ := {0}
  let h : ℝ → ℝ := fun x ↦ if x < 0 then -1 else if x < 1 then x - 1 else -1
  have hh_bounds : ∀ x, -1 ≤ h x ∧ h x ≤ 0 := fun x ↦ by
    dsimp only [h]; split_ifs <;> constructor <;> linarith
  have hbelow : BddBelow (Set.range h) := ⟨-1, by rintro _ ⟨x, rfl⟩; exact (hh_bounds x).1⟩
  have habove : BddAbove (Set.range h) := ⟨0, by rintro _ ⟨x, rfl⟩; exact (hh_bounds x).2⟩
  have hnot : (0 : ℝ) ∉ hjSafeSet f U_set W_set h := by
    rintro ⟨u, hu, hsafe⟩
    have h0 := hsafe 0 (fun _ ↦ Set.mem_singleton 0) 0; have hu0 := hu 0
    change 0 ≤ h (u 0) at h0; dsimp only [h] at h0
    split_ifs at h0 <;> linarith [hu0.1, hu0.2]
  have hval : hjValue f U_set W_set h 0 = 0 := by
    rw [hjValue_apply]
    have hneU : ((fun u ↦ hjDisturbanceInf f W_set h 0 u) ''
        {u : ℕ → ℝ | ∀ k, u k ∈ U_set}).Nonempty :=
      ⟨_, ⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
    refine le_antisymm (csSup_le hneU ?_) ?_
    · rintro _ ⟨u, _, rfl⟩; dsimp only; rw [hjDisturbanceInf_apply]
      refine (csInf_le (bddBelow_hjDisturbanceInf_image hbelow 0 u)
        ⟨fun _ ↦ 0, fun _ ↦ Set.mem_singleton 0, rfl⟩).trans ?_
      dsimp only; rw [hjTrajectoryInf_apply]
      exact (csInf_le (bddBelow_hjTrajectoryInf_range hbelow 0 u 0) ⟨0, rfl⟩).trans
        (hh_bounds _).2
    · by_contra hlt; push Not at hlt
      set S := (fun u ↦ hjDisturbanceInf f W_set h 0 u) '' {u : ℕ → ℝ | ∀ k, u k ∈ U_set}
      obtain ⟨n, hn⟩ := exists_nat_gt (-1 / sSup S)
      have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hdiv_lt : 1 / ((n : ℝ) + 2) < -sSup S := by
        rw [div_lt_iff₀ hn_pos]
        have h1 : 1 / (-sSup S) < (n : ℝ) + 2 := by
          have := hn; have h2 : -1 / sSup S = 1 / (-sSup S) := by ring
          linarith
        rw [div_lt_iff₀ (neg_pos.mpr hlt)] at h1; linarith
      let u_n : ℕ → ℝ := fun _ ↦ 1 - 1 / ((n : ℝ) + 2)
      have hu_n : ∀ k, u_n k ∈ U_set := fun _ ↦ by
        have : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
        exact ⟨by linarith, by linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) by positivity]⟩
      have hge0 : ¬ (1 - 1 / ((n : ℝ) + 2) < 0) := not_lt.mpr (hu_n 0).1
      have hlt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
      have hdist_eq : hjDisturbanceInf f W_set h 0 u_n = -(1 / ((n : ℝ) + 2)) := by
        rw [hjDisturbanceInf_apply]
        have hneW : ((fun w ↦ hjTrajectoryInf f h 0 u_n w) ''
            {w : ℕ → ℝ | ∀ k, w k ∈ W_set}).Nonempty :=
          ⟨_, ⟨fun _ ↦ 0, fun _ ↦ Set.mem_singleton 0, rfl⟩⟩
        refine le_antisymm ?_ (le_csInf hneW ?_)
        · refine (csInf_le (bddBelow_hjDisturbanceInf_image hbelow 0 u_n)
            ⟨fun _ ↦ 0, fun _ ↦ Set.mem_singleton 0, rfl⟩).trans ?_
          dsimp only; rw [hjTrajectoryInf_apply]
          refine (csInf_le (bddBelow_hjTrajectoryInf_range hbelow 0 u_n 0) ⟨0, rfl⟩).trans ?_
          change h (1 - 1 / ((n : ℝ) + 2)) ≤ _; dsimp only [h]; split_ifs; linarith
        · rintro _ ⟨w, _, rfl⟩; dsimp only; rw [hjTrajectoryInf_apply]
          refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨k, rfl⟩
          change _ ≤ h (1 - 1 / ((n : ℝ) + 2)); dsimp only [h]; split_ifs; linarith
      have hle_sup : -(1 / ((n : ℝ) + 2)) ≤ sSup S :=
        hdist_eq ▸ le_csSup (bddAbove_hjValue_image habove 0) ⟨u_n, hu_n, rfl⟩
      linarith
  exact ⟨f, U_set, W_set, h, 0, isCompact_Icc, Set.nonempty_Icc.mpr zero_le_one,
    isCompact_singleton, Set.singleton_nonempty 0, hbelow, habove, hval, hnot⟩

end HJDefs

/-- **Safe constraint vs. control invariance**: there exist a smooth safety constraint `h` with
nonempty bounded `X_set = {x | 0 ≤ h x}`, nonempty box `U_set`, and continuous 2D system `f`
such that `X_set` is NOT a control invariant set. -/
theorem exists_safeConstraint_not_cis :
    ∃ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (h : (Fin 2 → ℝ) → ℝ) (U_set : Set (Fin 2 → ℝ)),
      let X_set := {x : Fin 2 → ℝ | 0 ≤ h x}
      X_set.Nonempty ∧ Bornology.IsBounded X_set ∧ U_set.Nonempty ∧
        ¬ Dynamics.IsControlInvariantSet (nominalStep f) X_set U_set X_set := by
  let h : (Fin 2 → ℝ) → ℝ := fun x ↦ 1 - (x 0 ^ 2 + x 1 ^ 2)
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun x u w i ↦ if i = 0 then 2 * x 0 + u 0 + w 0 else u 1 + w 1
  let U_set : Set (Fin 2 → ℝ) := {u | ∀ i, |u i| ≤ 1 / 2}
  refine ⟨f, h, U_set, ⟨0, by simp [h]⟩, ?_, ⟨0, fun _ ↦ by norm_num⟩, ?_⟩
  · refine (Metric.isBounded_iff_subset_ball 0).mpr ⟨2, fun x hx ↦ ?_⟩
    have hxsq : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by simpa [h, sub_nonneg] using hx
    have hcoord : ∀ i : Fin 2, |x i| ≤ 1 := by
      rw [Fin.forall_fin_two]
      exact ⟨by nlinarith [sq_abs (x 0), sq_nonneg (x 1)],
        by nlinarith [sq_abs (x 1), sq_nonneg (x 0)]⟩
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num)]
    intro i; rw [Real.norm_eq_abs]; linarith [hcoord i]
  · intro hcis
    let x₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    have hx₀ : x₀ ∈ {x : Fin 2 → ℝ | 0 ≤ h x} := by simp [h, x₀]
    rcases (isControlInvariantSet_nominal_iff f _ U_set _).mp hcis |>.2 x₀ hx₀ with
      ⟨u, hu, hstep⟩
    have hu0 : -(1 / 2 : ℝ) ≤ u 0 := (abs_le.mp (hu 0)).1
    have hnext0 : (3 / 2 : ℝ) ≤ f x₀ u 0 0 := by
      simp only [f, x₀, ↓reduceIte, Pi.zero_apply, add_zero]; linarith
    have hneg : h (f x₀ u 0) < 0 := by simp only [h]; nlinarith [sq_nonneg (f x₀ u 0 1)]
    exact not_lt_of_ge hstep hneg

end HamiltonJacobi

/-! ### 4. Concrete Non-Degenerate 2D Polytopic CIS / RCIS Witness -/

section Witness2D

/-- **Concrete non-degenerate 2D coupled polytopic CIS and RCIS witness**: box polytope
`R = Matrix.matrixPolyhedron A b = [-1, 1]²` with `U_set = [-0.5, 0.5]²` and
`W_set = [-0.1, 0.1]²` is both a nominal CIS and a causal RCIS. -/
theorem exists_nontrivial_polytopic_cis_rcis_fin_two :
    ∃ (A : Matrix (Fin 4) (Fin 2) ℝ) (b : Fin 4 → ℝ)
      (f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (U_set W_set : Set (Fin 2 → ℝ)),
      let R := Matrix.matrixPolyhedron A b
      (0 : Fin 2 → ℝ) ∈ R ∧ (fun _ ↦ (1 : ℝ)) ∈ R ∧ (fun _ ↦ (2 : ℝ)) ∉ R ∧
      (0 : Fin 2 → ℝ) ∈ W_set ∧ (fun _ ↦ (0.1 : ℝ)) ∈ W_set ∧
      Dynamics.IsControlInvariantSet (nominalStep f) R U_set R ∧
      Dynamics.IsRobustControlInvariantSet f R U_set W_set R := by
  let A : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then -1
    else if i = 2 ∧ j = 1 then 1 else if i = 3 ∧ j = 1 then -1 else 0
  let b : Fin 4 → ℝ := fun _ ↦ 1
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x u w i ↦
    if i = 0 then 0.5 * x 0 + 0.1 * x 1 + u 0 + w 0
    else 0.2 * x 0 + 0.5 * x 1 + u 1 + w 1
  let U_set : Set (Fin 2 → ℝ) := {u | ∀ i, |u i| ≤ 0.5}
  let W_set : Set (Fin 2 → ℝ) := {w | ∀ i, |w i| ≤ 0.1}
  have hmem_iff : ∀ x : Fin 2 → ℝ, x ∈ Matrix.matrixPolyhedron A b ↔ ∀ i : Fin 2, |x i| ≤ 1 := by
    intro x
    rw [Matrix.mem_matrixPolyhedron_iff, Pi.le_def, Fin.forall_fin_two, abs_le, abs_le]
    constructor
    · intro hx
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
        Matrix.of_apply, A, b] at h0 h1 h2 h3
      norm_num at h0 h1 h2 h3
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩ i
      fin_cases i <;>
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
          Matrix.of_apply, A, b] <;>
        norm_num <;> linarith
  have hrcis : Dynamics.IsRobustControlInvariantSet f
      (Matrix.matrixPolyhedron A b) U_set W_set (Matrix.matrixPolyhedron A b) := by
    rw [Dynamics.isRobustControlInvariantSet_iff]
    refine ⟨Set.Subset.rfl, fun x hx ↦ ?_⟩
    have hx_abs := (hmem_iff x).mp hx
    let u : Fin 2 → ℝ := fun i ↦ -0.5 * x i
    refine ⟨u, fun i ↦ ?_, fun w hw ↦ (hmem_iff _).mpr ?_⟩
    · rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]; linarith [hx_abs i]
    · rw [Fin.forall_fin_two]
      have h0 := abs_le.mp (hx_abs 0); have h1 := abs_le.mp (hx_abs 1)
      have hw0 := abs_le.mp (hw 0); have hw1 := abs_le.mp (hw 1)
      refine ⟨abs_le.mpr ?_, abs_le.mpr ?_⟩
      · simp only [f, u, ↓reduceIte]; constructor <;> linarith
      · simp only [f, u, one_ne_zero, ↓reduceIte]; constructor <;> linarith
  have h0W : (0 : Fin 2 → ℝ) ∈ W_set := fun _ ↦ by norm_num
  have h2not : (fun _ : Fin 2 ↦ (2 : ℝ)) ∉ Matrix.matrixPolyhedron A b := by
    intro h2; have h20 := (hmem_iff _).mp h2 0; norm_num at h20
  refine ⟨A, b, f, U_set, W_set, (hmem_iff 0).mpr fun _ ↦ by norm_num,
    (hmem_iff _).mpr fun _ ↦ by norm_num, h2not,
    h0W, fun _ ↦ by norm_num, isControlInvariantSet_nominal_of_rcis hrcis h0W, hrcis⟩

end Witness2D

end Papers.arxiv_2305_15602
