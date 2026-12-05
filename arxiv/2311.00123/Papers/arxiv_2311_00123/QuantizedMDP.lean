module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ali Devran Kara and Serdar Yuksel, "Q-Learning for Stochastic Control under General Information
Structures and Non-Markovian Environments", arXiv:2311.00123 (2023),
https://arxiv.org/abs/2311.00123v2. Original paper copyright (c) 2023 Ali Devran Kara and Serdar
Yuksel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Probability.Kernel.WeakFeller
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2311_00123.QLearningConvergence

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Quantized MDPs: Bellman Optimality, Policy Evaluation, and Cell-Oscillation Reduction

Formalization of the continuous-space MDP Bellman contraction, stationary measurable policy
evaluation, quantized finite MDP construction, almost-sure convergence under quantized ergodicity,
and cell-oscillation optimality-gap reduction in Section 3.2 of
Kara and Yüksel, *Q-Learning for Stochastic Control under General Information Structures and
Non-Markovian Environments* (`arXiv:2311.00123`).

## Main declarations

* `Papers.arxiv_2311_00123.mdpQOpBCF`, `mdpBellmanOpBCF`, `mdpOptValueBCF`, `mdpOptQBCF`:
  weakly Feller Bellman contraction and optimal value/Q-functions.
* `Papers.arxiv_2311_00123.policyStepOp`, `mdpPolicyValue`,
  `mdpOptValueBCF_le_mdpPolicyValue`, `mdpPolicyValue_sub_mdpOptValueBCF_le`: measurable policy
  evaluation, Bellman equation, dominance, and residual bound.
* `Papers.arxiv_2311_00123.quantizerRadius`, `quantizedCost`, `quantizedTransition`,
  `quantizedQOp`, `quantizedBellmanOp`, `quantizedVStar`, `quantizedQStar`,
  `quantizedGreedyAction`, `quantizedGreedyPolicy`: quantized finite MDP.
* `Papers.arxiv_2311_00123.IsQuantizedMDPErgodic`, `tendsto_qLearningIter_quantizedMDP_ae`:
  quantized ergodicity assumption and almost-sure Q-learning convergence.
* `Papers.arxiv_2311_00123.quantizedMDP_gap_le_of_cell_oscillation`: cell-oscillation master
  gap reduction.

## Source correspondence

* `NonMarkov_arxiv2.tex` (`arXiv:2311.00123`, lines 584–620):
  * `\label{secWeakFellerMDP}`: `mdpQOpBCF`, `mdpBellmanOpBCF`, `mdpOptValueBCF`, `mdpOptQBCF`,
    `mdpPolicyValue`, `quantizerRadius`, `quantizedCost`, `quantizedTransition`,
    `quantizedVStar`, `quantizedQStar`, `quantizedGreedyPolicy`.
  * `\label{quant_erg}` and Corollary (lines 605–618): `IsQuantizedMDPErgodic`,
    `tendsto_qLearningIter_quantizedMDP_ae`.

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2311_00123

@[expose] public section

/-! ### Part 1: Discounted Cost-Minimization MDP on Compact Metric Spaces -/

section Helpers

/-- Pointwise norm bound on the Bochner integral of a bounded continuous function against a Markov
transition kernel. -/
lemma norm_integral_kernel_bcf_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (κ : Kernel X X) [IsMarkovKernel κ] (v : X →ᵇ ℝ) (x : X) :
    ‖∫ x', v x' ∂(κ x)‖ ≤ ‖v‖ :=
  calc
    ‖∫ x', v x' ∂(κ x)‖ ≤ ∫ x', ‖v x'‖ ∂(κ x) := norm_integral_le_integral_norm _
    _ ≤ ∫ _, ‖v‖ ∂(κ x) :=
      integral_mono (v.integrable (κ x)).norm (integrable_const ‖v‖) fun x' ↦
        v.norm_coe_le_norm x'
    _ = ‖v‖ := by simp

/-- Continuity of the finite action-minimum map $x \mapsto \min_{i \in s} f(i)(x)$. -/
lemma continuous_finset_inf' {X ι : Type*} [TopologicalSpace X] (s : Finset ι) (hs : s.Nonempty)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa only [Finset.inf'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have hcont : (fun x ↦ (Finset.cons a t hat).inf' (Finset.cons_nonempty hat) (fun i ↦ f i x)) =
        fun x ↦ min (f a x) (t.inf' ht (fun i ↦ f i x)) := by
      ext x; exact Finset.inf'_cons (f := fun i ↦ f i x) ht
    rw [hcont]
    exact (hf a (Finset.mem_cons_self a t)).min (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma abs_inf'_sub_inf'_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f g : ι → ℝ) {C : ℝ} (h : ∀ i ∈ s, |f i - g i| ≤ C) :
    |s.inf' hs f - s.inf' hs g| ≤ C := by
  rw [abs_sub_le_iff]
  have h1 : ∀ a b : ι → ℝ, (∀ i ∈ s, |a i - b i| ≤ C) → s.inf' hs a - s.inf' hs b ≤ C := by
    intro a b hab
    obtain ⟨i, hi, hbi⟩ := Finset.exists_mem_eq_inf' hs b
    calc
      s.inf' hs a - s.inf' hs b = s.inf' hs a - b i := by rw [← hbi]
      _ ≤ a i - b i := sub_le_sub_right (Finset.inf'_le a hi) _
      _ ≤ |a i - b i| := le_abs_self _
      _ ≤ C := hab i hi
  exact ⟨h1 f g h, h1 g f (fun i hi ↦ by rw [abs_sub_comm]; exact h i hi)⟩

private lemma abs_integral_sub_integral_le_dist {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (v₁ v₂ : X →ᵇ ℝ) : |∫ x', v₁ x' ∂μ - ∫ x', v₂ x' ∂μ| ≤ dist v₁ v₂ := by
  rw [← integral_sub (v₁.integrable μ) (v₂.integrable μ), ← Real.norm_eq_abs]
  calc
    ‖∫ x', (v₁ x' - v₂ x') ∂μ‖ ≤ ∫ x', ‖v₁ x' - v₂ x'‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _, dist v₁ v₂ ∂μ := by
      refine integral_mono ((v₁.integrable μ).sub (v₂.integrable μ)).norm
        (integrable_const (dist v₁ v₂)) fun x' ↦ ?_
      simpa only [Real.dist_eq, Real.norm_eq_abs] using
        BoundedContinuousFunction.dist_coe_le_dist (f := v₁) (g := v₂) x'
    _ = dist v₁ v₂ := by simp

private lemma exists_cost_bound {X U : Type*} [TopologicalSpace X] [CompactSpace X]
    [Finite U] [Nonempty U] (c : X → U → ℝ) (hc : ∀ u, Continuous (fun x ↦ c x u)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x u, |c x u| ≤ M := by
  have _ : Fintype U := Fintype.ofFinite U
  let slice : U → X →ᵇ ℝ := fun u ↦ BoundedContinuousFunction.mkOfCompact ⟨fun x ↦ c x u, hc u⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun u ↦ ‖slice u‖)
  refine ⟨M, ?_, fun x u ↦ ?_⟩
  · obtain ⟨u₀⟩ := ‹Nonempty U›
    exact (norm_nonneg _).trans (Finset.le_sup' (fun u ↦ ‖slice u‖) (Finset.mem_univ u₀))
  · exact ((Real.norm_eq_abs _).symm ▸ (slice u).norm_coe_le_norm x).trans
      (Finset.le_sup' (fun u ↦ ‖slice u‖) (Finset.mem_univ u))

end Helpers

section ContinuousMDP

variable {X U : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (T : U → Kernel X X) (hT_markov : ∀ u, IsMarkovKernel (T u))
  (hT_wf : ∀ u, IsWeakFellerKernel (T u))
  (c : X → U → ℝ) (hc : ∀ u, Continuous (fun x ↦ c x u))

/-- One-step discounted state-action cost operator
$(Q_\beta(v))(x, u) = c(x, u) + \beta \int_X v(x')\,T(u)(x, \mathrm{d}x')$ in $C_b(X, \mathbb{R})$
for a weakly Feller controlled Markov kernel $T$ and continuous cost $c$. -/
noncomputable def mdpQOpBCF (β : ℝ) (v : X →ᵇ ℝ) (u : U) : X →ᵇ ℝ :=
  let _ : IsMarkovKernel (T u) := hT_markov u
  BoundedContinuousFunction.mkOfCompact ⟨fun x ↦ c x u, hc u⟩ +
    β • BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ ∫ x', v x' ∂(T u x))
      ((hT_wf u).continuous_integral v) ‖v‖ (norm_integral_kernel_bcf_le (T u) v)

lemma mdpQOpBCF_def (β : ℝ) (v : X →ᵇ ℝ) (u : U) :
    mdpQOpBCF T hT_markov hT_wf c hc β v u =
      let _ : IsMarkovKernel (T u) := hT_markov u
      BoundedContinuousFunction.mkOfCompact ⟨fun x ↦ c x u, hc u⟩ +
        β • BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ ∫ x', v x' ∂(T u x))
          ((hT_wf u).continuous_integral v) ‖v‖ (norm_integral_kernel_bcf_le (T u) v) := rfl

@[simp, grind =]
lemma mdpQOpBCF_apply (β : ℝ) (v : X →ᵇ ℝ) (u : U) (x : X) :
    mdpQOpBCF T hT_markov hT_wf c hc β v u x = c x u + β * ∫ x', v x' ∂(T u x) := rfl

variable [Fintype U] [Nonempty U]

/-- Discounted cost-minimization Bellman operator
$(\mathcal{B}_\beta v)(x) = \min_{u \in U} \bigl(c(x, u) + \beta \int_X v(x')\,T(u)(x, dx')\bigr)$
on $C_b(X, \mathbb{R})$. -/
noncomputable def mdpBellmanOpBCF (β : ℝ) (v : X →ᵇ ℝ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x ↦
        Finset.univ.inf' Finset.univ_nonempty (fun u ↦ mdpQOpBCF T hT_markov hT_wf c hc β v u x),
      continuous_finset_inf' Finset.univ Finset.univ_nonempty _
        (fun u _ ↦ (mdpQOpBCF T hT_markov hT_wf c hc β v u).continuous)⟩

lemma mdpBellmanOpBCF_def (β : ℝ) (v : X →ᵇ ℝ) :
    mdpBellmanOpBCF T hT_markov hT_wf c hc β v =
      BoundedContinuousFunction.mkOfCompact
        ⟨fun x ↦ Finset.univ.inf' Finset.univ_nonempty
            (fun u ↦ mdpQOpBCF T hT_markov hT_wf c hc β v u x),
          continuous_finset_inf' Finset.univ Finset.univ_nonempty _
            (fun u _ ↦ (mdpQOpBCF T hT_markov hT_wf c hc β v u).continuous)⟩ := rfl

@[simp, grind =]
lemma mdpBellmanOpBCF_apply (β : ℝ) (v : X →ᵇ ℝ) (x : X) :
    mdpBellmanOpBCF T hT_markov hT_wf c hc β v x =
      Finset.univ.inf' Finset.univ_nonempty (fun u ↦ mdpQOpBCF T hT_markov hT_wf c hc β v u x) :=
  rfl

/-- Banach contraction property of `mdpBellmanOpBCF` on $C_b(X, \mathbb{R})$ with contraction
factor $\beta \in [0, 1)$. -/
theorem contractingWith_mdpBellmanOpBCF {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ContractingWith ⟨β, hβ₀⟩ (mdpBellmanOpBCF T hT_markov hT_wf c hc β) := by
  refine ⟨hβ₁, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
  change dist (mdpBellmanOpBCF T hT_markov hT_wf c hc β v₁)
    (mdpBellmanOpBCF T hT_markov hT_wf c hc β v₂) ≤ β * dist v₁ v₂
  rw [BoundedContinuousFunction.dist_le (mul_nonneg hβ₀ dist_nonneg)]
  intro x; rw [Real.dist_eq, mdpBellmanOpBCF_apply, mdpBellmanOpBCF_apply]
  refine abs_inf'_sub_inf'_le Finset.univ Finset.univ_nonempty _ _ fun u _ ↦ ?_
  have _ : IsMarkovKernel (T u) := hT_markov u
  simp only [mdpQOpBCF_apply]
  have hsub : c x u + β * ∫ x', v₁ x' ∂(T u x) - (c x u + β * ∫ x', v₂ x' ∂(T u x)) =
      β * (∫ x', v₁ x' ∂(T u x) - ∫ x', v₂ x' ∂(T u x)) := by ring
  rw [hsub, abs_mul, abs_of_nonneg hβ₀]
  exact mul_le_mul_of_nonneg_left (abs_integral_sub_integral_le_dist (T u x) v₁ v₂) hβ₀

/-- Optimal discounted cost function $J_\beta^* \in C_b(X, \mathbb{R})$, defined as the unique
Banach fixed point of `mdpBellmanOpBCF` for $\beta \in [0, 1)$. -/
noncomputable def mdpOptValueBCF {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) : X →ᵇ ℝ :=
  (contractingWith_mdpBellmanOpBCF T hT_markov hT_wf c hc hβ₀ hβ₁).fixedPoint
    (mdpBellmanOpBCF T hT_markov hT_wf c hc β)

lemma mdpOptValueBCF_def {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁ =
      (contractingWith_mdpBellmanOpBCF T hT_markov hT_wf c hc hβ₀ hβ₁).fixedPoint
        (mdpBellmanOpBCF T hT_markov hT_wf c hc β) := rfl

/-- Bellman optimality fixed-point equation $\mathcal{B}_\beta J_\beta^* = J_\beta^*$. -/
theorem mdpBellmanOpBCF_mdpOptValueBCF {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    mdpBellmanOpBCF T hT_markov hT_wf c hc β (mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁) =
      mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁ :=
  (contractingWith_mdpBellmanOpBCF T hT_markov hT_wf c hc hβ₀ hβ₁).fixedPoint_isFixedPt

/-- Value-iteration convergence $(\mathcal{B}_\beta)^{[n]} v_0 \to J_\beta^*$ in
$C_b(X, \mathbb{R})$. -/
theorem tendsto_iterate_mdpBellmanOpBCF {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (v₀ : X →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ (mdpBellmanOpBCF T hT_markov hT_wf c hc β)^[n] v₀) atTop
      (𝓝 (mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁)) :=
  (contractingWith_mdpBellmanOpBCF T hT_markov hT_wf c hc hβ₀ hβ₁).tendsto_iterate_fixedPoint v₀

/-- Optimal discounted state-action cost function
$Q_\beta^*(x, u) = c(x, u) + \beta \int_X J_\beta^*(x')\,T(u)(x, dx')$. -/
noncomputable def mdpOptQBCF {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (u : U) : X →ᵇ ℝ :=
  mdpQOpBCF T hT_markov hT_wf c hc β (mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁) u

lemma mdpOptQBCF_def {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (u : U) :
    mdpOptQBCF T hT_markov hT_wf c hc hβ₀ hβ₁ u =
      mdpQOpBCF T hT_markov hT_wf c hc β (mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁) u := rfl

@[simp, grind =]
lemma mdpOptQBCF_apply {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (u : U) (x : X) :
    mdpOptQBCF T hT_markov hT_wf c hc hβ₀ hβ₁ u x =
      c x u + β * ∫ x', mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁ x' ∂(T u x) := rfl

/-- Pointwise Bellman optimality relation $J_\beta^*(x) = \min_{u \in U} Q_\beta^*(x, u)$. -/
theorem mdpOptValueBCF_eq_inf'_mdpOptQBCF {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (x : X) :
    mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁ x =
      Finset.univ.inf' Finset.univ_nonempty
        (fun u ↦ mdpOptQBCF T hT_markov hT_wf c hc hβ₀ hβ₁ u x) := by
  have hfp := congr_arg (fun f : X →ᵇ ℝ ↦ f x)
    (mdpBellmanOpBCF_mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁)
  simpa only [mdpBellmanOpBCF_apply, mdpOptQBCF_def] using hfp.symm

lemma mdpOptValueBCF_le_mdpOptQBCF {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (x : X) (u : U) :
    mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁ x ≤
      mdpOptQBCF T hT_markov hT_wf c hc hβ₀ hβ₁ u x := by
  rw [mdpOptValueBCF_eq_inf'_mdpOptQBCF T hT_markov hT_wf c hc hβ₀ hβ₁ x]
  exact Finset.inf'_le (f := fun u ↦ mdpOptQBCF T hT_markov hT_wf c hc hβ₀ hβ₁ u x)
    (Finset.mem_univ u)

end ContinuousMDP

/-! ### Part 2: Stationary Measurable Policy Evaluation -/

section PolicyEvaluationBasic

variable {X U : Type*} [MeasurableSpace X]

/-- One-step policy expectation operator $(P_\gamma f)(x) = \int_X f(x')\,T(\gamma(x))(x, dx')$
for a stationary policy $\gamma : X \to U$. -/
noncomputable def policyStepOp (T : U → Kernel X X) (γ : X → U) (f : X → ℝ) (x : X) : ℝ :=
  ∫ x', f x' ∂(T (γ x) x)

lemma policyStepOp_def (T : U → Kernel X X) (γ : X → U) (f : X → ℝ) :
    policyStepOp T γ f = fun x ↦ ∫ x', f x' ∂(T (γ x) x) := rfl

@[simp, grind =]
lemma policyStepOp_apply (T : U → Kernel X X) (γ : X → U) (f : X → ℝ) (x : X) :
    policyStepOp T γ f x = ∫ x', f x' ∂(T (γ x) x) := rfl

/-- Discounted expected total cost
$J_\beta(x, \gamma) = \sum_{t=0}^\infty \beta^t (P_\gamma^{[t]} c_\gamma)(x)$
of a stationary policy $\gamma : X \to U$ starting from state $x \in X$. -/
noncomputable def mdpPolicyValue (T : U → Kernel X X) (c : X → U → ℝ) (β : ℝ) (γ : X → U)
    (x : X) : ℝ :=
  ∑' t : ℕ, β ^ t * ((policyStepOp T γ)^[t] (fun y ↦ c y (γ y))) x

lemma mdpPolicyValue_def (T : U → Kernel X X) (c : X → U → ℝ) (β : ℝ) (γ : X → U) :
    mdpPolicyValue T c β γ =
      fun x ↦ ∑' t : ℕ, β ^ t * ((policyStepOp T γ)^[t] (fun y ↦ c y (γ y))) x := rfl

@[simp, grind =]
lemma mdpPolicyValue_apply (T : U → Kernel X X) (c : X → U → ℝ) (β : ℝ) (γ : X → U) (x : X) :
    mdpPolicyValue T c β γ x =
      ∑' t : ℕ, β ^ t * ((policyStepOp T γ)^[t] (fun y ↦ c y (γ y))) x := rfl

private lemma integrable_of_measurable_bounded {f : X → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]; exact hM x)

private lemma abs_policyStepOp_le (T : U → Kernel X X) (hT_markov : ∀ u, IsMarkovKernel (T u))
    (γ : X → U) {f : X → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (x : X) :
    |policyStepOp T γ f x| ≤ M := by
  have _ : IsMarkovKernel (T (γ x)) := hT_markov (γ x)
  rw [policyStepOp_apply, ← Real.norm_eq_abs]
  calc
    ‖∫ x', f x' ∂(T (γ x) x)‖ ≤ ∫ x', ‖f x'‖ ∂(T (γ x) x) := norm_integral_le_integral_norm _
    _ ≤ ∫ _, M ∂(T (γ x) x) :=
      integral_mono (integrable_of_measurable_bounded hf hM _).norm (integrable_const M)
        (fun x' ↦ by rw [Real.norm_eq_abs]; exact hM x')
    _ = M := by simp

private lemma measurable_piecewise_by_action [Finite U] [MeasurableSpace U]
    [DiscreteMeasurableSpace U] {γ : X → U} (hγ : Measurable γ) {F : U → X → ℝ}
    (hF : ∀ u, Measurable (F u)) : Measurable (fun x ↦ F (γ x) x) := by
  classical
  have _ : Fintype U := Fintype.ofFinite U
  have heq : (fun x ↦ F (γ x) x) = fun x ↦ ∑ u : U, Set.indicator (γ ⁻¹' {u}) (F u) x := by
    ext x
    rw [Finset.sum_eq_single (γ x)]
    · simp
    · intro u _ hu; simp [Set.indicator_of_notMem, Ne.symm hu]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun u _ ↦
    (hF u).indicator (hγ (measurableSet_singleton u))

private lemma measurable_and_bound_iterate_policyStepOp [Finite U] [MeasurableSpace U]
    [DiscreteMeasurableSpace U] (T : U → Kernel X X) (hT_markov : ∀ u, IsMarkovKernel (T u))
    {γ : X → U} (hγ : Measurable γ) {f : X → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) (t : ℕ) :
    Measurable ((policyStepOp T γ)^[t] f) ∧ ∀ x, |((policyStepOp T γ)^[t] f) x| ≤ M := by
  induction t with
  | zero => exact ⟨hf, hM⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨measurable_piecewise_by_action hγ
        (F := fun u y ↦ ∫ x', ((policyStepOp T γ)^[t] f) x' ∂(T u y))
        (fun u ↦ (ih.1.stronglyMeasurable.integral_kernel (κ := T u)).measurable),
      fun x ↦ abs_policyStepOp_le T hT_markov γ ih.1 ih.2 x⟩

private lemma sub_le_div_of_bellman_sub_le (T : U → Kernel X X)
    (hT_markov : ∀ u, IsMarkovKernel (T u)) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {γ : X → U} {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M : ℝ} (hM : ∀ x, |f x - g x| ≤ M) {δ : ℝ}
    (hstep : ∀ x, f x - g x ≤ δ + β * ∫ x', (f x' - g x') ∂(T (γ x) x)) (x : X) :
    f x - g x ≤ δ / (1 - β) := by
  have hfg : Measurable (fun y ↦ f y - g y) := hf.sub hg
  have hiter : ∀ n : ℕ, ∀ y : X,
      f y - g y ≤ (∑ k ∈ Finset.range n, β ^ k) * δ + β ^ n * max M 0 := fun n ↦ by
    induction n with
    | zero =>
      intro y
      simp only [Finset.range_zero, Finset.sum_empty, zero_mul, pow_zero, one_mul, zero_add]
      exact (le_abs_self _).trans ((hM y).trans (le_max_left M 0))
    | succ n ih =>
      intro y; have _ : IsMarkovKernel (T (γ y)) := hT_markov (γ y)
      have hmono : ∫ x', (f x' - g x') ∂(T (γ y) y) ≤
          (∑ k ∈ Finset.range n, β ^ k) * δ + β ^ n * max M 0 :=
        (integral_mono (integrable_of_measurable_bounded hfg hM _) (integrable_const _) ih).trans_eq
          (by simp)
      have hsum_succ : ∑ k ∈ Finset.range (n + 1), β ^ k = 1 + β * ∑ k ∈ Finset.range n, β ^ k := by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]; simp only [pow_succ', add_comm]
      calc
        f y - g y ≤ δ + β * ∫ x', (f x' - g x') ∂(T (γ y) y) := hstep y
        _ ≤ δ + β * ((∑ k ∈ Finset.range n, β ^ k) * δ + β ^ n * max M 0) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hmono hβ₀) δ
        _ = (∑ k ∈ Finset.range (n + 1), β ^ k) * δ + β ^ (n + 1) * max M 0 := by
          rw [hsum_succ, pow_succ']; ring
  have hlim : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, β ^ k) * δ + β ^ n * max M 0)
      atTop (𝓝 (δ / (1 - β))) := by
    have htarget : (1 - β)⁻¹ * δ + 0 = δ / (1 - β) := by rw [add_zero, div_eq_inv_mul]
    rw [← htarget]
    exact (((hasSum_geometric_of_lt_one hβ₀ hβ₁).tendsto_sum_nat).mul_const δ).add
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁).mul_const (max M 0))
  exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ hiter n x)

end PolicyEvaluationBasic

section PolicyEvaluationTheorems

variable {X U : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [Finite U] [Nonempty U] [MeasurableSpace U] [DiscreteMeasurableSpace U]

/-- Summability of the discounted cost series for any measurable policy $\gamma$ and
$\beta \in [0, 1)$. -/
lemma summable_mdpPolicyValue_terms (T : U → Kernel X X) (hT_markov : ∀ u, IsMarkovKernel (T u))
    (c : X → U → ℝ) (hc : ∀ u, Continuous (fun x ↦ c x u)) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {γ : X → U} (hγ : Measurable γ) (x : X) :
    Summable (fun t : ℕ ↦ β ^ t * ((policyStepOp T γ)^[t] (fun y ↦ c y (γ y))) x) := by
  obtain ⟨M, _, hM⟩ := exists_cost_bound c hc
  have hfc : Measurable (fun y ↦ c y (γ y)) :=
    measurable_piecewise_by_action hγ (F := fun u y ↦ c y u) (fun u ↦ (hc u).measurable)
  have hbound : ∀ t, ‖β ^ t * ((policyStepOp T γ)^[t] (fun y ↦ c y (γ y))) x‖ ≤ β ^ t * M := by
    intro t
    have ht := (measurable_and_bound_iterate_policyStepOp T hT_markov hγ hfc
      (fun y ↦ hM y (γ y)) t).2 x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t)]
    exact mul_le_mul_of_nonneg_left ht (pow_nonneg hβ₀ t)
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ₀ hβ₁).mul_right M) hbound

/-- Measurability and uniform boundedness of `mdpPolicyValue T c β γ` for any measurable policy
$\gamma$. -/
theorem measurable_and_bounded_mdpPolicyValue (T : U → Kernel X X)
    (hT_markov : ∀ u, IsMarkovKernel (T u)) (c : X → U → ℝ)
    (hc : ∀ u, Continuous (fun x ↦ c x u)) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {γ : X → U} (hγ : Measurable γ) :
    Measurable (mdpPolicyValue T c β γ) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x : X, |mdpPolicyValue T c β γ x| ≤ B := by
  obtain ⟨M, hM₀, hM⟩ := exists_cost_bound c hc
  have hfc : Measurable (fun y ↦ c y (γ y)) :=
    measurable_piecewise_by_action hγ (F := fun u y ↦ c y u) (fun u ↦ (hc u).measurable)
  have hiter := measurable_and_bound_iterate_policyStepOp T hT_markov hγ hfc (fun y ↦ hM y (γ y))
  have hmeas : Measurable (mdpPolicyValue T c β γ) := by
    refine measurable_of_tendsto_metrizable
      (f := fun N x ↦ ∑ t ∈ Finset.range N, β ^ t * ((policyStepOp T γ)^[t] (fun y ↦ c y (γ y))) x)
      (fun N ↦ Finset.measurable_sum _ fun t _ ↦ measurable_const.mul (hiter t).1) ?_
    rw [tendsto_pi_nhds]
    intro x
    exact (summable_mdpPolicyValue_terms T hT_markov c hc hβ₀ hβ₁ hγ x).hasSum.tendsto_sum_nat
  refine ⟨hmeas, M / (1 - β), div_nonneg hM₀ (sub_pos.mpr hβ₁).le, fun x ↦ ?_⟩
  rw [mdpPolicyValue_apply, ← Real.norm_eq_abs]
  have hgeom : Summable (fun t : ℕ ↦ β ^ t * M) :=
    (summable_geometric_of_lt_one hβ₀ hβ₁).mul_right M
  calc
    ‖∑' t : ℕ, β ^ t * ((policyStepOp T γ)^[t] (fun y ↦ c y (γ y))) x‖
        ≤ ∑' t : ℕ, ‖β ^ t * ((policyStepOp T γ)^[t] (fun y ↦ c y (γ y))) x‖ :=
      norm_tsum_le_tsum_norm (summable_mdpPolicyValue_terms T hT_markov c hc hβ₀ hβ₁ hγ x).norm
    _ ≤ ∑' t : ℕ, β ^ t * M := by
      refine Summable.tsum_le_tsum (fun t ↦ ?_)
        (summable_mdpPolicyValue_terms T hT_markov c hc hβ₀ hβ₁ hγ x).norm hgeom
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t)]
      exact mul_le_mul_of_nonneg_left ((hiter t).2 x) (pow_nonneg hβ₀ t)
    _ = M / (1 - β) := by rw [tsum_mul_right, tsum_geometric_of_lt_one hβ₀ hβ₁, div_eq_inv_mul]

/-- Bellman policy evaluation fixed-point equation:
$J_\beta(x, \gamma) = c(x, \gamma(x)) + \beta \int_X J_\beta(x', \gamma)\,T(\gamma(x))(x, dx')$
for any measurable policy $\gamma : X \to U$ and $\beta \in [0, 1)$. -/
theorem mdpPolicyValue_eq_bellman (T : U → Kernel X X) (hT_markov : ∀ u, IsMarkovKernel (T u))
    (c : X → U → ℝ) (hc : ∀ u, Continuous (fun x ↦ c x u)) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {γ : X → U} (hγ : Measurable γ) (x : X) :
    mdpPolicyValue T c β γ x =
      c x (γ x) + β * ∫ x', mdpPolicyValue T c β γ x' ∂(T (γ x) x) := by
  have _ : IsMarkovKernel (T (γ x)) := hT_markov (γ x)
  obtain ⟨M, hM₀, hM⟩ := exists_cost_bound c hc
  have hfc : Measurable (fun y ↦ c y (γ y)) :=
    measurable_piecewise_by_action hγ (F := fun u y ↦ c y u) (fun u ↦ (hc u).measurable)
  have hiter := measurable_and_bound_iterate_policyStepOp T hT_markov hγ hfc (fun y ↦ hM y (γ y))
  have hsum := summable_mdpPolicyValue_terms T hT_markov c hc hβ₀ hβ₁ hγ x
  rw [mdpPolicyValue_apply, hsum.tsum_eq_zero_add]
  simp only [pow_zero, one_mul, Function.iterate_zero_apply]
  congr 1
  have hshift :
      (fun t : ℕ ↦ β ^ (t + 1) * ((policyStepOp T γ)^[t + 1] (fun y ↦ c y (γ y))) x) =
      fun t : ℕ ↦
        β * ∫ x', β ^ t * ((policyStepOp T γ)^[t] (fun y ↦ c y (γ y))) x' ∂(T (γ x) x) := by
    ext t
    rw [pow_succ', Function.iterate_succ_apply', policyStepOp_apply, mul_assoc,
      integral_const_mul]
  rw [hshift, tsum_mul_left]
  congr 1
  symm
  refine integral_tsum (fun t ↦ (measurable_const.mul (hiter t).1).aestronglyMeasurable) ?_
  have hbound : ∀ t : ℕ,
      ∫⁻ x', ‖β ^ t * ((policyStepOp T γ)^[t] (fun y ↦ c y (γ y))) x'‖ₑ ∂(T (γ x) x) ≤
        ENNReal.ofReal (β ^ t * M) := fun t ↦ by
    calc
      ∫⁻ x', ‖β ^ t * ((policyStepOp T γ)^[t] (fun y ↦ c y (γ y))) x'‖ₑ ∂(T (γ x) x)
          ≤ ∫⁻ _, ENNReal.ofReal (β ^ t * M) ∂(T (γ x) x) := by
        refine lintegral_mono fun x' ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((hiter t).2 x')
          (pow_nonneg hβ₀ t))
      _ = ENNReal.ofReal (β ^ t * M) := by simp
  have hgeom : Summable (fun t : ℕ ↦ β ^ t * M) :=
    (summable_geometric_of_lt_one hβ₀ hβ₁).mul_right M
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t ↦ mul_nonneg (pow_nonneg hβ₀ t) hM₀) hgeom]
  exact ENNReal.ofReal_ne_top

end PolicyEvaluationTheorems

section PolicyOptimalityComparison

variable {X U : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [Fintype U] [Nonempty U] [MeasurableSpace U] [DiscreteMeasurableSpace U]

/-- Optimality dominance: for every measurable stationary policy $\gamma : X \to U$ and every
state $x \in X$, $J_\beta^*(x) \le J_\beta(x, \gamma)$. -/
theorem mdpOptValueBCF_le_mdpPolicyValue (T : U → Kernel X X)
    (hT_markov : ∀ u, IsMarkovKernel (T u)) (hT_wf : ∀ u, IsWeakFellerKernel (T u))
    (c : X → U → ℝ) (hc : ∀ u, Continuous (fun x ↦ c x u)) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {γ : X → U} (hγ : Measurable γ) (x : X) :
    mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁ x ≤ mdpPolicyValue T c β γ x := by
  let Jstar := mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁
  obtain ⟨hJγ_meas, B, _, hB⟩ :=
    measurable_and_bounded_mdpPolicyValue T hT_markov c hc hβ₀ hβ₁ hγ
  have hsub := sub_le_div_of_bellman_sub_le T hT_markov hβ₀ hβ₁ (γ := γ)
    Jstar.continuous.measurable hJγ_meas (M := ‖Jstar‖ + B)
    (fun y ↦ (abs_sub _ _).trans (add_le_add (Jstar.norm_coe_le_norm y) (hB y)))
    (δ := 0) (fun y ↦ ?_) x
  · simp only [zero_div, sub_nonpos] at hsub; exact hsub
  · have _ : IsMarkovKernel (T (γ y)) := hT_markov (γ y)
    have hle := mdpOptValueBCF_le_mdpOptQBCF T hT_markov hT_wf c hc hβ₀ hβ₁ y (γ y)
    rw [mdpOptQBCF_apply] at hle
    have hpol := mdpPolicyValue_eq_bellman T hT_markov c hc hβ₀ hβ₁ hγ y
    have hJγ_int := integrable_of_measurable_bounded hJγ_meas hB (T (γ y) y)
    rw [integral_sub (Jstar.integrable (T (γ y) y)) hJγ_int]; linarith

/-- Bellman-residual performance bound: if a measurable stationary policy $\gamma : X \to U$
satisfies $Q_\beta^*(x, \gamma(x)) - J_\beta^*(x) \le \delta$ for all $x \in X$, then
$J_\beta(x, \gamma) - J_\beta^*(x) \le \delta / (1 - \beta)$ for all $x \in X$. -/
theorem mdpPolicyValue_sub_mdpOptValueBCF_le (T : U → Kernel X X)
    (hT_markov : ∀ u, IsMarkovKernel (T u)) (hT_wf : ∀ u, IsWeakFellerKernel (T u))
    (c : X → U → ℝ) (hc : ∀ u, Continuous (fun x ↦ c x u)) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {γ : X → U} (hγ : Measurable γ) {δ : ℝ}
    (hres : ∀ x, mdpOptQBCF T hT_markov hT_wf c hc hβ₀ hβ₁ (γ x) x -
      mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁ x ≤ δ) (x : X) :
    mdpPolicyValue T c β γ x - mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁ x ≤
      δ / (1 - β) := by
  let Jstar := mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁
  obtain ⟨hJγ_meas, B, _, hB⟩ :=
    measurable_and_bounded_mdpPolicyValue T hT_markov c hc hβ₀ hβ₁ hγ
  refine sub_le_div_of_bellman_sub_le T hT_markov hβ₀ hβ₁ (γ := γ)
    hJγ_meas Jstar.continuous.measurable (M := B + ‖Jstar‖)
    (fun y ↦ (abs_sub _ _).trans (add_le_add (hB y) (Jstar.norm_coe_le_norm y))) (fun y ↦ ?_) x
  have _ : IsMarkovKernel (T (γ y)) := hT_markov (γ y)
  have hpol := mdpPolicyValue_eq_bellman T hT_markov c hc hβ₀ hβ₁ hγ y
  have hres_y := hres y
  rw [mdpOptQBCF_apply] at hres_y
  have hJγ_int := integrable_of_measurable_bounded hJγ_meas hB (T (γ y) y)
  rw [integral_sub hJγ_int (Jstar.integrable (T (γ y) y))]; linarith

end PolicyOptimalityComparison

/-! ### Part 3: State-Space Quantizer and Quantized Finite MDP -/

section QuantizerRadius

variable {X S : Type*} [MetricSpace X] [Fintype S] [Nonempty S]

/-- Maximum bin diameter $\bar{L} = \max_{s \in S} \mathrm{diam}(g^{-1}(\{s\}))$ of a
state-space quantizer $g : X \to S$. -/
noncomputable def quantizerRadius (g : X → S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦ Metric.diam (g ⁻¹' {s}))

lemma quantizerRadius_def (g : X → S) :
    quantizerRadius g =
      Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦ Metric.diam (g ⁻¹' {s})) := rfl

lemma quantizerRadius_nonneg (g : X → S) : 0 ≤ quantizerRadius g := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  exact Metric.diam_nonneg.trans
    (Finset.le_sup' (fun s : S ↦ Metric.diam (g ⁻¹' {s})) (Finset.mem_univ s₀))

/-- Any two states mapped to the same quantization cell lie at distance at most
`quantizerRadius g`. -/
lemma dist_le_quantizerRadius_of_eq [CompactSpace X] (g : X → S) {x y : X} (hxy : g x = g y) :
    dist x y ≤ quantizerRadius g := by
  have hbdd : Bornology.IsBounded (g ⁻¹' {g x}) :=
    (isCompact_univ.isBounded).subset (Set.subset_univ _)
  exact (Metric.dist_le_diam_of_mem hbdd (rfl : x ∈ g ⁻¹' {g x}) hxy.symm).trans
    (Finset.le_sup' (fun s : S ↦ Metric.diam (g ⁻¹' {s})) (Finset.mem_univ (g x)))

end QuantizerRadius

section QuantizedFiniteMDP

variable {X U S : Type*} [MeasurableSpace X]

/-- Quantized one-step cost $\bar{c}(s, u) = \int_X c(x, u)\,\nu(s, u)(dx)$ obtained by averaging
$c(\cdot, u)$ over quantization cell $s$ with respect to weighting measure $\nu(s, u)$. -/
noncomputable def quantizedCost (c : X → U → ℝ) (ν : S → U → Measure X) (s : S) (u : U) : ℝ :=
  ∫ x, c x u ∂(ν s u)

lemma quantizedCost_def (c : X → U → ℝ) (ν : S → U → Measure X) (s : S) (u : U) :
    quantizedCost c ν s u = ∫ x, c x u ∂(ν s u) := rfl

@[simp, grind =]
lemma quantizedCost_apply (c : X → U → ℝ) (ν : S → U → Measure X) (s : S) (u : U) :
    quantizedCost c ν s u = ∫ x, c x u ∂(ν s u) := rfl

variable [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  (T : U → Kernel X X) (hT_markov : ∀ u, IsMarkovKernel (T u))
  {g : X → S} (hg : Measurable g)
  (ν : S → U → Measure X) (hν_prob : ∀ s u, IsProbabilityMeasure (ν s u))

include hT_markov hg hν_prob in
/-- The cell transition probabilities
$s_1 \mapsto \int_X T(u)(x, g^{-1}(\{s_1\}))\,\nu(s, u)(dx)$ sum to $1$ over $S$. -/
lemma sum_quantizedTransition_weights (s : S) (u : U) :
    ∑ s₁ : S, ENNReal.ofReal (∫ x, (T u x).real (g ⁻¹' {s₁}) ∂(ν s u)) = 1 := by
  have _ : IsMarkovKernel (T u) := hT_markov u
  have _ : IsProbabilityMeasure (ν s u) := hν_prob s u
  have hmeas_cell : ∀ s₁ : S, MeasurableSet (g ⁻¹' {s₁}) := fun s₁ ↦ hg (measurableSet_singleton s₁)
  have hint_cell : ∀ s₁ : S, Integrable (fun x ↦ (T u x).real (g ⁻¹' {s₁})) (ν s u) := fun s₁ ↦ by
    refine Integrable.of_bound
      ((T u).measurable_coe (hmeas_cell s₁)).ennreal_toReal.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  rw [← ENNReal.ofReal_sum_of_nonneg (fun s₁ _ ↦ integral_nonneg fun _ ↦ measureReal_nonneg),
    ← integral_finsetSum Finset.univ (fun s₁ _ ↦ hint_cell s₁)]
  have hsum_one : ∀ x : X, ∑ s₁ : S, (T u x).real (g ⁻¹' {s₁}) = 1 := fun x ↦ by
    have hdisj : PairwiseDisjoint (Finset.univ : Finset S) (fun s₁ ↦ g ⁻¹' {s₁}) :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hy₁ hy₂ ↦ hne (hy₁.symm.trans hy₂)
    rw [← measureReal_biUnion_finset hdisj (fun s₁ _ ↦ hmeas_cell s₁)]
    have hunion : (⋃ s₁ ∈ (Finset.univ : Finset S), g ⁻¹' {s₁}) = Set.univ := by ext y; simp
    rw [hunion, probReal_univ]
  simp only [hsum_one, integral_const, probReal_univ, smul_eq_mul, mul_one, ENNReal.ofReal_one]

/-- Quantized finite-state transition kernel
$\bar{P}(s_1 \mid s, u) = \int_X T(u)(x, g^{-1}(\{s_1\}))\,\nu(s, u)(dx)$ as a `PMF S`. -/
noncomputable def quantizedTransition (s : S) (u : U) : PMF S :=
  PMF.ofFintype (fun s₁ : S ↦ ENNReal.ofReal (∫ x, (T u x).real (g ⁻¹' {s₁}) ∂(ν s u)))
    (sum_quantizedTransition_weights T hT_markov hg ν hν_prob s u)

lemma quantizedTransition_def (s : S) (u : U) :
    quantizedTransition T hT_markov hg ν hν_prob s u =
      PMF.ofFintype (fun s₁ : S ↦ ENNReal.ofReal (∫ x, (T u x).real (g ⁻¹' {s₁}) ∂(ν s u)))
        (sum_quantizedTransition_weights T hT_markov hg ν hν_prob s u) := rfl

@[simp, grind =]
lemma quantizedTransition_apply (s : S) (u : U) (s₁ : S) :
    quantizedTransition T hT_markov hg ν hν_prob s u s₁ =
      ENNReal.ofReal (∫ x, (T u x).real (g ⁻¹' {s₁}) ∂(ν s u)) := rfl

lemma quantizedTransition_toReal (s : S) (u : U) (s₁ : S) :
    (quantizedTransition T hT_markov hg ν hν_prob s u s₁).toReal =
      ∫ x, (T u x).real (g ⁻¹' {s₁}) ∂(ν s u) := by
  rw [quantizedTransition_apply, ENNReal.toReal_ofReal]
  exact integral_nonneg fun _ ↦ measureReal_nonneg

/-- Disintegration identity: for any $f : S \to \mathbb{R}$, averaging $f(g(x'))$ against $T(u)(x)$
and then against $\nu(s, u)$ equals the finite-state expectation of $f$ under
`quantizedTransition`. -/
lemma sum_quantizedTransition_mul_eq_integral (s : S) (u : U) (f : S → ℝ) :
    ∑ s₁ : S, (quantizedTransition T hT_markov hg ν hν_prob s u s₁).toReal * f s₁ =
      ∫ x, (∫ x', f (g x') ∂(T u x)) ∂(ν s u) := by
  have _ : IsMarkovKernel (T u) := hT_markov u
  have _ : IsProbabilityMeasure (ν s u) := hν_prob s u
  have hmeas_cell : ∀ s₁ : S, MeasurableSet (g ⁻¹' {s₁}) := fun s₁ ↦ hg (measurableSet_singleton s₁)
  have hinner : ∀ x : X, ∫ x', f (g x') ∂(T u x) =
      ∑ s₁ : S, (T u x).real (g ⁻¹' {s₁}) * f s₁ := fun x ↦ by
    have hcomp : (fun x' ↦ f (g x')) =
        fun x' ↦ ∑ s₁ : S, Set.indicator (g ⁻¹' {s₁}) (fun _ ↦ f s₁) x' := by
      ext x'
      rw [Finset.sum_eq_single (g x')]
      · simp
      · intro s₁ _ hs₁; simp [Set.indicator_of_notMem, Ne.symm hs₁]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hcomp, integral_finsetSum Finset.univ]
    · refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [integral_indicator_const (f s₁) (hmeas_cell s₁), smul_eq_mul]
    · exact fun s₁ _ ↦ (integrable_const (f s₁)).indicator (hmeas_cell s₁)
  have hint : ∀ s₁ : S, Integrable (fun x ↦ (T u x).real (g ⁻¹' {s₁}) * f s₁) (ν s u) := fun s₁ ↦ by
    refine Integrable.of_bound
      ((((T u).measurable_coe (hmeas_cell s₁)).ennreal_toReal.mul measurable_const)
        |>.aestronglyMeasurable) |f s₁| (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
    exact mul_le_of_le_one_left (abs_nonneg _) measureReal_le_one
  simp_rw [hinner]
  rw [integral_finsetSum Finset.univ (fun s₁ _ ↦ hint s₁)]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  rw [quantizedTransition_toReal, integral_mul_const]

/-- One-step quantized $Q$-operator
$(\bar{Q}_\beta(V))(s, u) = \bar{c}(s, u) + \beta \sum_{s_1} \bar{P}(s_1 \mid s, u) V(s_1)$
on $S \to \mathbb{R}$. -/
noncomputable def quantizedQOp (c : X → U → ℝ) (β : ℝ) (V : S → ℝ) (s : S) (u : U) : ℝ :=
  quantizedCost c ν s u +
    β * ∑ s₁ : S, (quantizedTransition T hT_markov hg ν hν_prob s u s₁).toReal * V s₁

lemma quantizedQOp_def (c : X → U → ℝ) (β : ℝ) (V : S → ℝ) (s : S) (u : U) :
    quantizedQOp T hT_markov hg ν hν_prob c β V s u =
      quantizedCost c ν s u +
        β * ∑ s₁ : S, (quantizedTransition T hT_markov hg ν hν_prob s u s₁).toReal * V s₁ := rfl

@[simp, grind =]
lemma quantizedQOp_apply (c : X → U → ℝ) (β : ℝ) (V : S → ℝ) (s : S) (u : U) :
    quantizedQOp T hT_markov hg ν hν_prob c β V s u =
      quantizedCost c ν s u +
        β * ∑ s₁ : S, (quantizedTransition T hT_markov hg ν hν_prob s u s₁).toReal * V s₁ := rfl

variable [Fintype U] [Nonempty U]

/-- Quantized finite-MDP Bellman operator
$(\bar{\mathcal{B}}_\beta V)(s) = \min_{u \in U} \bar{Q}_\beta(V)(s, u)$ on $S \to \mathbb{R}$. -/
noncomputable def quantizedBellmanOp (c : X → U → ℝ) (β : ℝ) (V : S → ℝ) (s : S) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun u ↦ quantizedQOp T hT_markov hg ν hν_prob c β V s u)

lemma quantizedBellmanOp_def (c : X → U → ℝ) (β : ℝ) (V : S → ℝ) :
    quantizedBellmanOp T hT_markov hg ν hν_prob c β V =
      fun s ↦ Finset.univ.inf' Finset.univ_nonempty
        (fun u ↦ quantizedQOp T hT_markov hg ν hν_prob c β V s u) := rfl

@[simp, grind =]
lemma quantizedBellmanOp_apply (c : X → U → ℝ) (β : ℝ) (V : S → ℝ) (s : S) :
    quantizedBellmanOp T hT_markov hg ν hν_prob c β V s =
      Finset.univ.inf' Finset.univ_nonempty
        (fun u ↦ quantizedQOp T hT_markov hg ν hν_prob c β V s u) := rfl

/-- Banach contraction of `quantizedBellmanOp` on the finite sup-metric space $S \to \mathbb{R}$
with contraction factor $\beta \in [0, 1)$. -/
theorem contractingWith_quantizedBellmanOp (c : X → U → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ContractingWith ⟨β, hβ₀⟩ (quantizedBellmanOp T hT_markov hg ν hν_prob c β) := by
  refine ⟨hβ₁, LipschitzWith.of_dist_le_mul fun V₁ V₂ ↦ ?_⟩
  change dist (quantizedBellmanOp T hT_markov hg ν hν_prob c β V₁)
    (quantizedBellmanOp T hT_markov hg ν hν_prob c β V₂) ≤ β * dist V₁ V₂
  rw [dist_pi_le_iff (mul_nonneg hβ₀ dist_nonneg)]
  intro s
  rw [Real.dist_eq, quantizedBellmanOp_apply, quantizedBellmanOp_apply]
  refine abs_inf'_sub_inf'_le Finset.univ Finset.univ_nonempty _ _ fun u _ ↦ ?_
  simp only [quantizedQOp_apply]
  have hsub :
      quantizedCost c ν s u +
        β * ∑ s₁ : S, (quantizedTransition T hT_markov hg ν hν_prob s u s₁).toReal * V₁ s₁ -
      (quantizedCost c ν s u +
        β * ∑ s₁ : S, (quantizedTransition T hT_markov hg ν hν_prob s u s₁).toReal * V₂ s₁) =
      β * ∑ s₁ : S, (quantizedTransition T hT_markov hg ν hν_prob s u s₁).toReal *
        (V₁ s₁ - V₂ s₁) := by
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun s₁ _ ↦ by ring
  rw [hsub, abs_mul, abs_of_nonneg hβ₀]
  refine mul_le_mul_of_nonneg_left ?_ hβ₀
  have hsum_prob : ∑ s₁ : S, (quantizedTransition T hT_markov hg ν hν_prob s u s₁).toReal = 1 := by
    have h1 := sum_quantizedTransition_mul_eq_integral T hT_markov hg ν hν_prob s u (fun _ ↦ 1)
    have _ : IsMarkovKernel (T u) := hT_markov u
    have _ : IsProbabilityMeasure (ν s u) := hν_prob s u
    simpa only [mul_one, integral_const, probReal_univ, smul_eq_mul] using h1
  calc
    |∑ s₁ : S, (quantizedTransition T hT_markov hg ν hν_prob s u s₁).toReal * (V₁ s₁ - V₂ s₁)|
        ≤ ∑ s₁ : S, |(quantizedTransition T hT_markov hg ν hν_prob s u s₁).toReal *
            (V₁ s₁ - V₂ s₁)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s₁ : S, (quantizedTransition T hT_markov hg ν hν_prob s u s₁).toReal * dist V₁ V₂ := by
      refine Finset.sum_le_sum fun s₁ _ ↦ ?_
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.dist_eq] using dist_le_pi_dist V₁ V₂ s₁) ENNReal.toReal_nonneg
    _ = dist V₁ V₂ := by rw [← Finset.sum_mul, hsum_prob, one_mul]

/-- Optimal discounted value function $V^* : S \to \mathbb{R}$ of the quantized finite MDP. -/
noncomputable def quantizedVStar (c : X → U → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) : S → ℝ :=
  (contractingWith_quantizedBellmanOp T hT_markov hg ν hν_prob c hβ₀ hβ₁).fixedPoint
    (quantizedBellmanOp T hT_markov hg ν hν_prob c β)

lemma quantizedVStar_def (c : X → U → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    quantizedVStar T hT_markov hg ν hν_prob c hβ₀ hβ₁ =
      (contractingWith_quantizedBellmanOp T hT_markov hg ν hν_prob c hβ₀ hβ₁).fixedPoint
        (quantizedBellmanOp T hT_markov hg ν hν_prob c β) := rfl

/-- Fixed-point equation $\bar{\mathcal{B}}_\beta V^* = V^*$ for the quantized finite MDP. -/
theorem quantizedBellmanOp_quantizedVStar (c : X → U → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    quantizedBellmanOp T hT_markov hg ν hν_prob c β
      (quantizedVStar T hT_markov hg ν hν_prob c hβ₀ hβ₁) =
      quantizedVStar T hT_markov hg ν hν_prob c hβ₀ hβ₁ :=
  (contractingWith_quantizedBellmanOp T hT_markov hg ν hν_prob c hβ₀ hβ₁).fixedPoint_isFixedPt

/-- Optimal discounted state-action cost function $Q^*(s, u)$ of the quantized finite MDP. -/
noncomputable def quantizedQStar (c : X → U → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (s : S) (u : U) : ℝ :=
  quantizedQOp T hT_markov hg ν hν_prob c β (quantizedVStar T hT_markov hg ν hν_prob c hβ₀ hβ₁) s u

lemma quantizedQStar_def (c : X → U → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (s : S) (u : U) :
    quantizedQStar T hT_markov hg ν hν_prob c hβ₀ hβ₁ s u =
      quantizedQOp T hT_markov hg ν hν_prob c β
        (quantizedVStar T hT_markov hg ν hν_prob c hβ₀ hβ₁) s u := rfl

@[simp, grind =]
lemma quantizedQStar_apply (c : X → U → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (s : S) (u : U) :
    quantizedQStar T hT_markov hg ν hν_prob c hβ₀ hβ₁ s u =
      quantizedCost c ν s u +
        β * ∑ s₁ : S, (quantizedTransition T hT_markov hg ν hν_prob s u s₁).toReal *
          quantizedVStar T hT_markov hg ν hν_prob c hβ₀ hβ₁ s₁ := rfl

lemma quantizedVStar_eq_inf'_quantizedQStar (c : X → U → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (s : S) :
    quantizedVStar T hT_markov hg ν hν_prob c hβ₀ hβ₁ s =
      Finset.univ.inf' Finset.univ_nonempty
        (fun u ↦ quantizedQStar T hT_markov hg ν hν_prob c hβ₀ hβ₁ s u) := by
  have hfp := congr_fun (quantizedBellmanOp_quantizedVStar T hT_markov hg ν hν_prob c hβ₀ hβ₁) s
  simpa only [quantizedBellmanOp_apply, quantizedQStar_def] using hfp.symm

lemma exists_quantizedGreedyAction (c : X → U → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (s : S) :
    ∃ u : U, quantizedQStar T hT_markov hg ν hν_prob c hβ₀ hβ₁ s u =
      quantizedVStar T hT_markov hg ν hν_prob c hβ₀ hβ₁ s := by
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun u ↦ quantizedQStar T hT_markov hg ν hν_prob c hβ₀ hβ₁ s u)
  rw [quantizedVStar_eq_inf'_quantizedQStar T hT_markov hg ν hν_prob c hβ₀ hβ₁ s]
  exact ⟨u, hu.symm⟩

/-- Greedy action selection on the quantized state space $S$. -/
noncomputable def quantizedGreedyAction (c : X → U → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (s : S) : U :=
  (exists_quantizedGreedyAction T hT_markov hg ν hν_prob c hβ₀ hβ₁ s).choose

lemma quantizedQStar_quantizedGreedyAction (c : X → U → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (s : S) :
    quantizedQStar T hT_markov hg ν hν_prob c hβ₀ hβ₁ s
      (quantizedGreedyAction T hT_markov hg ν hν_prob c hβ₀ hβ₁ s) =
      quantizedVStar T hT_markov hg ν hν_prob c hβ₀ hβ₁ s :=
  (exists_quantizedGreedyAction T hT_markov hg ν hν_prob c hβ₀ hβ₁ s).choose_spec

/-- Piecewise-constant greedy stationary policy $\hat{\gamma}(x) = u^*(g(x))$ induced by the
quantized limit $Q$-values $Q^*(s, u)$. -/
noncomputable def quantizedGreedyPolicy (c : X → U → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (x : X) : U :=
  quantizedGreedyAction T hT_markov hg ν hν_prob c hβ₀ hβ₁ (g x)

lemma quantizedGreedyPolicy_def (c : X → U → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    quantizedGreedyPolicy T hT_markov hg ν hν_prob c hβ₀ hβ₁ =
      fun x ↦ quantizedGreedyAction T hT_markov hg ν hν_prob c hβ₀ hβ₁ (g x) := rfl

@[simp, grind =]
lemma quantizedGreedyPolicy_apply (c : X → U → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (x : X) :
    quantizedGreedyPolicy T hT_markov hg ν hν_prob c hβ₀ hβ₁ x =
      quantizedGreedyAction T hT_markov hg ν hν_prob c hβ₀ hβ₁ (g x) := rfl

lemma measurable_quantizedGreedyPolicy [MeasurableSpace U]
    (c : X → U → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    Measurable (quantizedGreedyPolicy T hT_markov hg ν hν_prob c hβ₀ hβ₁) :=
  (measurable_of_countable _).comp hg

end QuantizedFiniteMDP

/-! ### Part 3b: Quantized Ergodicity and Almost-Sure Convergence (Section 3.2 Corollary) -/

section QuantizedErgodicConvergence

/-- Asymptotic ergodicity for quantized MDPs: the joint state-action
process `(X_{t+1}, X_t, U_t)` is asymptotically ergodic with limit probability measure `πγ`
putting strictly positive probability mass on every quantization cell `g ⁻¹' {s}` paired with
every action `u`. -/
structure IsQuantizedMDPErgodic {Ω X U S : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] (P : Measure Ω) [IsProbabilityMeasure P]
    (Xproc : ℕ → Ω → X) (Uproc : ℕ → Ω → U) (g : X → S)
    (πγ : Measure (X × X × U)) [IsProbabilityMeasure πγ] : Prop where
  /-- Time averages of every measurable `πγ`-integrable observable converge `P`-a.s. to its
  `πγ`-integral. -/
  ae_tendsto_average : ∀ f : X × X × U → ℝ, Measurable f → Integrable f πγ →
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
      ∑ t ∈ Finset.range N, f (Xproc (t + 1) ω, Xproc t ω, Uproc t ω))
      atTop (𝓝 (∫ z, f z ∂πγ))
  /-- Every quantization cell `g ⁻¹' {s}` and action `u` receives strictly positive marginal
  `πγ`-probability. -/
  pos_bin_marginal : ∀ s u, 0 < πγ (Set.univ ×ˢ (g ⁻¹' {s}) ×ˢ ({u} : Set U))

/-- Almost-sure convergence of Q-learning iterates for quantized MDPs under
`IsQuantizedMDPErgodic` (`\label{quant_erg}` and Section 3.2 Corollary). -/
theorem tendsto_qLearningIter_quantizedMDP_ae {Ω X U S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [Fintype U] [Nonempty U] [Fintype S] [Nonempty S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (Xproc : ℕ → Ω → X) (Uproc : ℕ → Ω → U)
    (c : X → U → ℝ) (hc_meas : Measurable (Function.uncurry c))
    {M_c : ℝ} (hc_bound : ∀ x u, |c x u| ≤ M_c)
    {g : X → S} (hg : Measurable g)
    (πγ : Measure (X × X × U)) [IsProbabilityMeasure πγ]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (Q₀ : S → U → ℝ)
    (hErg : IsQuantizedMDPErgodic P Xproc Uproc g πγ) :
    let Φ : X × X × U → S × S × U × ℝ := fun z ↦ (g z.1, g z.2.1, z.2.2, c z.2.1 z.2.2)
    let πS : Measure (S × S × U × ℝ) := πγ.map Φ
    ∀ᵐ ω ∂P, ∀ s u,
      Tendsto (fun t ↦ qLearningIter (fun k ↦ g (Xproc k ω)) (fun k ↦ Uproc k ω)
        (fun k ↦ c (Xproc k ω) (Uproc k ω)) β
        (fun t s u ↦ qLearningRate (fun k ↦ g (Xproc k ω)) (fun k ↦ Uproc k ω) s u t)
        Q₀ t s u)
        atTop (𝓝 (qStar (ergodicLimitCost πS)
          (ergodicLimitKernel πS (fun s u ↦ by
            have hΦ : Measurable Φ :=
              (hg.comp measurable_fst).prodMk <|
                (hg.comp (measurable_fst.comp measurable_snd)).prodMk <|
                (measurable_snd.comp measurable_snd).prodMk
                (hc_meas.comp ((measurable_fst.comp measurable_snd).prodMk
                  (measurable_snd.comp measurable_snd)))
            have hset : MeasurableSet
                ((Set.univ : Set S) ×ˢ ({s} : Set S) ×ˢ ({u} : Set U) ×ˢ (Set.univ : Set ℝ)) :=
              MeasurableSet.univ.prod <| (MeasurableSet.singleton s).prod <|
                (MeasurableSet.singleton u).prod MeasurableSet.univ
            rw [Measure.map_apply hΦ hset]
            have hpre : Φ ⁻¹' ((Set.univ : Set S) ×ˢ ({s} : Set S) ×ˢ ({u} : Set U) ×ˢ
                (Set.univ : Set ℝ)) = Set.univ ×ˢ (g ⁻¹' {s}) ×ˢ ({u} : Set U) := by
              ext ⟨x₁, x, v⟩; simp [Φ]
            rw [hpre]
            exact hErg.pos_bin_marginal s u))
          hβ₀ hβ₁ s u)) := by
  intro Φ πS
  have hΦ : Measurable Φ :=
    (hg.comp measurable_fst).prodMk <|
      (hg.comp (measurable_fst.comp measurable_snd)).prodMk <|
      (measurable_snd.comp measurable_snd).prodMk
      (hc_meas.comp ((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp measurable_snd)))
  have hπS_prob : IsProbabilityMeasure πS :=
    ⟨by rw [Measure.map_apply hΦ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hpos : ∀ s u, 0 < πS (Set.univ ×ˢ ({s} : Set S) ×ˢ ({u} : Set U) ×ˢ Set.univ) := by
    intro s u
    have hset : MeasurableSet
        ((Set.univ : Set S) ×ˢ ({s} : Set S) ×ˢ ({u} : Set U) ×ˢ (Set.univ : Set ℝ)) :=
      MeasurableSet.univ.prod <| (MeasurableSet.singleton s).prod <|
        (MeasurableSet.singleton u).prod MeasurableSet.univ
    rw [Measure.map_apply hΦ hset]
    have hpre : Φ ⁻¹' ((Set.univ : Set S) ×ˢ ({s} : Set S) ×ˢ ({u} : Set U) ×ˢ
        (Set.univ : Set ℝ)) = Set.univ ×ˢ (g ⁻¹' {s}) ×ˢ ({u} : Set U) := by
      ext ⟨x₁, x, v⟩; simp [Φ]
    rw [hpre]
    exact hErg.pos_bin_marginal s u
  have hint_cost : Integrable (fun z : S × S × U × ℝ ↦ z.2.2.2) πS := by
    dsimp only [πS]
    change Integrable (Prod.snd ∘ Prod.snd ∘ Prod.snd) (Measure.map Φ πγ)
    rw [integrable_map_measure
      (measurable_snd.comp (measurable_snd.comp measurable_snd)).aestronglyMeasurable
      hΦ.aemeasurable]
    refine Integrable.of_bound
      ((hc_meas.comp ((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp measurable_snd))).aestronglyMeasurable) M_c
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs]; exact hc_bound z.2.1 z.2.2)
  have hErgS : IsAsymptoticallyErgodic P (fun t ω ↦ g (Xproc t ω)) Uproc
      (fun t ω ↦ c (Xproc t ω) (Uproc t ω)) πS := by
    refine ⟨hint_cost, fun f hf hint ↦ ?_, hpos⟩
    have hfΦ_meas : Measurable (f ∘ Φ) := hf.comp hΦ
    have hfΦ_int : Integrable (f ∘ Φ) πγ :=
      (integrable_map_measure hf.aestronglyMeasurable hΦ.aemeasurable).mp hint
    have hint_eq : ∫ z, (f ∘ Φ) z ∂πγ = ∫ z, f z ∂πS :=
      (integral_map hΦ.aemeasurable hf.aestronglyMeasurable).symm
    filter_upwards [hErg.ae_tendsto_average (f ∘ Φ) hfΦ_meas hfΦ_int] with ω hω
    rw [hint_eq] at hω
    exact hω
  exact tendsto_qLearningIter_ae_of_isAsymptoticallyErgodic P (fun t ω ↦ g (Xproc t ω)) Uproc
    (fun t ω ↦ c (Xproc t ω) (Uproc t ω)) πS hβ₀ hβ₁ Q₀ hErgS

end QuantizedErgodicConvergence

/-! ### Part 4: Master Reduction Bound for Quantized MDPs -/

section MasterReduction

variable {X U S : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [Fintype U] [Nonempty U] [MeasurableSpace U] [DiscreteMeasurableSpace U]
  [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Master optimality-gap reduction for any weakly Feller MDP and any measurable quantizer:
if $Q_\beta^*(\cdot, u)$ varies by at most $\eta$ on every quantization cell $g^{-1}(\{s\})$, then
for every $x_0 \in X$,
$|J_\beta(x_0, \hat{\gamma}) - J_\beta^*(x_0)| \le 2 \eta / (1 - \beta)^2$. -/
theorem quantizedMDP_gap_le_of_cell_oscillation
    (T : U → Kernel X X) (hT_markov : ∀ u, IsMarkovKernel (T u))
    (hT_wf : ∀ u, IsWeakFellerKernel (T u)) (c : X → U → ℝ)
    (hc : ∀ u, Continuous (fun x ↦ c x u)) {g : X → S} (hg : Measurable g)
    (ν : S → U → Measure X) (hν_prob : ∀ s u, IsProbabilityMeasure (ν s u))
    (hν_supp : ∀ s u, (ν s u) (g ⁻¹' {s})ᶜ = 0)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {η : ℝ}
    (hQ_osc : ∀ (x x' : X) (u : U), g x = g x' →
      |mdpOptQBCF T hT_markov hT_wf c hc hβ₀ hβ₁ u x -
        mdpOptQBCF T hT_markov hT_wf c hc hβ₀ hβ₁ u x'| ≤ η)
    (x₀ : X) :
    |mdpPolicyValue T c β (quantizedGreedyPolicy T hT_markov hg ν hν_prob c hβ₀ hβ₁) x₀ -
      mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁ x₀| ≤
      2 * η / (1 - β) ^ 2 := by
  have _ : Nonempty X := ⟨x₀⟩
  have _ : Nonempty S := ⟨g x₀⟩
  set Jstar := mdpOptValueBCF T hT_markov hT_wf c hc hβ₀ hβ₁
  set Qstar := mdpOptQBCF T hT_markov hT_wf c hc hβ₀ hβ₁
  set Vbar := quantizedVStar T hT_markov hg ν hν_prob c hβ₀ hβ₁
  set Qbar := quantizedQStar T hT_markov hg ν hν_prob c hβ₀ hβ₁
  set γhat := quantizedGreedyPolicy T hT_markov hg ν hν_prob c hβ₀ hβ₁
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have hcell_ae : ∀ s u, ∀ᵐ y ∂(ν s u), g y = s := fun s u ↦
    ((ae_iff.mpr (hν_supp s u)) : ∀ᵐ y ∂(ν s u), y ∈ g ⁻¹' {s}).mono fun _ hy ↦ hy
  have hVbar_meas : Measurable (fun x' ↦ Vbar (g x')) := (measurable_of_countable _).comp hg
  let Mv : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦ |Vbar s|)
  have hVbar_bdd : ∀ x', |Vbar (g x')| ≤ Mv := fun x' ↦
    Finset.le_sup' (fun s : S ↦ |Vbar s|) (Finset.mem_univ (g x'))
  have hbdd_D : BddAbove (Set.range fun x : X ↦ |Vbar (g x) - Jstar x|) :=
    ⟨Mv + ‖Jstar‖, by
      rintro _ ⟨x, rfl⟩
      exact (abs_sub _ _).trans (add_le_add (hVbar_bdd x) (Jstar.norm_coe_le_norm x))⟩
  let D : ℝ := ⨆ x : X, |Vbar (g x) - Jstar x|
  have hD_ge : ∀ x : X, |Vbar (g x) - Jstar x| ≤ D := fun x ↦ le_ciSup hbdd_D x
  have hQ_diff : ∀ (x : X) (u : U), |Qbar (g x) u - Qstar u x| ≤ η + β * D := fun x u ↦ by
    have _ : IsMarkovKernel (T u) := hT_markov u
    have _ : IsProbabilityMeasure (ν (g x) u) := hν_prob (g x) u
    have hint_c : Integrable (fun y ↦ c y u) (ν (g x) u) :=
      (BoundedContinuousFunction.mkOfCompact ⟨fun y ↦ c y u, hc u⟩).integrable (ν (g x) u)
    have hint_V_outer : Integrable (fun y ↦ ∫ x', Vbar (g x') ∂(T u y)) (ν (g x) u) := by
      refine Integrable.of_bound
        (hVbar_meas.stronglyMeasurable.integral_kernel (κ := T u)).aestronglyMeasurable Mv
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs]
      exact abs_policyStepOp_le T hT_markov (fun _ ↦ u) hVbar_meas hVbar_bdd y
    have hQbar_eq : Qbar (g x) u =
        ∫ y, (c y u + β * ∫ x', Vbar (g x') ∂(T u y)) ∂(ν (g x) u) := by
      change quantizedQStar T hT_markov hg ν hν_prob c hβ₀ hβ₁ (g x) u = _
      rw [quantizedQStar_apply, quantizedCost_apply,
        sum_quantizedTransition_mul_eq_integral T hT_markov hg ν hν_prob (g x) u Vbar,
        ← integral_const_mul, ← integral_add hint_c (hint_V_outer.const_mul β)]
    have hQbar_sub : Qbar (g x) u - Qstar u x =
        ∫ y, ((Qstar u y - Qstar u x) +
          β * ∫ x', (Vbar (g x') - Jstar x') ∂(T u y)) ∂(ν (g x) u) := by
      rw [hQbar_eq]
      have hconst : Qstar u x = ∫ _, Qstar u x ∂(ν (g x) u) := by simp
      have hint_lhs : Integrable (fun y ↦ c y u + β * ∫ x', Vbar (g x') ∂(T u y)) (ν (g x) u) :=
        hint_c.add (hint_V_outer.const_mul β)
      conv_lhs => rw [hconst, ← integral_sub hint_lhs (integrable_const _)]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      have hint_V := integrable_of_measurable_bounded hVbar_meas hVbar_bdd (T u y)
      dsimp only
      rw [integral_sub hint_V (Jstar.integrable (T u y))]
      simp only [Qstar, mdpOptQBCF_apply]; ring
    have hint_integrand : Integrable (fun y ↦
        (Qstar u y - Qstar u x) + β * ∫ x', (Vbar (g x') - Jstar x') ∂(T u y)) (ν (g x) u) := by
      refine (((Qstar u).integrable _).sub (integrable_const _)).add (Integrable.const_mul ?_ β)
      refine Integrable.of_bound
        ((hVbar_meas.sub Jstar.continuous.measurable).stronglyMeasurable.integral_kernel
          (κ := T u)).aestronglyMeasurable D (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs]
      exact abs_policyStepOp_le T hT_markov (fun _ ↦ u)
        (hVbar_meas.sub Jstar.continuous.measurable) hD_ge y
    rw [hQbar_sub, ← Real.norm_eq_abs]
    calc
      ‖∫ y, ((Qstar u y - Qstar u x) +
          β * ∫ x', (Vbar (g x') - Jstar x') ∂(T u y)) ∂(ν (g x) u)‖
          ≤ ∫ y, ‖(Qstar u y - Qstar u x) +
              β * ∫ x', (Vbar (g x') - Jstar x') ∂(T u y)‖ ∂(ν (g x) u) :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _, (η + β * D) ∂(ν (g x) u) := by
        refine integral_mono_ae hint_integrand.norm (integrable_const _) ?_
        filter_upwards [hcell_ae (g x) u] with y hy
        have h1 : |Qstar u y - Qstar u x| ≤ η := hQ_osc y x u hy
        have h2 : |∫ x', (Vbar (g x') - Jstar x') ∂(T u y)| ≤ D :=
          abs_policyStepOp_le T hT_markov (fun _ ↦ u)
            (hVbar_meas.sub Jstar.continuous.measurable) hD_ge y
        have htri : ‖(Qstar u y - Qstar u x) + β * ∫ x', (Vbar (g x') - Jstar x') ∂(T u y)‖ ≤
            |Qstar u y - Qstar u x| + β * |∫ x', (Vbar (g x') - Jstar x') ∂(T u y)| := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hβ₀]
        exact htri.trans (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hβ₀))
      _ = η + β * D := by simp
  have hD_le : D ≤ η + β * D := ciSup_le fun x ↦ by
    have hVeq : Vbar (g x) = Finset.univ.inf' Finset.univ_nonempty (fun u ↦ Qbar (g x) u) :=
      quantizedVStar_eq_inf'_quantizedQStar T hT_markov hg ν hν_prob c hβ₀ hβ₁ (g x)
    have hJeq : Jstar x = Finset.univ.inf' Finset.univ_nonempty (fun u ↦ Qstar u x) :=
      mdpOptValueBCF_eq_inf'_mdpOptQBCF T hT_markov hT_wf c hc hβ₀ hβ₁ x
    rw [hVeq, hJeq]
    exact abs_inf'_sub_inf'_le Finset.univ Finset.univ_nonempty _ _ fun u _ ↦ hQ_diff x u
  have hD_final : D ≤ η / (1 - β) := (le_div_iff₀ h1β).mpr (by linarith)
  have hQ_final : ∀ (x : X) (u : U), |Qbar (g x) u - Qstar u x| ≤ η / (1 - β) := fun x u ↦ by
    have hcalc : η + β * (η / (1 - β)) = η / (1 - β) := by field_simp [h1β.ne']; ring
    exact (hQ_diff x u).trans ((add_le_add_right (mul_le_mul_of_nonneg_left hD_final hβ₀) η).trans
      hcalc.le)
  have hres : ∀ x : X, Qstar (γhat x) x - Jstar x ≤ 2 * (η / (1 - β)) := fun x ↦ by
    have h1 : Qstar (γhat x) x - Qbar (g x) (γhat x) ≤ η / (1 - β) := by
      have h := hQ_final x (γhat x)
      rw [abs_sub_comm] at h
      exact (le_abs_self _).trans h
    have h2 : Qbar (g x) (γhat x) = Vbar (g x) :=
      quantizedQStar_quantizedGreedyAction T hT_markov hg ν hν_prob c hβ₀ hβ₁ (g x)
    have h3 : Vbar (g x) - Jstar x ≤ η / (1 - β) := ((le_abs_self _).trans (hD_ge x)).trans hD_final
    linarith
  have hγ_meas := measurable_quantizedGreedyPolicy T hT_markov hg ν hν_prob c hβ₀ hβ₁
  have hge := mdpOptValueBCF_le_mdpPolicyValue T hT_markov hT_wf c hc hβ₀ hβ₁ hγ_meas x₀
  have hle := mdpPolicyValue_sub_mdpOptValueBCF_le T hT_markov hT_wf c hc hβ₀ hβ₁ hγ_meas hres x₀
  rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  exact (show (2 * (η / (1 - β))) / (1 - β) = 2 * η / (1 - β) ^ 2 by
    field_simp [h1β.ne']) ▸ hle

end MasterReduction

end

end Papers.arxiv_2311_00123
