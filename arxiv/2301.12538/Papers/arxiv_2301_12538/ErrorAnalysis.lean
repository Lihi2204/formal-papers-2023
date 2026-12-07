module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Moya, Amirhossein Mollaali,
   Guang Lin, and Meng Yue, "On Approximating the Dynamic Response of Synchronous
   Generators via Operator Learning: A Step Towards Building Deep Operator-based Power Grid
   Simulators", arXiv:2301.12538 (v2), https://arxiv.org/abs/2301.12538. Original paper
   copyright (c) 2023-2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Papers.arxiv_2301_12538.NonautonomousODE
public import Papers.arxiv_2301_12538.ResidualDeepONet

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.ODE.Gronwall

/-!
# Error Analysis for Residual Deep Operator Numerical Schemes

This module formalizes under standard Lean axioms the error analysis of the residual Deep
Operator Network (DeepONet) numerical scheme from Section 4.3 of Moya, Mollaali, Lin, and Yue
(*On Approximating the Dynamic Response of Synchronous Generators via Operator Learning: A Step
Towards Building Deep Operator-based Power Grid Simulators*, `arXiv:2301.12538v2`):

1. **Input-discretization error bound (`input_discretization_error_bound`)**: single-step Grönwall
   estimates (`step_input_error_le_sharp`, `step_input_error_le`, `localSolutionOp_input_error_le`)
   comparing exact and locally discretized input trajectories on `[0, h_n]`, maximum step input
   discretization error `maxStepInputError`, and geometric-sum error accumulation across an
   arbitrary non-uniform time partition `P` of `[0, T]`.
2. **Multi-output Cybenko universal approximation
   (`exists_singleHiddenLayer_sigmoid_vec_approx_compact`, `exists_residual_nn_approx_compact`)**:
   vector-valued single-hidden-layer `Real.sigmoid` network constructor `singleHiddenLayerVec`
   and Euclidean vector realization `evalEuclidVec`, uniform approximation of continuous vector
   local ODE flows (`continuous_localSolutionOp_param`), and uniform approximation of the residual
   operator `φ = G - G_approx` on compact domains.
3. **Local flow map representation and Lipschitz continuity (`localFlowMap`,
   `localSolutionOp_eq_flowMap`, `lipschitzWith_localFlowMap`)**: fixed-horizon flow map
   representation of the local solution operator on `[0, h]` and exponential state-Lipschitz
   bound `exp (L * h_n) ≤ exp (L * h)`.
4. **Residual scheme error bound (`residual_scheme_error_bound_sum`, `lemma_error_bound_II`)**:
   error propagation for recursive residual DeepONet time stepping, covering general `L_Φ ≥ 0`,
   the critical unit-Lipschitz case `L_Φ = 1`, approximate baseline solvers (`δ_approx`), and the
   closed-form geometric ratio `(1 - L_Φ ^ n) / (1 - L_Φ) * ε`.
5. **Cumulative error bound (`cumulative_error_bound`, `cumulative_error_bound_general`,
   `cumulative_error_bound_of_ode_lip`)**: end-to-end triangle-inequality decomposition combining
   input-discretization and neural-network residual approximation errors, together with a concrete
   non-degenerate linear-decay ODE witness.

## Main declarations

- **Input-discretization error**: `step_input_error_le_sharp`, `step_input_error_le`,
  `localSolutionOp_input_error_le`, `maxStepInputError`, `maxStepInputError_nonneg`,
  `le_maxStepInputError`, `input_discretization_error_bound`.
- **Multi-output Cybenko & residual approximation**: `singleHiddenLayerVec`, `evalEuclidVec`,
  `evalEuclidVec_singleHiddenLayerVec`, `exists_singleHiddenLayer_sigmoid_vec_approx_compact`,
  `continuous_localSolutionOp_param`, `exists_residual_nn_approx_compact`.
- **Local flow map & Lipschitz continuity**: `localFlowMap`, `localFlowMap_def`,
  `localSolutionOp_eq_flowMap`, `lipschitzWith_localFlowMap`, `norm_localFlowMap_sub_le`,
  `norm_localSolutionOp_sub_le`.
- **Residual scheme error**: `residual_scheme_error_bound_sum`,
  `residual_scheme_error_bound_sum_fin`, `residual_scheme_error_bound_at_one`,
  `residual_scheme_error_bound_with_solver`, `lemma_error_bound_II`.
- **Cumulative error & witness**: `cumulative_error_bound_general`, `cumulative_error_bound`,
  `cumulative_error_bound_of_ode_lip`, `cumulative_error_bound_deepONetScheme`,
  `exists_cumulative_error_witness`.

## Source correspondence

- Section 4.3 (*Error Bound for the residual DeepONet Numerical Scheme*):
  - First error bound: `step_input_error_le_sharp`, `step_input_error_le`, `maxStepInputError`,
    `input_discretization_error_bound`.
  - Multi-output neural network residual approximation: `singleHiddenLayerVec`, `evalEuclidVec`,
    `exists_singleHiddenLayer_sigmoid_vec_approx_compact`, `exists_residual_nn_approx_compact`.
  - Flow map representation: `localFlowMap`, `localSolutionOp_eq_flowMap`,
    `lipschitzWith_localFlowMap`.
  - Second error bound: `residual_scheme_error_bound_sum`, `residual_scheme_error_bound_at_one`,
    `residual_scheme_error_bound_with_solver`, `lemma_error_bound_II`.
  - Main cumulative error theorem: `cumulative_error_bound_general`, `cumulative_error_bound`,
    `cumulative_error_bound_of_ode_lip`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_12538

open scoped BigOperators Matrix

/-! ### Shared Algebraic and Affine-Recurrence Helpers -/

section Helpers

private lemma geom_sum_eq_one_sub {r : ℝ} (hr : r ≠ 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, r ^ j) = (1 - r ^ n) / (1 - r) := by
  rw [geom_sum_eq hr, ← neg_div_neg_eq (1 - r ^ n) (1 - r), neg_sub, neg_sub]

private lemma one_sub_div_one_sub_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≠ 1) (n : ℕ) :
    0 ≤ (1 - r ^ n) / (1 - r) := by
  rw [← geom_sum_eq_one_sub hr1 n]
  exact Finset.sum_nonneg fun j _ ↦ pow_nonneg hr0 j

private lemma affine_error_recurrence_nat {e : ℕ → ℝ} {r E : ℝ} (hr : 0 ≤ r)
    (he0 : e 0 ≤ 0) (hstep : ∀ n : ℕ, e (n + 1) ≤ r * e n + E) :
    ∀ n : ℕ, e n ≤ (∑ j ∈ Finset.range n, r ^ j) * E
  | 0 => by simpa using he0
  | n + 1 => by
    have ih := affine_error_recurrence_nat hr he0 hstep n
    have hmul : r * e n ≤ r * ((∑ j ∈ Finset.range n, r ^ j) * E) :=
      mul_le_mul_of_nonneg_left ih hr
    have h1 : e (n + 1) ≤ (1 + r * ∑ j ∈ Finset.range n, r ^ j) * E := by
      linarith [hstep n]
    have hsum : (∑ j ∈ Finset.range (n + 1), r ^ j) =
        1 + r * ∑ j ∈ Finset.range n, r ^ j := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      simp only [pow_succ']
      ring
    rwa [hsum]

private lemma affine_error_recurrence_fin {M : ℕ} {e : ℕ → ℝ} {r E : ℝ} (hr : 0 ≤ r)
    (he0 : e 0 ≤ 0) (hstep : ∀ n : ℕ, n < M → e (n + 1) ≤ r * e n + E) :
    ∀ k : ℕ, k ≤ M → e k ≤ (∑ j ∈ Finset.range k, r ^ j) * E
  | 0, _ => by simpa using he0
  | k + 1, hk => by
    have ih := affine_error_recurrence_fin hr he0 hstep k (Nat.le_of_succ_le hk)
    have hmul : r * e k ≤ r * ((∑ j ∈ Finset.range k, r ^ j) * E) :=
      mul_le_mul_of_nonneg_left ih hr
    have h1 : e (k + 1) ≤ (1 + r * ∑ j ∈ Finset.range k, r ^ j) * E := by
      linarith [hstep k hk]
    have hsum : (∑ j ∈ Finset.range (k + 1), r ^ j) =
        1 + r * ∑ j ∈ Finset.range k, r ^ j := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      simp only [pow_succ']
      ring
    rwa [hsum]

private lemma exp_sub_one_le_mul_exp {u : ℝ} :
    Real.exp u - 1 ≤ u * Real.exp u := by
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have h1 : 1 - u ≤ Real.exp (-u) := Real.one_sub_le_exp_neg u
  rw [Real.exp_neg] at h1
  have h2 : (1 - u) * Real.exp u ≤ (Real.exp u)⁻¹ * Real.exp u :=
    mul_le_mul_of_nonneg_right h1 hexp_pos.le
  rw [inv_mul_cancel₀ hexp_pos.ne'] at h2
  linarith

private lemma continuous_vectorField_of_lip {nx ny np : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (lam : EuclideanSpace ℝ (Fin np)) {Lx Ly : ℝ}
    (hLx : ∀ x₁ x₂ y, ‖f x₁ y lam - f x₂ y lam‖ ≤ Lx * ‖x₁ - x₂‖)
    (hLy : ∀ x y₁ y₂, ‖f x y₁ lam - f x y₂ lam‖ ≤ Ly * ‖y₁ - y₂‖) :
    Continuous (fun q : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) ↦
      f q.1 q.2 lam) := by
  rw [Metric.continuous_iff]
  intro q ε hε
  let M : ℝ := max Lx 0 + max Ly 0 + 1
  have hM : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM, fun q' hq' ↦ ?_⟩
  rw [dist_eq_norm] at hq' ⊢
  have hx : ‖q'.1 - q.1‖ ≤ ‖q' - q‖ := norm_fst_le (q' - q)
  have hy : ‖q'.2 - q.2‖ ≤ ‖q' - q‖ := norm_snd_le (q' - q)
  have htri : ‖f q'.1 q'.2 lam - f q.1 q.2 lam‖ ≤
      ‖f q'.1 q'.2 lam - f q.1 q'.2 lam‖ + ‖f q.1 q'.2 lam - f q.1 q.2 lam‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h1 : ‖f q'.1 q'.2 lam - f q.1 q'.2 lam‖ ≤ max Lx 0 * ‖q' - q‖ :=
    (hLx q'.1 q.1 q'.2).trans
      (mul_le_mul (le_max_left _ _) hx (norm_nonneg _) (le_max_right _ _))
  have h2 : ‖f q.1 q'.2 lam - f q.1 q.2 lam‖ ≤ max Ly 0 * ‖q' - q‖ :=
    (hLy q.1 q'.2 q.2).trans
      (mul_le_mul (le_max_left _ _) hy (norm_nonneg _) (le_max_right _ _))
  calc
    ‖f q'.1 q'.2 lam - f q.1 q.2 lam‖
    _ ≤ (max Lx 0 + max Ly 0) * ‖q' - q‖ := by linarith
    _ ≤ M * ‖q' - q‖ := by
      gcongr; simp [M]
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hq' hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

end Helpers

/-! ### 1. Input-Discretization Error Bound -/

section InputDiscretizationError

variable {nx ny np : ℕ}

/-- Sharp single-step Grönwall bound on `[0, hn]` comparing two solutions driven by exact and
approximated interacting-variable curves `yExact` and `yApprox` satisfying
`‖yExact s - yApprox s‖ ≤ κ` on `[0, hn]`:
`‖xExact hn - xApprox hn‖ ≤ ‖xExact 0 - xApprox 0‖ * exp (L * hn) + κ * (exp (L * hn) - 1)`. -/
theorem step_input_error_le_sharp
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {hn L κ : ℝ} (hhn : 0 ≤ hn) (hL : 0 < L)
    (lam : EuclideanSpace ℝ (Fin np))
    (yExact yApprox : ℝ → EuclideanSpace ℝ (Fin ny))
    (hy_bound : ∀ s ∈ Set.Icc 0 hn, ‖yExact s - yApprox s‖ ≤ κ)
    (hf_lip_x : ∀ x₁ x₂ y, ‖f x₁ y lam - f x₂ y lam‖ ≤ L * ‖x₁ - x₂‖)
    (hf_lip_y : ∀ x y₁ y₂, ‖f x y₁ lam - f x y₂ lam‖ ≤ L * ‖y₁ - y₂‖)
    {xExact xApprox : ℝ → EuclideanSpace ℝ (Fin nx)}
    (hxExact : ∀ s ∈ Set.Icc 0 hn,
      HasDerivWithinAt xExact (f (xExact s) (yExact s) lam) (Set.Icc 0 hn) s)
    (hxApprox : ∀ s ∈ Set.Icc 0 hn,
      HasDerivWithinAt xApprox (f (xApprox s) (yApprox s) lam) (Set.Icc 0 hn) s) :
    ‖xExact hn - xApprox hn‖ ≤
      ‖xExact 0 - xApprox 0‖ * Real.exp (L * hn) + κ * (Real.exp (L * hn) - 1) := by
  have hcont : ContinuousOn (fun s ↦ xExact s - xApprox s) (Set.Icc 0 hn) :=
    fun s hs ↦ (hxExact s hs).continuousWithinAt.sub (hxApprox s hs).continuousWithinAt
  have hderiv : ∀ s ∈ Set.Ico 0 hn,
      HasDerivWithinAt (fun t ↦ xExact t - xApprox t)
        (f (xExact s) (yExact s) lam - f (xApprox s) (yApprox s) lam) (Set.Ici s) s := by
    intro s hs
    have hnhds : Set.Icc 0 hn ∈ nhdsWithin s (Set.Ici s) :=
      mem_nhdsWithin.mpr ⟨Set.Iio hn, isOpen_Iio, hs.2,
        fun t ht ↦ ⟨hs.1.trans ht.2, ht.1.le⟩⟩
    exact ((hxExact s (Set.Ico_subset_Icc_self hs)).sub
      (hxApprox s (Set.Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin hnhds
  have hbound : ∀ s ∈ Set.Ico 0 hn,
      ‖f (xExact s) (yExact s) lam - f (xApprox s) (yApprox s) lam‖ ≤
        L * ‖xExact s - xApprox s‖ + L * κ := by
    intro s hs
    have htri : ‖f (xExact s) (yExact s) lam - f (xApprox s) (yApprox s) lam‖ ≤
        ‖f (xExact s) (yExact s) lam - f (xApprox s) (yExact s) lam‖ +
          ‖f (xApprox s) (yExact s) lam - f (xApprox s) (yApprox s) lam‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hx := hf_lip_x (xExact s) (xApprox s) (yExact s)
    have hy : ‖f (xApprox s) (yExact s) lam - f (xApprox s) (yApprox s) lam‖ ≤ L * κ :=
      (hf_lip_y (xApprox s) (yExact s) (yApprox s)).trans
        (mul_le_mul_of_nonneg_left (hy_bound s (Set.Ico_subset_Icc_self hs)) hL.le)
    linarith
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv le_rfl hbound hn
    ⟨hhn, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 hL.ne'] at hgr
  simpa only [sub_zero, mul_div_cancel_left₀ κ hL.ne'] using hgr

/-- Single-step Grönwall bound on `[0, hn]` in linear-in-step-size form:
`‖xExact hn - xApprox hn‖ ≤ ‖xExact 0 - xApprox 0‖ * exp (L * hn) + L * hn * κ * exp (L * hn)`. -/
theorem step_input_error_le
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {hn L κ : ℝ} (hhn : 0 ≤ hn) (hL : 0 < L) (hκ : 0 ≤ κ)
    (lam : EuclideanSpace ℝ (Fin np))
    (yExact yApprox : ℝ → EuclideanSpace ℝ (Fin ny))
    (hy_bound : ∀ s ∈ Set.Icc 0 hn, ‖yExact s - yApprox s‖ ≤ κ)
    (hf_lip_x : ∀ x₁ x₂ y, ‖f x₁ y lam - f x₂ y lam‖ ≤ L * ‖x₁ - x₂‖)
    (hf_lip_y : ∀ x y₁ y₂, ‖f x y₁ lam - f x y₂ lam‖ ≤ L * ‖y₁ - y₂‖)
    {xExact xApprox : ℝ → EuclideanSpace ℝ (Fin nx)}
    (hxExact : ∀ s ∈ Set.Icc 0 hn,
      HasDerivWithinAt xExact (f (xExact s) (yExact s) lam) (Set.Icc 0 hn) s)
    (hxApprox : ∀ s ∈ Set.Icc 0 hn,
      HasDerivWithinAt xApprox (f (xApprox s) (yApprox s) lam) (Set.Icc 0 hn) s) :
    ‖xExact hn - xApprox hn‖ ≤
      ‖xExact 0 - xApprox 0‖ * Real.exp (L * hn) + L * hn * κ * Real.exp (L * hn) := by
  have hsharp := step_input_error_le_sharp f hhn hL lam yExact yApprox hy_bound hf_lip_x hf_lip_y
    hxExact hxApprox
  have hexp : κ * (Real.exp (L * hn) - 1) ≤ L * hn * κ * Real.exp (L * hn) := by
    calc
      κ * (Real.exp (L * hn) - 1)
      _ ≤ κ * (L * hn * Real.exp (L * hn)) :=
        mul_le_mul_of_nonneg_left exp_sub_one_le_mul_exp hκ
      _ = L * hn * κ * Real.exp (L * hn) := by ring
  linarith

/-- Single-step input-discretization error bound for `localSolutionOp` on `[0, hn]`. -/
theorem localSolutionOp_input_error_le
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {hn L κ : ℝ} (hhn : 0 ≤ hn) (hL : 0 < L) (hκ : 0 ≤ κ)
    (z₁ z₂ : EuclideanSpace ℝ (Fin nx)) (lam : EuclideanSpace ℝ (Fin np))
    (yExact yApprox : ℝ → EuclideanSpace ℝ (Fin ny))
    (hyExact_cont : ContinuousOn yExact (Set.Icc 0 hn))
    (hyApprox_cont : ContinuousOn yApprox (Set.Icc 0 hn))
    (hy_bound : ∀ s ∈ Set.Icc 0 hn, ‖yExact s - yApprox s‖ ≤ κ)
    (hf_lip_x : ∀ x₁ x₂ y, ‖f x₁ y lam - f x₂ y lam‖ ≤ L * ‖x₁ - x₂‖)
    (hf_lip_y : ∀ x y₁ y₂, ‖f x y₁ lam - f x y₂ lam‖ ≤ L * ‖y₁ - y₂‖) :
    ‖localSolutionOp f hn z₁ yExact lam hn - localSolutionOp f hn z₂ yApprox lam hn‖ ≤
      ‖z₁ - z₂‖ * Real.exp (L * hn) + L * hn * κ * Real.exp (L * hn) := by
  have hf_joint := continuous_vectorField_of_lip f lam hf_lip_x hf_lip_y
  have hcont₁ : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (yExact p.1) lam)
      (Set.Icc 0 hn ×ˢ Set.univ) :=
    hf_joint.continuousOn.comp
      ((continuousOn_snd : ContinuousOn Prod.snd (Set.Icc 0 hn ×ˢ Set.univ)).prodMk
        (hyExact_cont.comp continuousOn_fst fun _ hp ↦ hp.1))
      fun _ _ ↦ Set.mem_univ _
  have hcont₂ : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (yApprox p.1) lam)
      (Set.Icc 0 hn ×ˢ Set.univ) :=
    hf_joint.continuousOn.comp
      ((continuousOn_snd : ContinuousOn Prod.snd (Set.Icc 0 hn ×ˢ Set.univ)).prodMk
        (hyApprox_cont.comp continuousOn_fst fun _ hp ↦ hp.1))
      fun _ _ ↦ Set.mem_univ _
  have hstep := step_input_error_le f hhn hL hκ lam yExact yApprox hy_bound hf_lip_x hf_lip_y
    (fun _ hs ↦ hasDerivWithinAt_localSolutionOp f hhn z₁ yExact lam hcont₁
      (fun _ _ w₁ w₂ ↦ hf_lip_x w₁ w₂ _) hs)
    (fun _ hs ↦ hasDerivWithinAt_localSolutionOp f hhn z₂ yApprox lam hcont₂
      (fun _ _ w₁ w₂ ↦ hf_lip_x w₁ w₂ _) hs)
  rwa [localSolutionOp_zero f hn hhn z₁ yExact lam,
    localSolutionOp_zero f hn hhn z₂ yApprox lam] at hstep

/-- Maximum per-step input discretization error across a time partition `P`:
`\mathcal{E} := \max_n \{L h_n \kappa_n \exp (L h_n)\}`. -/
@[expose] noncomputable def maxStepInputError {T h : ℝ} (P : TimePartition T h) (L : ℝ)
    (κ : Fin P.numSteps → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, P.numSteps_pos⟩⟩)
    (fun n : Fin P.numSteps ↦ L * P.stepSize n * κ n * Real.exp (L * P.stepSize n))

/-- Definitional expansion of `maxStepInputError`. -/
lemma maxStepInputError_def {T h : ℝ} (P : TimePartition T h) (L : ℝ)
    (κ : Fin P.numSteps → ℝ) :
    maxStepInputError P L κ =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, P.numSteps_pos⟩⟩)
        (fun n : Fin P.numSteps ↦ L * P.stepSize n * κ n * Real.exp (L * P.stepSize n)) := rfl

/-- Every step's input discretization contribution `L h_n \kappa_n \exp (L h_n)` is bounded above
by `maxStepInputError P L κ`. -/
theorem le_maxStepInputError {T h : ℝ} (P : TimePartition T h) (L : ℝ)
    (κ : Fin P.numSteps → ℝ) (n : Fin P.numSteps) :
    L * P.stepSize n * κ n * Real.exp (L * P.stepSize n) ≤ maxStepInputError P L κ :=
  Finset.le_sup' (fun m : Fin P.numSteps ↦ L * P.stepSize m * κ m * Real.exp (L * P.stepSize m))
    (Finset.mem_univ n)

/-- When `0 ≤ L` and `0 ≤ κ n` for all `n`, `maxStepInputError P L κ` is nonnegative. -/
theorem maxStepInputError_nonneg {T h : ℝ} (P : TimePartition T h) {L : ℝ} (hL : 0 ≤ L)
    (κ : Fin P.numSteps → ℝ) (hκ : ∀ n : Fin P.numSteps, 0 ≤ κ n) :
    0 ≤ maxStepInputError P L κ := by
  let n₀ : Fin P.numSteps := ⟨0, P.numSteps_pos⟩
  have hterm : 0 ≤ L * P.stepSize n₀ * κ n₀ * Real.exp (L * P.stepSize n₀) :=
    mul_nonneg (mul_nonneg (mul_nonneg hL (P.stepSize_nonneg n₀)) (hκ n₀))
      (Real.exp_pos _).le
  exact hterm.trans (le_maxStepInputError P L κ n₀)

/-- Input-discretization error bound across an arbitrary time partition `P`: if `xTilde` advances
recursively via local input curves `yLocal n` satisfying
`‖y (t_n + s) - yLocal n s‖ ≤ κ n` on `[0, h_n]`, then for every partition node `t_k`,
`‖solutionOp f T x₀ y lam (P.node k) - xTilde k‖ ≤`
`(1 - r ^ k.val) / (1 - r) * maxStepInputError P L κ` where `r = exp (L * h)`. -/
theorem input_discretization_error_bound
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {T h L : ℝ} (P : TimePartition T h) (hL : 0 < L)
    (x₀ : EuclideanSpace ℝ (Fin nx)) (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np))
    (hy_cont : ContinuousOn y (Set.Icc 0 T))
    (hf_lip_x : ∀ x₁ x₂ y', ‖f x₁ y' lam - f x₂ y' lam‖ ≤ L * ‖x₁ - x₂‖)
    (hf_lip_y : ∀ x y₁ y₂, ‖f x y₁ lam - f x y₂ lam‖ ≤ L * ‖y₁ - y₂‖)
    (yLocal : Fin P.numSteps → ℝ → EuclideanSpace ℝ (Fin ny))
    (hyLocal_cont : ∀ n : Fin P.numSteps, ContinuousOn (yLocal n) (Set.Icc 0 (P.stepSize n)))
    (κ : Fin P.numSteps → ℝ) (hκ_nonneg : ∀ n : Fin P.numSteps, 0 ≤ κ n)
    (hy_approx : ∀ n : Fin P.numSteps, ∀ s ∈ Set.Icc 0 (P.stepSize n),
      ‖y (P.node n.castSucc + s) - yLocal n s‖ ≤ κ n)
    (xTilde : Fin (P.numSteps + 1) → EuclideanSpace ℝ (Fin nx))
    (hxTilde₀ : xTilde 0 = x₀)
    (hxTilde_step : ∀ n : Fin P.numSteps,
      xTilde n.succ =
        localSolutionOp f (P.stepSize n) (xTilde n.castSucc) (yLocal n) lam (P.stepSize n))
    (k : Fin (P.numSteps + 1)) :
    ‖solutionOp f T x₀ y lam (P.node k) - xTilde k‖ ≤
      (1 - Real.exp (L * h) ^ k.val) / (1 - Real.exp (L * h)) * maxStepInputError P L κ := by
  let r := Real.exp (L * h)
  have hr_gt_one : 1 < r := Real.one_lt_exp_iff.mpr (mul_pos hL P.h_pos)
  have hr_ne_one : r ≠ 1 := hr_gt_one.ne'
  have hr_nonneg : 0 ≤ r := (Real.exp_pos _).le
  let e : ℕ → ℝ := fun j ↦
    if hj : j < P.numSteps + 1 then
      ‖solutionOp f T x₀ y lam (P.node ⟨j, hj⟩) - xTilde ⟨j, hj⟩‖
    else
      0
  have he0 : e 0 ≤ 0 := by
    have h0 : (⟨0, Nat.succ_pos P.numSteps⟩ : Fin (P.numSteps + 1)) = 0 := rfl
    simp only [e, Nat.succ_pos, ↓reduceDIte, h0, P.node_zero, hxTilde₀,
      solutionOp_zero f T P.T_pos.le x₀ y lam, sub_self, norm_zero, le_rfl]
  have hf_joint := continuous_vectorField_of_lip f lam hf_lip_x hf_lip_y
  have hf_cont_global : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (y p.1) lam)
      (Set.Icc 0 T ×ˢ Set.univ) :=
    hf_joint.continuousOn.comp
      ((continuousOn_snd : ContinuousOn Prod.snd (Set.Icc 0 T ×ˢ Set.univ)).prodMk
        (hy_cont.comp continuousOn_fst fun _ hp ↦ hp.1))
      fun _ _ ↦ Set.mem_univ _
  have hstep : ∀ n : ℕ, n < P.numSteps →
      e (n + 1) ≤ r * e n + maxStepInputError P L κ := by
    intro n hn
    let idx : Fin P.numSteps := ⟨n, hn⟩
    have hn_lt : n < P.numSteps + 1 := Nat.lt_succ_of_lt hn
    have hn1_lt : n + 1 < P.numSteps + 1 := Nat.succ_lt_succ hn
    have hidx_cast : (⟨n, hn_lt⟩ : Fin (P.numSteps + 1)) = idx.castSucc := rfl
    have hidx_succ : (⟨n + 1, hn1_lt⟩ : Fin (P.numSteps + 1)) = idx.succ := rfl
    have hen : e n =
        ‖solutionOp f T x₀ y lam (P.node idx.castSucc) - xTilde idx.castSucc‖ := by
      simp only [e, hn_lt, ↓reduceDIte, hidx_cast]
    have hen1 : e (n + 1) =
        ‖solutionOp f T x₀ y lam (P.node idx.succ) - xTilde idx.succ‖ := by
      simp only [e, hn1_lt, ↓reduceDIte, hidx_succ]
    rw [hen, hen1, hxTilde_step idx]
    have hsub := solutionOp_subinterval_eq f P idx x₀ y lam hf_cont_global
      (fun _ _ w₁ w₂ ↦ hf_lip_x w₁ w₂ _) ⟨P.stepSize_nonneg idx, le_rfl⟩
    have hnode_eq : P.node idx.castSucc + P.stepSize idx = P.node idx.succ := by
      rw [P.stepSize_def, add_sub_cancel]
    rw [hnode_eq, ← localSolutionOp_def] at hsub
    rw [hsub]
    have hy_shift_cont : ContinuousOn (fun s ↦ y (P.node idx.castSucc + s))
        (Set.Icc 0 (P.stepSize idx)) := by
      refine hy_cont.comp (continuous_const.add continuous_id).continuousOn fun s hs ↦ ?_
      refine ⟨add_nonneg (P.node_mem_Icc idx.castSucc).1 hs.1, ?_⟩
      have hs' := hs.2
      rw [P.stepSize_def] at hs'
      linarith [(P.node_mem_Icc idx.succ).2]
    have hloc := localSolutionOp_input_error_le f (P.stepSize_nonneg idx) hL (hκ_nonneg idx)
      (solutionOp f T x₀ y lam (P.node idx.castSucc)) (xTilde idx.castSucc) lam
      (fun s ↦ y (P.node idx.castSucc + s)) (yLocal idx)
      hy_shift_cont (hyLocal_cont idx) (hy_approx idx) hf_lip_x hf_lip_y
    have hexp_le : Real.exp (L * P.stepSize idx) ≤ r :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (P.stepSize_le_h idx) hL.le)
    have hmul_le : ‖solutionOp f T x₀ y lam (P.node idx.castSucc) - xTilde idx.castSucc‖ *
        Real.exp (L * P.stepSize idx) ≤
        r * ‖solutionOp f T x₀ y lam (P.node idx.castSucc) - xTilde idx.castSucc‖ := by
      rw [mul_comm r]
      exact mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
    linarith [le_maxStepInputError P L κ idx]
  have hrec := affine_error_recurrence_fin hr_nonneg he0 hstep k.val (Nat.lt_succ_iff.mp k.isLt)
  have hek : e k.val = ‖solutionOp f T x₀ y lam (P.node k) - xTilde k‖ := by
    simp only [e, k.isLt, ↓reduceDIte, Fin.eta]
  rwa [hek, geom_sum_eq_one_sub hr_ne_one k.val] at hrec

end InputDiscretizationError

/-! ### 2. Multi-Output Cybenko Universal Approximation -/

section MultiOutputUniversalApprox

/-- Canonical single-hidden-layer multi-output feedforward neural network (`ℝ^d → ℝ^N → ℝ^m`)
with hidden weight matrix `W₁ ∈ ℝ^{N × d}`, hidden bias vector `b₁ ∈ ℝ^N`, readout weight matrix
`W₂ ∈ ℝ^{m × N}`, and readout bias vector `b₂ ∈ ℝ^m`. -/
@[expose] def singleHiddenLayerVec {d N m : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ : Fin N → ℝ)
    (W₂ : Matrix (Fin m) (Fin N) ℝ) (b₂ : Fin m → ℝ) : NeuralNetwork.ANN :=
  ⟨d, m, NeuralNetwork.ANNChain.cons ⟨W₁, b₁⟩ (NeuralNetwork.ANNChain.single ⟨W₂, b₂⟩)⟩

/-- Definitional expansion of `singleHiddenLayerVec`. -/
lemma singleHiddenLayerVec_def {d N m : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ : Fin N → ℝ)
    (W₂ : Matrix (Fin m) (Fin N) ℝ) (b₂ : Fin m → ℝ) :
    singleHiddenLayerVec W₁ b₁ W₂ b₂ =
      ⟨d, m, NeuralNetwork.ANNChain.cons ⟨W₁, b₁⟩
        (NeuralNetwork.ANNChain.single ⟨W₂, b₂⟩)⟩ := rfl

@[simp, grind =]
lemma inDim_singleHiddenLayerVec {d N m : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ : Fin N → ℝ)
    (W₂ : Matrix (Fin m) (Fin N) ℝ) (b₂ : Fin m → ℝ) :
    (singleHiddenLayerVec W₁ b₁ W₂ b₂).inDim = d := rfl

@[simp, grind =]
lemma outDim_singleHiddenLayerVec {d N m : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ : Fin N → ℝ)
    (W₂ : Matrix (Fin m) (Fin N) ℝ) (b₂ : Fin m → ℝ) :
    (singleHiddenLayerVec W₁ b₁ W₂ b₂).outDim = m := rfl

/-- Vector realization `EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)` of a general
feedforward network `Φ` with `Φ.inDim = d` and `Φ.outDim = m`. -/
@[expose] def evalEuclidVec (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) {d m : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = m)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (Φ.realizeAt a hin hout x.ofLp)

/-- Definitional expansion of `evalEuclidVec`. -/
lemma evalEuclidVec_def (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) {d m : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = m)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalEuclidVec Φ a hin hout x = WithLp.toLp 2 (Φ.realizeAt a hin hout x.ofLp) := rfl

/-- Coordinatewise evaluation of `evalEuclidVec` at output index `i : Fin m`. -/
@[simp, grind =]
lemma evalEuclidVec_apply (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) {d m : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = m)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    evalEuclidVec Φ a hin hout x i = Φ.realizeAt a hin hout x.ofLp i := rfl

/-- Explicit matrix-vector evaluation formula for `singleHiddenLayerVec`:
`(singleHiddenLayerVec W₁ b₁ W₂ b₂).evalEuclidVec a rfl rfl x i =`
`∑ k : Fin N, W₂ i k * a ((W₁ *ᵥ x.ofLp) k + b₁ k) + b₂ i`. -/
@[simp, grind =]
theorem evalEuclidVec_singleHiddenLayerVec {d N m : ℕ}
    (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ : Fin N → ℝ)
    (W₂ : Matrix (Fin m) (Fin N) ℝ) (b₂ : Fin m → ℝ)
    (a : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    evalEuclidVec (d := d) (m := m) (singleHiddenLayerVec W₁ b₁ W₂ b₂) a rfl rfl x i =
      ∑ k : Fin N, W₂ i k * a ((W₁.mulVec x.ofLp) k + b₁ k) + b₂ i := by
  simp only [evalEuclidVec_apply, singleHiddenLayerVec_def, NeuralNetwork.ANN.realizeAt_rfl,
    NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cons,
    NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply,
    Matrix.mulVec, dotProduct, NeuralNetwork.multidimAct_apply]

/-- **Multi-Output Cybenko Universal Approximation Theorem**: on every compact subset
`K ⊆ EuclideanSpace ℝ (Fin d)`, every continuous map
`g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)` on `K` can be uniformly approximated
within any `ε > 0` in Euclidean norm by a `Real.sigmoid`-activated canonical single-hidden-layer
network `singleHiddenLayerVec W₁ b₁ W₂ b₂`. -/
theorem exists_singleHiddenLayer_sigmoid_vec_approx_compact {d m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} {ε : ℝ}
    (hK : IsCompact K) (hg : ContinuousOn g K) (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ : Fin N → ℝ)
      (W₂ : Matrix (Fin m) (Fin N) ℝ) (b₂ : Fin m → ℝ),
      ∀ x ∈ K,
        ‖evalEuclidVec (d := d) (m := m)
          (singleHiddenLayerVec W₁ b₁ W₂ b₂) Real.sigmoid rfl rfl x - g x‖ < ε := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨0, 0, 0, 0, 0, fun x _ ↦ ?_⟩
    have hzero : evalEuclidVec (d := d) (m := 0)
        (singleHiddenLayerVec (0 : Matrix (Fin 0) (Fin d) ℝ) 0 0 0)
        Real.sigmoid rfl rfl x - g x = 0 := by
      ext i
      exact Fin.elim0 i
    rw [hzero, norm_zero]
    exact hε
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let δ : ℝ := ε / ((m : ℝ) + 1)
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    have hcoord_approx : ∀ i : Fin m,
        ∃ (Nᵢ : ℕ) (W₁ᵢ : Matrix (Fin Nᵢ) (Fin d) ℝ) (b₁ᵢ w₂ᵢ : Fin Nᵢ → ℝ) (b₂ᵢ : ℝ),
          ∀ x ∈ K,
            |(NeuralNetwork.ANN.singleHiddenLayer W₁ᵢ b₁ᵢ w₂ᵢ b₂ᵢ).realizeEuclidScalar
              Real.sigmoid rfl rfl x - g x i| < δ := by
      intro i
      have hgi : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦ g x i) K :=
        (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).continuousOn.comp hg
          fun _ hx ↦ Set.mem_univ _
      exact NeuralNetwork.exists_singleHiddenLayer_sigmoid_approx_compact hK hgi hδ_pos
    choose Nᵢ W₁ᵢ b₁ᵢ w₂ᵢ b₂ᵢ happrox using hcoord_approx
    let N : ℕ := ∑ i : Fin m, Nᵢ i
    let W₁ : Matrix (Fin N) (Fin d) ℝ := Matrix.of fun idx j ↦
      W₁ᵢ (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2 j
    let b₁ : Fin N → ℝ := fun idx ↦
      b₁ᵢ (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2
    let W₂ : Matrix (Fin m) (Fin N) ℝ := Matrix.of fun i idx ↦
      if h : (finSigmaFinEquiv.symm idx).1 = i then
        w₂ᵢ i ((finSigmaFinEquiv.symm idx).2.cast (congrArg Nᵢ h))
      else
        0
    refine ⟨N, W₁, b₁, W₂, b₂ᵢ, fun x hx ↦ ?_⟩
    have heval_coord : ∀ i : Fin m,
        evalEuclidVec (d := d) (m := m)
          (singleHiddenLayerVec W₁ b₁ W₂ b₂ᵢ) Real.sigmoid rfl rfl x i =
          (NeuralNetwork.ANN.singleHiddenLayer (W₁ᵢ i) (b₁ᵢ i) (w₂ᵢ i)
            (b₂ᵢ i)).realizeEuclidScalar Real.sigmoid rfl rfl x := by
      intro i
      rw [evalEuclidVec_singleHiddenLayerVec,
        NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayer]
      congr 1
      rw [← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]
      have hterm : ∀ i' : Fin m,
          (∑ k : Fin (Nᵢ i'), W₂ i (finSigmaFinEquiv ⟨i', k⟩) *
            Real.sigmoid ((W₁.mulVec x.ofLp) (finSigmaFinEquiv ⟨i', k⟩) +
              b₁ (finSigmaFinEquiv ⟨i', k⟩))) =
          if i' = i then
            ∑ k : Fin (Nᵢ i), w₂ᵢ i k *
              Real.sigmoid (((W₁ᵢ i).mulVec x.ofLp) k + b₁ᵢ i k)
          else 0 := by
        intro i'
        by_cases hi : i' = i
        · subst hi
          simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hW2 : W₂ i' (finSigmaFinEquiv ⟨i', k⟩) = w₂ᵢ i' k := by
            dsimp only [W₂, Matrix.of_apply]
            rw [Equiv.symm_apply_apply]
            simp
          have hb1 : b₁ (finSigmaFinEquiv ⟨i', k⟩) = b₁ᵢ i' k := by
            dsimp only [b₁]
            rw [Equiv.symm_apply_apply]
          have hW1 : (W₁.mulVec x.ofLp) (finSigmaFinEquiv ⟨i', k⟩) =
              ((W₁ᵢ i').mulVec x.ofLp) k := by
            simp only [W₁, Matrix.mulVec, dotProduct, Matrix.of_apply]
            rw [Equiv.symm_apply_apply]
          rw [hW2, hb1, hW1]
        · simp only [hi, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hW2 : W₂ i (finSigmaFinEquiv ⟨i', k⟩) = 0 := by
            dsimp only [W₂, Matrix.of_apply]
            rw [Equiv.symm_apply_apply]
            simp [hi]
          rw [hW2, zero_mul]
      simp_rw [hterm]
      simp
    have hsq_bound : ‖evalEuclidVec (d := d) (m := m)
        (singleHiddenLayerVec W₁ b₁ W₂ b₂ᵢ) Real.sigmoid rfl rfl x - g x‖ ^ 2 ≤
        (m : ℝ) * δ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc
        ∑ i : Fin m, (evalEuclidVec (d := d) (m := m)
            (singleHiddenLayerVec W₁ b₁ W₂ b₂ᵢ) Real.sigmoid rfl rfl x i - g x i) ^ 2
        _ = ∑ i : Fin m, ((NeuralNetwork.ANN.singleHiddenLayer (W₁ᵢ i) (b₁ᵢ i) (w₂ᵢ i)
            (b₂ᵢ i)).realizeEuclidScalar Real.sigmoid rfl rfl x - g x i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [heval_coord i]
        _ ≤ ∑ _i : Fin m, δ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have habs := (happrox i x hx).le
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = (m : ℝ) * δ ^ 2 := by simp
    have hlt_sq : (m : ℝ) * δ ^ 2 < ε ^ 2 := by
      have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hm1 : (m : ℝ) < ((m : ℝ) + 1) ^ 2 := by nlinarith
      have hdiv_pos : 0 < ε ^ 2 / ((m : ℝ) + 1) ^ 2 := by positivity
      have hδ_sq : δ ^ 2 = ε ^ 2 / ((m : ℝ) + 1) ^ 2 := by
        dsimp [δ]; rw [div_pow]
      calc
        (m : ℝ) * δ ^ 2 = (m : ℝ) * (ε ^ 2 / ((m : ℝ) + 1) ^ 2) := by rw [hδ_sq]
        _ < ((m : ℝ) + 1) ^ 2 * (ε ^ 2 / ((m : ℝ) + 1) ^ 2) :=
          mul_lt_mul_of_pos_right hm1 hdiv_pos
        _ = ε ^ 2 := by
          have hne : ((m : ℝ) + 1) ^ 2 ≠ 0 := by positivity
          field_simp [hne]
    nlinarith [norm_nonneg (evalEuclidVec (d := d) (m := m)
      (singleHiddenLayerVec W₁ b₁ W₂ b₂ᵢ) Real.sigmoid rfl rfl x - g x)]

/-- Split a concatenated branch input vector `v ∈ ℝ^{n_x + m n_y + n_p}` into its state,
flattened sensor-observation, and generator-parameter components. -/
@[expose] def splitBranchVec {nx m ny np : ℕ}
    (v : EuclideanSpace ℝ (Fin (nx + m * ny + np))) :
    EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin (m * ny)) ×
      EuclideanSpace ℝ (Fin np) :=
  (WithLp.toLp 2 fun i ↦ v (Fin.castAdd np (Fin.castAdd (m * ny) i)),
   WithLp.toLp 2 fun i ↦ v (Fin.castAdd np (Fin.natAdd nx i)),
   WithLp.toLp 2 fun i ↦ v (Fin.natAdd (nx + m * ny) i))

private lemma continuous_splitBranchVec {nx m ny np : ℕ} :
    Continuous (splitBranchVec (nx := nx) (m := m) (ny := ny) (np := np)) := by
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (PiLp.continuous_apply 2 _ _).comp continuous_id)
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (PiLp.continuous_apply 2 _ _).comp continuous_id)
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (PiLp.continuous_apply 2 _ _).comp continuous_id)

/-- Joint continuity of `(z, yFlat, lam) ↦ localSolutionOp f hn z (reconstructY yFlat) lam hn`
whenever `f` is jointly continuous and uniformly state-Lipschitz and `reconstructY` is jointly
continuous. -/
theorem continuous_localSolutionOp_param {nx ny m np : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {hn L : ℝ} (hhn : 0 ≤ hn) (hL : 0 ≤ L)
    (hf_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) ×
        EuclideanSpace ℝ (Fin np) ↦ f q.1 q.2.1 q.2.2))
    (hf_lip_x : ∀ x₁ x₂ y lam, ‖f x₁ y lam - f x₂ y lam‖ ≤ L * ‖x₁ - x₂‖)
    (reconstructY : EuclideanSpace ℝ (Fin (m * ny)) → ℝ → EuclideanSpace ℝ (Fin ny))
    (hrec_cont : Continuous (Function.uncurry reconstructY)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin (m * ny)) ×
        EuclideanSpace ℝ (Fin np) ↦
      localSolutionOp f hn p.1 (reconstructY p.2.1) p.2.2 hn) := by
  rw [Metric.continuous_iff]
  intro p₀ ε hε
  let z₀ := p₀.1
  let y₀ := p₀.2.1
  let lam₀ := p₀.2.2
  have hF0_cont : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f q.2 (reconstructY y₀ q.1) lam₀)
      (Set.Icc 0 hn ×ˢ Set.univ) :=
    (hf_cont.comp (continuous_snd.prodMk
      ((hrec_cont.comp (continuous_const.prodMk continuous_fst)).prodMk
        continuous_const))).continuousOn
  let γ₀ : ℝ → EuclideanSpace ℝ (Fin nx) :=
    localSolutionOp f hn z₀ (reconstructY y₀) lam₀
  have hγ₀_cont : ContinuousOn γ₀ (Set.Icc 0 hn) :=
    continuousOn_localSolutionOp f hhn z₀ (reconstructY y₀) lam₀ hF0_cont
      (fun _ _ w₁ w₂ ↦ hf_lip_x w₁ w₂ _ _)
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.image_of_continuousOn hγ₀_cont).isBounded.subset_closedBall 0
  have hγ₀_bound : ∀ s ∈ Set.Icc 0 hn, ‖γ₀ s‖ ≤ B₀ := fun s hs ↦ by
    have hmem := hB₀ ⟨s, hs, rfl⟩
    rwa [Metric.mem_closedBall, dist_zero_right] at hmem
  let Kdom : Set (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin (m * ny)) ×
      EuclideanSpace ℝ (Fin np)) :=
    Metric.closedBall p₀ 1
  let Kstate : Set (EuclideanSpace ℝ (Fin nx)) :=
    Metric.closedBall 0 ((1 + hn * Real.exp (L * hn)) * Real.exp (L * hn) + B₀)
  let Kprod := Kdom ×ˢ (Kstate ×ˢ Set.Icc (0 : ℝ) hn)
  have hKprod_compact : IsCompact Kprod :=
    (isCompact_closedBall p₀ 1).prod ((isCompact_closedBall _ _).prod isCompact_Icc)
  let G : (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin (m * ny)) ×
      EuclideanSpace ℝ (Fin np)) × EuclideanSpace ℝ (Fin nx) × ℝ →
      EuclideanSpace ℝ (Fin nx) :=
    fun q ↦ f q.2.1 (reconstructY q.1.2.1 q.2.2) q.1.2.2
  have hG_cont : Continuous G :=
    hf_cont.comp (continuous_fst.comp continuous_snd |>.prodMk
      ((hrec_cont.comp ((continuous_fst.comp continuous_snd).comp continuous_fst |>.prodMk
        (continuous_snd.comp continuous_snd))).prodMk
        ((continuous_snd.comp continuous_snd).comp continuous_fst)))
  let weight : ℝ := (1 + hn * Real.exp (L * hn)) * Real.exp (L * hn)
  have hweight_pos : 0 < weight := by positivity
  let η : ℝ := ε / (2 * weight)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hKprod_compact.uniformContinuousOn_of_continuous hG_cont.continuousOn) η hη_pos
  let δ' : ℝ := min 1 (min δ (ε / (2 * Real.exp (L * hn))))
  have hδ'_pos : 0 < δ' := lt_min zero_lt_one (lt_min hδ_pos (div_pos hε (by positivity)))
  refine ⟨δ', hδ'_pos, fun p hp ↦ ?_⟩
  have hp_ball1 : p ∈ Kdom := (Metric.mem_closedBall.mpr (hp.trans_le (min_le_left _ _)).le)
  have hp₀_ball1 : p₀ ∈ Kdom := Metric.mem_closedBall_self zero_le_one
  have hp_lt_δ : dist p p₀ < δ := hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hp_lt_eps : dist p p₀ < ε / (2 * Real.exp (L * hn)) :=
    hp.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let γ : ℝ → EuclideanSpace ℝ (Fin nx) :=
    localSolutionOp f hn p.1 (reconstructY p.2.1) p.2.2
  have hF_cont : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f q.2 (reconstructY p.2.1 q.1) p.2.2)
      (Set.Icc 0 hn ×ˢ Set.univ) :=
    (hf_cont.comp (continuous_snd.prodMk
      ((hrec_cont.comp (continuous_const.prodMk continuous_fst)).prodMk
        continuous_const))).continuousOn
  have hγ_cont : ContinuousOn γ (Set.Icc 0 hn) :=
    continuousOn_localSolutionOp f hhn p.1 (reconstructY p.2.1) p.2.2 hF_cont
      (fun _ _ w₁ w₂ ↦ hf_lip_x w₁ w₂ _ _)
  have hdiff_cont : ContinuousOn (fun s ↦ γ s - γ₀ s) (Set.Icc 0 hn) := hγ_cont.sub hγ₀_cont
  have hdiff_deriv : ∀ s ∈ Set.Ico 0 hn,
      HasDerivWithinAt (fun t ↦ γ t - γ₀ t)
        (f (γ s) (reconstructY p.2.1 s) p.2.2 - f (γ₀ s) (reconstructY y₀ s) lam₀)
        (Set.Ici s) s := by
    intro s hs
    have hnhds : Set.Icc 0 hn ∈ nhdsWithin s (Set.Ici s) :=
      mem_nhdsWithin.mpr ⟨Set.Iio hn, isOpen_Iio, hs.2,
        fun t ht ↦ ⟨hs.1.trans ht.2, ht.1.le⟩⟩
    have hd1 := hasDerivWithinAt_localSolutionOp f hhn p.1 (reconstructY p.2.1) p.2.2
      hF_cont (fun _ _ w₁ w₂ ↦ hf_lip_x w₁ w₂ _ _) (Set.Ico_subset_Icc_self hs)
    have hd0 := hasDerivWithinAt_localSolutionOp f hhn z₀ (reconstructY y₀) lam₀
      hF0_cont (fun _ _ w₁ w₂ ↦ hf_lip_x w₁ w₂ _ _) (Set.Ico_subset_Icc_self hs)
    exact (hd1.sub hd0).mono_of_mem_nhdsWithin hnhds
  have hpert_γ₀ : ∀ s ∈ Set.Icc 0 hn,
      ‖f (γ₀ s) (reconstructY p.2.1 s) p.2.2 - f (γ₀ s) (reconstructY y₀ s) lam₀‖ < η := by
    intro s hs
    have hγ₀_mem : γ₀ s ∈ Kstate := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hγ₀_bound s hs).trans (by linarith)
    have hq_mem : (p, γ₀ s, s) ∈ Kprod := ⟨hp_ball1, hγ₀_mem, hs⟩
    have hq₀_mem : (p₀, γ₀ s, s) ∈ Kprod := ⟨hp₀_ball1, hγ₀_mem, hs⟩
    have hdist_q : dist (p, γ₀ s, s) (p₀, γ₀ s, s) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hp_lt_δ
    simpa only [G, dist_eq_norm] using huc (p, γ₀ s, s) hq_mem (p₀, γ₀ s, s) hq₀_mem hdist_q
  have hbound : ∀ s ∈ Set.Ico 0 hn,
      ‖f (γ s) (reconstructY p.2.1 s) p.2.2 - f (γ₀ s) (reconstructY y₀ s) lam₀‖ ≤
        L * ‖γ s - γ₀ s‖ + η := by
    intro s hs
    have htri : ‖f (γ s) (reconstructY p.2.1 s) p.2.2 - f (γ₀ s) (reconstructY y₀ s) lam₀‖ ≤
        ‖f (γ s) (reconstructY p.2.1 s) p.2.2 - f (γ₀ s) (reconstructY p.2.1 s) p.2.2‖ +
        ‖f (γ₀ s) (reconstructY p.2.1 s) p.2.2 - f (γ₀ s) (reconstructY y₀ s) lam₀‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h1 := hf_lip_x (γ s) (γ₀ s) (reconstructY p.2.1 s) p.2.2
    have h2 := (hpert_γ₀ s (Set.Ico_subset_Icc_self hs)).le
    linarith
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hdiff_cont hdiff_deriv le_rfl hbound hn
    ⟨hhn, le_rfl⟩
  have hγ0 : γ 0 = p.1 := localSolutionOp_zero f hn hhn p.1 (reconstructY p.2.1) p.2.2
  have hγ₀0 : γ₀ 0 = z₀ := localSolutionOp_zero f hn hhn z₀ (reconstructY y₀) lam₀
  rw [hγ0, hγ₀0, sub_zero] at hgr
  have hz_dist : ‖p.1 - z₀‖ ≤ dist p p₀ := by
    change ‖p.1 - p₀.1‖ ≤ dist p p₀
    rw [← dist_eq_norm, Prod.dist_eq]
    exact le_max_left _ _
  have hgr_le : gronwallBound ‖p.1 - z₀‖ L η hn ≤
      ‖p.1 - z₀‖ * Real.exp (L * hn) + weight * η := by
    by_cases hL0 : L = 0
    · subst hL0
      simp only [gronwallBound_K0, zero_mul, Real.exp_zero, mul_one]
      have hweight0 : weight = 1 + hn := by
        dsimp [weight]; simp
      have h1 : hn * η ≤ weight * η := by
        rw [hweight0]; nlinarith [hη_pos.le]
      linarith
    · have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
      rw [gronwallBound_of_K_ne_0 hL0]
      have hexp_div : η / L * (Real.exp (L * hn) - 1) ≤ hn * Real.exp (L * hn) * η := by
        have h1 : Real.exp (L * hn) - 1 ≤ (L * hn) * Real.exp (L * hn) := exp_sub_one_le_mul_exp
        have h2 : η / L * (Real.exp (L * hn) - 1) ≤
            η / L * ((L * hn) * Real.exp (L * hn)) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hη_pos.le hL_pos.le)
        have h3 : η / L * ((L * hn) * Real.exp (L * hn)) = hn * Real.exp (L * hn) * η := by
          field_simp [hL0]
        linarith
      have hweight_ge : hn * Real.exp (L * hn) ≤ weight := by
        dsimp [weight]
        have hge1 : 1 ≤ Real.exp (L * hn) := Real.one_le_exp (mul_nonneg hL hhn)
        nlinarith [mul_nonneg hhn (Real.exp_pos (L * hn)).le]
      have hweight_mul : hn * Real.exp (L * hn) * η ≤ weight * η :=
        mul_le_mul_of_nonneg_right hweight_ge hη_pos.le
      linarith
  have hterm1 : ‖p.1 - z₀‖ * Real.exp (L * hn) < ε / 2 := by
    have hexp_pos : 0 < Real.exp (L * hn) := Real.exp_pos _
    calc
      ‖p.1 - z₀‖ * Real.exp (L * hn)
      _ ≤ dist p p₀ * Real.exp (L * hn) :=
        mul_le_mul_of_nonneg_right hz_dist hexp_pos.le
      _ < (ε / (2 * Real.exp (L * hn))) * Real.exp (L * hn) :=
        mul_lt_mul_of_pos_right hp_lt_eps hexp_pos
      _ = ε / 2 := by field_simp [hexp_pos.ne']
  have hterm2 : weight * η = ε / 2 := by
    dsimp [η]; field_simp [hweight_pos.ne']
  rw [dist_eq_norm]
  change ‖γ hn - γ₀ hn‖ < ε
  linarith

/-- **Multi-Output Cybenko Universal Approximation for the Residual Operator**: on any compact
domain `K ⊆ EuclideanSpace ℝ (Fin (nx + m * ny + np))`, the residual operator
`φ(z, yFlat, lam) = localSolutionOp f hn z (reconstructY yFlat) lam hn -`
`localSolutionOp fApprox hn z (reconstructY yFlat) lam hn` can be uniformly approximated within any
`ε > 0` by a `Real.sigmoid`-activated single-hidden-layer network `singleHiddenLayerVec`. -/
theorem exists_residual_nn_approx_compact {nx ny m np : ℕ}
    (f fApprox : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {hn L LApprox : ℝ} (hhn : 0 ≤ hn) (hL : 0 ≤ L) (hLApprox : 0 ≤ LApprox)
    (hf_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) ×
        EuclideanSpace ℝ (Fin np) ↦ f q.1 q.2.1 q.2.2))
    (hf_lip_x : ∀ x₁ x₂ y lam, ‖f x₁ y lam - f x₂ y lam‖ ≤ L * ‖x₁ - x₂‖)
    (hfApprox_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) ×
        EuclideanSpace ℝ (Fin np) ↦ fApprox q.1 q.2.1 q.2.2))
    (hfApprox_lip_x : ∀ x₁ x₂ y lam, ‖fApprox x₁ y lam - fApprox x₂ y lam‖ ≤ LApprox * ‖x₁ - x₂‖)
    (reconstructY : EuclideanSpace ℝ (Fin (m * ny)) → ℝ → EuclideanSpace ℝ (Fin ny))
    (hrec_cont : Continuous (Function.uncurry reconstructY))
    {K : Set (EuclideanSpace ℝ (Fin (nx + m * ny + np)))} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin (nx + m * ny + np)) ℝ) (b₁ : Fin N → ℝ)
      (W₂ : Matrix (Fin nx) (Fin N) ℝ) (b₂ : Fin nx → ℝ),
      ∀ v ∈ K,
        ‖evalEuclidVec (d := nx + m * ny + np) (m := nx)
          (singleHiddenLayerVec W₁ b₁ W₂ b₂) Real.sigmoid rfl rfl v -
          (fun p ↦ localSolutionOp f hn p.1 (reconstructY p.2.1) p.2.2 hn -
            localSolutionOp fApprox hn p.1 (reconstructY p.2.1) p.2.2 hn)
            (splitBranchVec (nx := nx) (m := m) (ny := ny) (np := np) v)‖ < ε := by
  have hc1 := (continuous_localSolutionOp_param f hhn hL hf_cont hf_lip_x reconstructY
    hrec_cont).comp (continuous_splitBranchVec (nx := nx) (m := m) (ny := ny) (np := np))
  have hc2 := (continuous_localSolutionOp_param fApprox hhn hLApprox hfApprox_cont
    hfApprox_lip_x reconstructY hrec_cont).comp
    (continuous_splitBranchVec (nx := nx) (m := m) (ny := ny) (np := np))
  exact exists_singleHiddenLayer_sigmoid_vec_approx_compact hK (hc1.sub hc2).continuousOn hε

end MultiOutputUniversalApprox

/-! ### 3. Flow Map Representation and Lipschitz Continuity -/

section LocalFlowMap

variable {nx ny np : ℕ}

/-- Fixed-horizon flow map representation `Φ(z, yLocal, lam, τ)` of the local solution operator
on `[0, h]`, realized via `ODE.nonautFlow` over the fixed step-size envelope `[0, h]`. -/
@[expose] noncomputable def localFlowMap
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (h : ℝ) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (τ : ℝ) : EuclideanSpace ℝ (Fin nx) :=
  ODE.nonautFlow (fun s w ↦ f w (yLocal s) lam) 0 h 0 z τ

/-- Definitional expansion of `localFlowMap` in terms of `ODE.nonautFlow`. -/
theorem localFlowMap_def
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (h : ℝ) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (τ : ℝ) :
    localFlowMap f h z yLocal lam τ =
      ODE.nonautFlow (fun s w ↦ f w (yLocal s) lam) 0 h 0 z τ := rfl

/-- Initial value `localFlowMap f h z yLocal lam 0 = z` whenever `0 ≤ h`. -/
@[simp]
theorem localFlowMap_zero
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    (h : ℝ) (hh : 0 ≤ h) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np)) :
    localFlowMap f h z yLocal lam 0 = z :=
  ODE.nonautFlow_init _ ⟨le_rfl, hh⟩ z

/-- Equivalence between the variable-interval local solution operator `localSolutionOp f hn` and
the fixed-horizon flow map `localFlowMap f h` for any step size `hn ∈ [0, h]`. -/
theorem localSolutionOp_eq_flowMap
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {h hn L : ℝ} (hhn : hn ∈ Set.Icc 0 h) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (yLocal p.1) lam)
      (Set.Icc 0 h ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc 0 h, ∀ w₁ w₂,
      ‖f w₁ (yLocal s) lam - f w₂ (yLocal s) lam‖ ≤ L * ‖w₁ - w₂‖) :
    localSolutionOp f hn z yLocal lam hn = localFlowMap f h z yLocal lam hn := by
  let F : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) :=
    fun s w ↦ f w (yLocal s) lam
  have hsub : Set.Icc 0 hn ⊆ Set.Icc 0 h := Set.Icc_subset_Icc_right hhn.2
  have h1 : ODE.nonautFlowGlobal F 0 z hn = ODE.nonautFlow F 0 hn 0 z hn :=
    ODE.nonautFlowGlobal_eq_nonautFlow ⟨le_rfl, hhn.1⟩ ⟨hhn.1, le_rfl⟩
      (hf_cont.mono (Set.prod_mono_left hsub)) (fun τ hτ ↦ hf_lip τ (hsub hτ)) z
  have h2 : ODE.nonautFlowGlobal F 0 z hn = ODE.nonautFlow F 0 h 0 z hn :=
    ODE.nonautFlowGlobal_eq_nonautFlow ⟨le_rfl, hhn.1.trans hhn.2⟩ hhn hf_cont hf_lip z
  rw [localSolutionOp_def, localFlowMap_def]
  exact h1.symm.trans h2

/-- Exponential state-Lipschitz continuity of `z ↦ localFlowMap f h z yLocal lam hn` with
Lipschitz constant `exp (L * hn)` for `hn ∈ [0, h]`. -/
theorem lipschitzWith_localFlowMap
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {h hn L : ℝ} (hhn : hn ∈ Set.Icc 0 h)
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (yLocal p.1) lam)
      (Set.Icc 0 h ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc 0 h, ∀ w₁ w₂,
      ‖f w₁ (yLocal s) lam - f w₂ (yLocal s) lam‖ ≤ L * ‖w₁ - w₂‖) :
    LipschitzWith ⟨Real.exp (L * hn), (Real.exp_pos _).le⟩
      (fun z ↦ localFlowMap f h z yLocal lam hn) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  have hdist := ODE.dist_nonautFlow_self_le
    (F := fun s w ↦ f w (yLocal s) lam)
    (a := 0) (b := h) (K := L) (t₀ := 0) (t := hn)
    ⟨le_rfl, hhn.1.trans hhn.2⟩ hhn hf_cont hf_lip z₁ z₂
  rw [sub_zero, abs_of_nonneg hhn.1, mul_comm (dist z₁ z₂)] at hdist
  exact hdist

/-- Uniform-in-step-size exponential state-Lipschitz continuity of
`z ↦ localFlowMap f h z yLocal lam hn` with Lipschitz constant `exp (L * h)` when `0 ≤ L` and
`hn ∈ [0, h]`. -/
theorem lipschitzWith_localFlowMap_of_le
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {h hn L : ℝ} (hhn : hn ∈ Set.Icc 0 h) (hL : 0 ≤ L)
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (yLocal p.1) lam)
      (Set.Icc 0 h ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc 0 h, ∀ w₁ w₂,
      ‖f w₁ (yLocal s) lam - f w₂ (yLocal s) lam‖ ≤ L * ‖w₁ - w₂‖) :
    LipschitzWith ⟨Real.exp (L * h), (Real.exp_pos _).le⟩
      (fun z ↦ localFlowMap f h z yLocal lam hn) :=
  (lipschitzWith_localFlowMap f hhn yLocal lam hf_cont hf_lip).weaken
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hhn.2 hL))

/-- Norm-difference Lipschitz bound for `localFlowMap` on `[0, h]`. -/
theorem norm_localFlowMap_sub_le
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {h hn L : ℝ} (hhn : hn ∈ Set.Icc 0 h) (hL : 0 ≤ L)
    (z₁ z₂ : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (yLocal p.1) lam)
      (Set.Icc 0 h ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc 0 h, ∀ w₁ w₂,
      ‖f w₁ (yLocal s) lam - f w₂ (yLocal s) lam‖ ≤ L * ‖w₁ - w₂‖) :
    ‖localFlowMap f h z₁ yLocal lam hn - localFlowMap f h z₂ yLocal lam hn‖ ≤
      Real.exp (L * h) * ‖z₁ - z₂‖ :=
  (lipschitzWith_localFlowMap_of_le f hhn hL yLocal lam hf_cont hf_lip).dist_le_mul z₁ z₂

/-- Norm-difference Lipschitz bound for `localSolutionOp f hn` with constant `exp (L * h)` when
`0 ≤ L` and `hn ∈ [0, h]`. -/
theorem norm_localSolutionOp_sub_le
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {h hn L : ℝ} (hhn : hn ∈ Set.Icc 0 h) (hL : 0 ≤ L)
    (z₁ z₂ : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (yLocal p.1) lam)
      (Set.Icc 0 h ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc 0 h, ∀ w₁ w₂,
      ‖f w₁ (yLocal s) lam - f w₂ (yLocal s) lam‖ ≤ L * ‖w₁ - w₂‖) :
    ‖localSolutionOp f hn z₁ yLocal lam hn - localSolutionOp f hn z₂ yLocal lam hn‖ ≤
      Real.exp (L * h) * ‖z₁ - z₂‖ := by
  rw [localSolutionOp_eq_flowMap f hhn z₁ yLocal lam hf_cont hf_lip,
    localSolutionOp_eq_flowMap f hhn z₂ yLocal lam hf_cont hf_lip]
  exact norm_localFlowMap_sub_le f hhn hL z₁ z₂ yLocal lam hf_cont hf_lip

end LocalFlowMap

/-! ### 4. Residual Scheme Error Bound -/

section ResidualSchemeError

variable {nx : ℕ}

/-- General geometric-sum error bound for the residual numerical scheme, valid for all `LΦ ≥ 0`
(including the critical case `LΦ = 1`): if `xTilde (n + 1) = Φ n (xTilde n)` with `LΦ`-Lipschitz
step operators `Φ n` and `xHat (n + 1) = Φ_approx n (xHat n) + R n (xHat n)` with combined
residual approximation error `‖Φ_approx n (xHat n) + R n (xHat n) - Φ n (xHat n)‖ ≤ ε` and
`xHat 0 = xTilde 0`, then `‖xHat n - xTilde n‖ ≤ (∑ j ∈ Finset.range n, LΦ ^ j) * ε` for all
`n : ℕ`. -/
theorem residual_scheme_error_bound_sum
    (Φ Φ_approx R : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    {LΦ ε : ℝ} (hLΦ : 0 ≤ LΦ)
    (hΦ_lip : ∀ n : ℕ, ∀ z₁ z₂, ‖Φ n z₁ - Φ n z₂‖ ≤ LΦ * ‖z₁ - z₂‖)
    (xTilde xHat : ℕ → EuclideanSpace ℝ (Fin nx))
    (hres_approx : ∀ n : ℕ, ‖Φ_approx n (xHat n) + R n (xHat n) - Φ n (xHat n)‖ ≤ ε)
    (hx_init : xHat 0 = xTilde 0)
    (hxTilde_step : ∀ n : ℕ, xTilde (n + 1) = Φ n (xTilde n))
    (hxHat_step : ∀ n : ℕ, xHat (n + 1) = Φ_approx n (xHat n) + R n (xHat n))
    (n : ℕ) :
    ‖xHat n - xTilde n‖ ≤ (∑ j ∈ Finset.range n, LΦ ^ j) * ε := by
  refine affine_error_recurrence_nat (e := fun j ↦ ‖xHat j - xTilde j‖)
    hLΦ (by rw [hx_init, sub_self, norm_zero]) (fun k ↦ ?_) n
  rw [hxHat_step k, hxTilde_step k]
  have hsplit : (Φ_approx k (xHat k) + R k (xHat k)) - Φ k (xTilde k) =
      (Φ_approx k (xHat k) + R k (xHat k) - Φ k (xHat k)) +
        (Φ k (xHat k) - Φ k (xTilde k)) := by
    abel
  rw [hsplit]
  linarith [norm_add_le (Φ_approx k (xHat k) + R k (xHat k) - Φ k (xHat k))
    (Φ k (xHat k) - Φ k (xTilde k)), hres_approx k, hΦ_lip k (xHat k) (xTilde k)]

/-- Finite-horizon version of `residual_scheme_error_bound_sum` requiring Lipschitz and residual
approximation hypotheses only on active steps `n < M` along `xHat`. -/
theorem residual_scheme_error_bound_sum_fin {M : ℕ}
    (Φ Φ_approx R : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    {LΦ ε : ℝ} (hLΦ : 0 ≤ LΦ)
    (hΦ_lip : ∀ n : Fin M, ∀ z₁ z₂, ‖Φ n.val z₁ - Φ n.val z₂‖ ≤ LΦ * ‖z₁ - z₂‖)
    (xTilde xHat : ℕ → EuclideanSpace ℝ (Fin nx))
    (hres_approx : ∀ n : Fin M,
      ‖Φ_approx n.val (xHat n.val) + R n.val (xHat n.val) - Φ n.val (xHat n.val)‖ ≤ ε)
    (hx_init : xHat 0 = xTilde 0)
    (hxTilde_step : ∀ n : Fin M, xTilde (n.val + 1) = Φ n.val (xTilde n.val))
    (hxHat_step : ∀ n : Fin M,
      xHat (n.val + 1) = Φ_approx n.val (xHat n.val) + R n.val (xHat n.val))
    (k : Fin (M + 1)) :
    ‖xHat k.val - xTilde k.val‖ ≤ (∑ j ∈ Finset.range k.val, LΦ ^ j) * ε := by
  refine affine_error_recurrence_fin (e := fun j ↦ ‖xHat j - xTilde j‖)
    hLΦ (by rw [hx_init, sub_self, norm_zero]) (fun n hn ↦ ?_)
    k.val (Nat.lt_succ_iff.mp k.isLt)
  let idx : Fin M := ⟨n, hn⟩
  rw [hxHat_step idx, hxTilde_step idx]
  have hsplit : (Φ_approx idx.val (xHat idx.val) + R idx.val (xHat idx.val)) -
      Φ idx.val (xTilde idx.val) =
      (Φ_approx idx.val (xHat idx.val) + R idx.val (xHat idx.val) - Φ idx.val (xHat idx.val)) +
        (Φ idx.val (xHat idx.val) - Φ idx.val (xTilde idx.val)) := by
    abel
  rw [hsplit]
  linarith [norm_add_le (Φ_approx idx.val (xHat idx.val) + R idx.val (xHat idx.val) -
    Φ idx.val (xHat idx.val)) (Φ idx.val (xHat idx.val) - Φ idx.val (xTilde idx.val)),
    hres_approx idx, hΦ_lip idx (xHat idx.val) (xTilde idx.val)]

/-- Critical unit-Lipschitz (`LΦ = 1`) residual scheme error bound:
`‖xHat n - xTilde n‖ ≤ (n : ℝ) * ε`. -/
theorem residual_scheme_error_bound_at_one
    (Φ Φ_approx R : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    {ε : ℝ}
    (hΦ_lip : ∀ n : ℕ, ∀ z₁ z₂, ‖Φ n z₁ - Φ n z₂‖ ≤ 1 * ‖z₁ - z₂‖)
    (xTilde xHat : ℕ → EuclideanSpace ℝ (Fin nx))
    (hres_approx : ∀ n : ℕ, ‖Φ_approx n (xHat n) + R n (xHat n) - Φ n (xHat n)‖ ≤ ε)
    (hx_init : xHat 0 = xTilde 0)
    (hxTilde_step : ∀ n : ℕ, xTilde (n + 1) = Φ n (xTilde n))
    (hxHat_step : ∀ n : ℕ, xHat (n + 1) = Φ_approx n (xHat n) + R n (xHat n))
    (n : ℕ) :
    ‖xHat n - xTilde n‖ ≤ (n : ℝ) * ε := by
  have h := residual_scheme_error_bound_sum Φ Φ_approx R zero_le_one hΦ_lip xTilde xHat
    hres_approx hx_init hxTilde_step hxHat_step n
  simpa using h

/-- Residual scheme error bound accounting separately for baseline solver error
`‖Φ_approx n (xHat n) - Φ_exact_approx n (xHat n)‖ ≤ δApprox` and residual network approximation
error `‖R n (xHat n) - (Φ n (xHat n) - Φ_exact_approx n (xHat n))‖ ≤ ε`, yielding
`‖xHat n - xTilde n‖ ≤ (∑ j ∈ Finset.range n, LΦ ^ j) * (ε + δApprox)`. -/
theorem residual_scheme_error_bound_with_solver
    (Φ Φ_exact_approx Φ_approx R :
      ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    {LΦ δApprox ε : ℝ} (hLΦ : 0 ≤ LΦ)
    (hΦ_lip : ∀ n : ℕ, ∀ z₁ z₂, ‖Φ n z₁ - Φ n z₂‖ ≤ LΦ * ‖z₁ - z₂‖)
    (xTilde xHat : ℕ → EuclideanSpace ℝ (Fin nx))
    (hsolver : ∀ n : ℕ, ‖Φ_approx n (xHat n) - Φ_exact_approx n (xHat n)‖ ≤ δApprox)
    (hres : ∀ n : ℕ, ‖R n (xHat n) - (Φ n (xHat n) - Φ_exact_approx n (xHat n))‖ ≤ ε)
    (hx_init : xHat 0 = xTilde 0)
    (hxTilde_step : ∀ n : ℕ, xTilde (n + 1) = Φ n (xTilde n))
    (hxHat_step : ∀ n : ℕ, xHat (n + 1) = Φ_approx n (xHat n) + R n (xHat n))
    (n : ℕ) :
    ‖xHat n - xTilde n‖ ≤ (∑ j ∈ Finset.range n, LΦ ^ j) * (ε + δApprox) := by
  refine residual_scheme_error_bound_sum Φ Φ_approx R hLΦ hΦ_lip xTilde xHat (fun k ↦ ?_)
    hx_init hxTilde_step hxHat_step n
  have hsplit : Φ_approx k (xHat k) + R k (xHat k) - Φ k (xHat k) =
      (R k (xHat k) - (Φ k (xHat k) - Φ_exact_approx k (xHat k))) +
        (Φ_approx k (xHat k) - Φ_exact_approx k (xHat k)) := by
    abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add (hres k) (hsolver k))

/-- Closed-form residual scheme error bound when `0 < LΦ` and `LΦ ≠ 1`:
`‖xHat n - xTilde n‖ ≤ (1 - LΦ ^ n) / (1 - LΦ) * ε`. -/
theorem lemma_error_bound_II
    (Φ Φ_approx R : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    {LΦ ε : ℝ} (hLΦ_pos : 0 < LΦ) (hLΦ_ne : LΦ ≠ 1)
    (hΦ_lip : ∀ n : ℕ, ∀ z₁ z₂, ‖Φ n z₁ - Φ n z₂‖ ≤ LΦ * ‖z₁ - z₂‖)
    (xTilde xHat : ℕ → EuclideanSpace ℝ (Fin nx))
    (hres_approx : ∀ n : ℕ, ‖Φ_approx n (xHat n) + R n (xHat n) - Φ n (xHat n)‖ ≤ ε)
    (hx_init : xHat 0 = xTilde 0)
    (hxTilde_step : ∀ n : ℕ, xTilde (n + 1) = Φ n (xTilde n))
    (hxHat_step : ∀ n : ℕ, xHat (n + 1) = Φ_approx n (xHat n) + R n (xHat n))
    (n : ℕ) :
    ‖xHat n - xTilde n‖ ≤ (1 - LΦ ^ n) / (1 - LΦ) * ε := by
  have h := residual_scheme_error_bound_sum Φ Φ_approx R hLΦ_pos.le hΦ_lip xTilde xHat
    hres_approx hx_init hxTilde_step hxHat_step n
  rwa [geom_sum_eq_one_sub hLΦ_ne n] at h

end ResidualSchemeError

/-! ### 5. Cumulative Error Bound Theorem -/

section CumulativeErrorBound

variable {nx ny np : ℕ}

/-- General cumulative error bound combining input-discretization and residual approximation errors
across a time partition `P`, valid for all `LΦ > 0` (including `LΦ = 1`):
`‖solutionOp f T x₀ y lam (P.node k) - xHat k.val‖ ≤`
`(1 - r ^ k.val) / (1 - r) * maxStepInputError P L κ + (∑ j ∈ Finset.range k.val, LΦ ^ j) * ε`. -/
theorem cumulative_error_bound_general
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {T h L : ℝ} (P : TimePartition T h) (hL : 0 < L)
    (x₀ : EuclideanSpace ℝ (Fin nx)) (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np))
    (hy_cont : ContinuousOn y (Set.Icc 0 T))
    (hf_lip_x : ∀ x₁ x₂ y', ‖f x₁ y' lam - f x₂ y' lam‖ ≤ L * ‖x₁ - x₂‖)
    (hf_lip_y : ∀ x y₁ y₂, ‖f x y₁ lam - f x y₂ lam‖ ≤ L * ‖y₁ - y₂‖)
    (yLocal : Fin P.numSteps → ℝ → EuclideanSpace ℝ (Fin ny))
    (hyLocal_cont : ∀ n : Fin P.numSteps, ContinuousOn (yLocal n) (Set.Icc 0 (P.stepSize n)))
    (κ : Fin P.numSteps → ℝ) (hκ_nonneg : ∀ n : Fin P.numSteps, 0 ≤ κ n)
    (hy_approx : ∀ n : Fin P.numSteps, ∀ s ∈ Set.Icc 0 (P.stepSize n),
      ‖y (P.node n.castSucc + s) - yLocal n s‖ ≤ κ n)
    (Φ : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (hΦ_step : ∀ n : Fin P.numSteps, ∀ z,
      Φ n.val z = localSolutionOp f (P.stepSize n) z (yLocal n) lam (P.stepSize n))
    {LΦ ε : ℝ} (hLΦ : 0 < LΦ)
    (hΦ_lip : ∀ n : Fin P.numSteps, ∀ z₁ z₂, ‖Φ n.val z₁ - Φ n.val z₂‖ ≤ LΦ * ‖z₁ - z₂‖)
    (Φ_approx R : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (xHat : ℕ → EuclideanSpace ℝ (Fin nx))
    (hres_approx : ∀ n : Fin P.numSteps,
      ‖Φ_approx n.val (xHat n.val) + R n.val (xHat n.val) - Φ n.val (xHat n.val)‖ ≤ ε)
    (hxHat₀ : xHat 0 = x₀)
    (hxHat_step : ∀ n : Fin P.numSteps,
      xHat (n.val + 1) = Φ_approx n.val (xHat n.val) + R n.val (xHat n.val))
    (k : Fin (P.numSteps + 1)) :
    ‖solutionOp f T x₀ y lam (P.node k) - xHat k.val‖ ≤
      (1 - Real.exp (L * h) ^ k.val) / (1 - Real.exp (L * h)) * maxStepInputError P L κ +
        (∑ j ∈ Finset.range k.val, LΦ ^ j) * ε := by
  let xTilde : ℕ → EuclideanSpace ℝ (Fin nx) := deepONetScheme Φ x₀
  have hxTilde_fin_step : ∀ n : Fin P.numSteps,
      xTilde n.succ.val =
        localSolutionOp f (P.stepSize n) (xTilde n.castSucc.val) (yLocal n) lam
          (P.stepSize n) := by
    intro n
    simp only [xTilde, Fin.val_succ, Fin.val_castSucc, deepONetScheme_succ]
    exact hΦ_step n (deepONetScheme Φ x₀ n.val)
  have h1 := input_discretization_error_bound f P hL x₀ y lam hy_cont hf_lip_x hf_lip_y
    yLocal hyLocal_cont κ hκ_nonneg hy_approx (fun j : Fin (P.numSteps + 1) ↦ xTilde j.val)
    rfl hxTilde_fin_step k
  have h2 := residual_scheme_error_bound_sum_fin Φ Φ_approx R hLΦ.le hΦ_lip xTilde xHat
    hres_approx hxHat₀ (fun n ↦ rfl) hxHat_step k
  have htri : ‖solutionOp f T x₀ y lam (P.node k) - xHat k.val‖ ≤
      ‖solutionOp f T x₀ y lam (P.node k) - xTilde k.val‖ +
        ‖xTilde k.val - xHat k.val‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [norm_sub_rev (xTilde k.val) (xHat k.val)] at htri
  exact htri.trans (add_le_add h1 h2)

/-- **Cumulative Error Bound Theorem**: for `0 < LΦ` and `LΦ ≠ 1`, the discrepancy between the
exact trajectory `solutionOp f T x₀ y lam (P.node k)` and the residual DeepONet numerical scheme
trajectory `xHat k.val` at any partition node `t_k` is bounded by
`(1 - r ^ k.val) / (1 - r) * maxStepInputError P L κ + (1 - LΦ ^ k.val) / (1 - LΦ) * ε`,
where `r = exp (L * h)`. -/
theorem cumulative_error_bound
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {T h L : ℝ} (P : TimePartition T h) (hL : 0 < L)
    (x₀ : EuclideanSpace ℝ (Fin nx)) (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np))
    (hy_cont : ContinuousOn y (Set.Icc 0 T))
    (hf_lip_x : ∀ x₁ x₂ y', ‖f x₁ y' lam - f x₂ y' lam‖ ≤ L * ‖x₁ - x₂‖)
    (hf_lip_y : ∀ x y₁ y₂, ‖f x y₁ lam - f x y₂ lam‖ ≤ L * ‖y₁ - y₂‖)
    (yLocal : Fin P.numSteps → ℝ → EuclideanSpace ℝ (Fin ny))
    (hyLocal_cont : ∀ n : Fin P.numSteps, ContinuousOn (yLocal n) (Set.Icc 0 (P.stepSize n)))
    (κ : Fin P.numSteps → ℝ) (hκ_nonneg : ∀ n : Fin P.numSteps, 0 ≤ κ n)
    (hy_approx : ∀ n : Fin P.numSteps, ∀ s ∈ Set.Icc 0 (P.stepSize n),
      ‖y (P.node n.castSucc + s) - yLocal n s‖ ≤ κ n)
    (Φ : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (hΦ_step : ∀ n : Fin P.numSteps, ∀ z,
      Φ n.val z = localSolutionOp f (P.stepSize n) z (yLocal n) lam (P.stepSize n))
    {LΦ ε : ℝ} (hLΦ_pos : 0 < LΦ) (hLΦ_ne : LΦ ≠ 1)
    (hΦ_lip : ∀ n : Fin P.numSteps, ∀ z₁ z₂, ‖Φ n.val z₁ - Φ n.val z₂‖ ≤ LΦ * ‖z₁ - z₂‖)
    (Φ_approx R : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (xHat : ℕ → EuclideanSpace ℝ (Fin nx))
    (hres_approx : ∀ n : Fin P.numSteps,
      ‖Φ_approx n.val (xHat n.val) + R n.val (xHat n.val) - Φ n.val (xHat n.val)‖ ≤ ε)
    (hxHat₀ : xHat 0 = x₀)
    (hxHat_step : ∀ n : Fin P.numSteps,
      xHat (n.val + 1) = Φ_approx n.val (xHat n.val) + R n.val (xHat n.val))
    (k : Fin (P.numSteps + 1)) :
    ‖solutionOp f T x₀ y lam (P.node k) - xHat k.val‖ ≤
      (1 - Real.exp (L * h) ^ k.val) / (1 - Real.exp (L * h)) * maxStepInputError P L κ +
        (1 - LΦ ^ k.val) / (1 - LΦ) * ε := by
  have h := cumulative_error_bound_general f P hL x₀ y lam hy_cont hf_lip_x hf_lip_y
    yLocal hyLocal_cont κ hκ_nonneg hy_approx Φ hΦ_step hLΦ_pos hΦ_lip Φ_approx R
    xHat hres_approx hxHat₀ hxHat_step k
  rwa [geom_sum_eq_one_sub hLΦ_ne k.val] at h

/-- End-to-end ODE-flow specialization of the cumulative error bound theorem: deriving the
flow-map Lipschitz constant `LΦ = r = exp (L * h) > 1` directly from the state-Lipschitz bound
of `f` via `norm_localSolutionOp_sub_le`, yielding
`‖solutionOp f T x₀ y lam (P.node k) - xHat k.val‖ ≤`
`(1 - r ^ k.val) / (1 - r) * maxStepInputError P L κ + (1 - r ^ k.val) / (1 - r) * ε`. -/
theorem cumulative_error_bound_of_ode_lip
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {T h L : ℝ} (P : TimePartition T h) (hL : 0 < L)
    (x₀ : EuclideanSpace ℝ (Fin nx)) (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np))
    (hy_cont : ContinuousOn y (Set.Icc 0 T))
    (hf_lip_x : ∀ x₁ x₂ y', ‖f x₁ y' lam - f x₂ y' lam‖ ≤ L * ‖x₁ - x₂‖)
    (hf_lip_y : ∀ x y₁ y₂, ‖f x y₁ lam - f x y₂ lam‖ ≤ L * ‖y₁ - y₂‖)
    (yLocal : Fin P.numSteps → ℝ → EuclideanSpace ℝ (Fin ny))
    (hyLocal_cont : ∀ n : Fin P.numSteps, ContinuousOn (yLocal n) (Set.Icc 0 (P.stepSize n)))
    (κ : Fin P.numSteps → ℝ) (hκ_nonneg : ∀ n : Fin P.numSteps, 0 ≤ κ n)
    (hy_approx : ∀ n : Fin P.numSteps, ∀ s ∈ Set.Icc 0 (P.stepSize n),
      ‖y (P.node n.castSucc + s) - yLocal n s‖ ≤ κ n)
    (Φ_approx R : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    {ε : ℝ}
    (xHat : ℕ → EuclideanSpace ℝ (Fin nx))
    (hres_approx : ∀ n : Fin P.numSteps,
      ‖Φ_approx n.val (xHat n.val) + R n.val (xHat n.val) -
        localSolutionOp f (P.stepSize n) (xHat n.val) (yLocal n) lam (P.stepSize n)‖ ≤ ε)
    (hxHat₀ : xHat 0 = x₀)
    (hxHat_step : ∀ n : Fin P.numSteps,
      xHat (n.val + 1) = Φ_approx n.val (xHat n.val) + R n.val (xHat n.val))
    (k : Fin (P.numSteps + 1)) :
    ‖solutionOp f T x₀ y lam (P.node k) - xHat k.val‖ ≤
      (1 - Real.exp (L * h) ^ k.val) / (1 - Real.exp (L * h)) * maxStepInputError P L κ +
        (1 - Real.exp (L * h) ^ k.val) / (1 - Real.exp (L * h)) * ε := by
  let r := Real.exp (L * h)
  have hr_gt_one : 1 < r := Real.one_lt_exp_iff.mpr (mul_pos hL P.h_pos)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_ne_one : r ≠ 1 := hr_gt_one.ne'
  let Φ : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) := fun n z ↦
    if hn : n < P.numSteps then
      localSolutionOp f (P.stepSize ⟨n, hn⟩) z (yLocal ⟨n, hn⟩) lam (P.stepSize ⟨n, hn⟩)
    else
      z
  have hΦ_step : ∀ n : Fin P.numSteps, ∀ z,
      Φ n.val z = localSolutionOp f (P.stepSize n) z (yLocal n) lam (P.stepSize n) := by
    intro n z
    simp only [Φ, n.isLt, ↓reduceDIte, Fin.eta]
  have hf_joint := continuous_vectorField_of_lip f lam hf_lip_x hf_lip_y
  have hΦ_lip : ∀ n : Fin P.numSteps, ∀ z₁ z₂,
      ‖Φ n.val z₁ - Φ n.val z₂‖ ≤ r * ‖z₁ - z₂‖ := by
    intro n z₁ z₂
    rw [hΦ_step n z₁, hΦ_step n z₂]
    have hcont : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (yLocal n p.1) lam)
        (Set.Icc 0 (P.stepSize n) ×ˢ Set.univ) :=
      hf_joint.continuousOn.comp
        ((continuousOn_snd : ContinuousOn Prod.snd
            (Set.Icc 0 (P.stepSize n) ×ˢ Set.univ)).prodMk
          ((hyLocal_cont n).comp continuousOn_fst fun _ hp ↦ hp.1))
        fun _ _ ↦ Set.mem_univ _
    have hstep_lip := norm_localSolutionOp_sub_le f ⟨P.stepSize_nonneg n, le_rfl⟩ hL.le
      z₁ z₂ (yLocal n) lam hcont (fun _ _ w₁ w₂ ↦ hf_lip_x w₁ w₂ _)
    exact hstep_lip.trans
      (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (P.stepSize_le_h n) hL.le))
        (norm_nonneg _))
  have hres : ∀ n : Fin P.numSteps,
      ‖Φ_approx n.val (xHat n.val) + R n.val (xHat n.val) - Φ n.val (xHat n.val)‖ ≤ ε := by
    intro n
    rw [hΦ_step n (xHat n.val)]
    exact hres_approx n
  exact cumulative_error_bound f P hL x₀ y lam hy_cont hf_lip_x hf_lip_y
    yLocal hyLocal_cont κ hκ_nonneg hy_approx Φ hΦ_step hr_pos hr_ne_one hΦ_lip
    Φ_approx R xHat hres hxHat₀ hxHat_step k

/-- Specialization of `cumulative_error_bound_of_ode_lip` to `deepONetScheme` driven by
`residualDeepONetStepOp` over per-step sensor discretizations `S n` in `[0, h_n]`. -/
theorem cumulative_error_bound_deepONetScheme {m q : ℕ} {withSensorLocs : Bool}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {T h L : ℝ} (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n)) (hL : 0 < L)
    (x₀ : EuclideanSpace ℝ (Fin nx)) (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np))
    (hy_cont : ContinuousOn y (Set.Icc 0 T))
    (hf_lip_x : ∀ x₁ x₂ y', ‖f x₁ y' lam - f x₂ y' lam‖ ≤ L * ‖x₁ - x₂‖)
    (hf_lip_y : ∀ x y₁ y₂, ‖f x y₁ lam - f x y₂ lam‖ ≤ L * ‖y₁ - y₂‖)
    (yLocal : Fin P.numSteps → ℝ → EuclideanSpace ℝ (Fin ny))
    (hyLocal_cont : ∀ n : Fin P.numSteps, ContinuousOn (yLocal n) (Set.Icc 0 (P.stepSize n)))
    (κ : Fin P.numSteps → ℝ) (hκ_nonneg : ∀ n : Fin P.numSteps, 0 ≤ κ n)
    (hy_approx : ∀ n : Fin P.numSteps, ∀ s ∈ Set.Icc 0 (P.stepSize n),
      ‖y (P.node n.castSucc + s) - yLocal n s‖ ≤ κ n)
    (approxStepOp : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (D : LocalDeepONet nx ny m np q withSensorLocs)
    {ε : ℝ}
    (hres_approx : ∀ n : Fin P.numSteps,
      ‖approxStepOp n.val
          (deepONetScheme (residualDeepONetStepOp approxStepOp D P S y lam) x₀ n.val) +
        D.eval (deepONetScheme (residualDeepONetStepOp approxStepOp D P S y lam) x₀ n.val)
          (flattenSensors (sampleSensors (S n) y (P.node n.castSucc)))
          (S n).loc lam (P.stepSize n) -
        localSolutionOp f (P.stepSize n)
          (deepONetScheme (residualDeepONetStepOp approxStepOp D P S y lam) x₀ n.val)
          (yLocal n) lam (P.stepSize n)‖ ≤ ε)
    (k : Fin (P.numSteps + 1)) :
    ‖solutionOp f T x₀ y lam (P.node k) -
      deepONetScheme (residualDeepONetStepOp approxStepOp D P S y lam) x₀ k.val‖ ≤
      (1 - Real.exp (L * h) ^ k.val) / (1 - Real.exp (L * h)) * maxStepInputError P L κ +
        (1 - Real.exp (L * h) ^ k.val) / (1 - Real.exp (L * h)) * ε := by
  let xHat := deepONetScheme (residualDeepONetStepOp approxStepOp D P S y lam) x₀
  let R : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) := fun n z ↦
    if hn : n < P.numSteps then
      let idx : Fin P.numSteps := ⟨n, hn⟩
      D.eval z (flattenSensors (sampleSensors (S idx) y (P.node idx.castSucc)))
        (S idx).loc lam (P.stepSize idx)
    else
      0
  have hres' : ∀ n : Fin P.numSteps,
      ‖approxStepOp n.val (xHat n.val) + R n.val (xHat n.val) -
        localSolutionOp f (P.stepSize n) (xHat n.val) (yLocal n) lam (P.stepSize n)‖ ≤ ε := by
    intro n
    have hRn : R n.val (xHat n.val) =
        D.eval (xHat n.val) (flattenSensors (sampleSensors (S n) y (P.node n.castSucc)))
          (S n).loc lam (P.stepSize n) := by
      simp only [R, n.isLt, ↓reduceDIte, Fin.eta]
    rw [hRn]
    exact hres_approx n
  have hxHat_step : ∀ n : Fin P.numSteps,
      xHat (n.val + 1) = approxStepOp n.val (xHat n.val) + R n.val (xHat n.val) := by
    intro n
    dsimp only [xHat]
    rw [deepONetScheme_succ, residualDeepONetStepOp_lt]
    have hRn : R n.val
        (deepONetScheme (residualDeepONetStepOp approxStepOp D P S y lam) x₀ n.val) =
        D.eval (deepONetScheme (residualDeepONetStepOp approxStepOp D P S y lam) x₀ n.val)
          (flattenSensors (sampleSensors (S n) y (P.node n.castSucc)))
          (S n).loc lam (P.stepSize n) := by
      simp only [R, n.isLt, ↓reduceDIte, Fin.eta]
    rw [hRn]
  exact cumulative_error_bound_of_ode_lip f P hL x₀ y lam hy_cont hf_lip_x hf_lip_y
    yLocal hyLocal_cont κ hκ_nonneg hy_approx approxStepOp R xHat hres' rfl hxHat_step k

end CumulativeErrorBound

/-! ### 6. Non-Vacuity Witness -/

section Witness

/-- Benchmark 1D linear decay ODE vector field `f(x, y, λ) = -x + y` for non-vacuity
verification. -/
def linearDecayField (x y _lam : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  -x + y

private lemma linearDecayField_lip_x (x₁ x₂ y lam : EuclideanSpace ℝ (Fin 1)) :
    ‖linearDecayField x₁ y lam - linearDecayField x₂ y lam‖ ≤ 1 * ‖x₁ - x₂‖ := by
  have hsub : linearDecayField x₁ y lam - linearDecayField x₂ y lam = -(x₁ - x₂) := by
    simp only [linearDecayField]
    abel
  rw [hsub, norm_neg, one_mul]

private lemma linearDecayField_lip_y (x y₁ y₂ lam : EuclideanSpace ℝ (Fin 1)) :
    ‖linearDecayField x y₁ lam - linearDecayField x y₂ lam‖ ≤ 1 * ‖y₁ - y₂‖ := by
  have hsub : linearDecayField x y₁ lam - linearDecayField x y₂ lam = y₁ - y₂ := by
    simp [linearDecayField]
  rw [hsub, one_mul]

/-- Joint non-vacuity witness for `cumulative_error_bound_of_ode_lip`: on the 1D linear decay
ODE `x'(t) = -x(t) + y(t)` with `y(t) = t` over a 2-step uniform partition of `[0, 1]` and
zero-order hold sensor approximation (`κ_n = 1 / 2`), all hypotheses of
`cumulative_error_bound_of_ode_lip` hold simultaneously and yield a nontrivial positive error
bound. -/
theorem exists_cumulative_error_witness :
    ∃ (P : TimePartition (2 * (1 / 2 : ℝ)) (1 / 2 : ℝ))
      (x₀ : EuclideanSpace ℝ (Fin 1)) (y : ℝ → EuclideanSpace ℝ (Fin 1))
      (lam : EuclideanSpace ℝ (Fin 1))
      (yLocal : Fin P.numSteps → ℝ → EuclideanSpace ℝ (Fin 1))
      (κ : Fin P.numSteps → ℝ)
      (Φ_approx R : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (xHat : ℕ → EuclideanSpace ℝ (Fin 1)),
      ContinuousOn y (Set.Icc 0 (2 * (1 / 2 : ℝ))) ∧
      (∀ n : Fin P.numSteps, ContinuousOn (yLocal n) (Set.Icc 0 (P.stepSize n))) ∧
      (∀ n : Fin P.numSteps, 0 ≤ κ n) ∧
      (∀ n : Fin P.numSteps, ∀ s ∈ Set.Icc 0 (P.stepSize n),
        ‖y (P.node n.castSucc + s) - yLocal n s‖ ≤ κ n) ∧
      (∀ n : Fin P.numSteps, ∀ z,
        ‖Φ_approx n.val z + R n.val z -
          localSolutionOp linearDecayField (P.stepSize n) z (yLocal n) lam (P.stepSize n)‖ ≤
          (1 / 4 : ℝ)) ∧
      xHat 0 = x₀ ∧
      (∀ n : Fin P.numSteps,
        xHat (n.val + 1) = Φ_approx n.val (xHat n.val) + R n.val (xHat n.val)) ∧
      ‖solutionOp linearDecayField (2 * (1 / 2 : ℝ)) x₀ y lam
          (P.node ⟨P.numSteps, Nat.lt_succ_self P.numSteps⟩) - xHat P.numSteps‖ ≤
        (1 - Real.exp (1 * (1 / 2 : ℝ)) ^ P.numSteps) / (1 - Real.exp (1 * (1 / 2 : ℝ))) *
          maxStepInputError P 1 κ +
        (1 - Real.exp (1 * (1 / 2 : ℝ)) ^ P.numSteps) / (1 - Real.exp (1 * (1 / 2 : ℝ))) *
          (1 / 4 : ℝ) := by
  let P := TimePartition.uniform 2 (by norm_num) (1 / 2 : ℝ) (by norm_num)
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ t
  let lam : EuclideanSpace ℝ (Fin 1) := 0
  let yLocal : Fin P.numSteps → ℝ → EuclideanSpace ℝ (Fin 1) := fun n _ ↦ y (P.node n.castSucc)
  let κ : Fin P.numSteps → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let Φ_approx : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ z ↦ z
  let R : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun n z ↦
    if hn : n < P.numSteps then
      localSolutionOp linearDecayField (P.stepSize ⟨n, hn⟩) z
        (yLocal ⟨n, hn⟩) lam (P.stepSize ⟨n, hn⟩) - z
    else 0
  let xHat : ℕ → EuclideanSpace ℝ (Fin 1) := deepONetScheme (fun n z ↦ Φ_approx n z + R n z) x₀
  have hy_cont : Continuous y :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
  have hy_approx : ∀ n : Fin P.numSteps, ∀ s ∈ Set.Icc 0 (P.stepSize n),
      ‖y (P.node n.castSucc + s) - yLocal n s‖ ≤ κ n := fun n s hs ↦ by
    have hdiff : y (P.node n.castSucc + s) - yLocal n s = WithLp.toLp 2 (fun _ : Fin 1 ↦ s) := by
      ext i; simp [y, yLocal]
    rw [hdiff, EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Real.norm_eq_abs, sq_abs, Finset.sum_singleton, Real.sqrt_sq hs.1]
    exact hs.2.trans (P.stepSize_le_h n)
  have hres_approx : ∀ n : Fin P.numSteps, ∀ z,
      ‖Φ_approx n.val z + R n.val z -
        localSolutionOp linearDecayField (P.stepSize n) z (yLocal n) lam (P.stepSize n)‖ ≤
        (1 / 4 : ℝ) := fun n z ↦ by
    have hRn : R n.val z =
        localSolutionOp linearDecayField (P.stepSize n) z (yLocal n) lam (P.stepSize n) - z := by
      simp only [R, n.isLt, ↓reduceDIte, Fin.eta]
    rw [hRn]; simp [Φ_approx]
  refine ⟨P, x₀, y, lam, yLocal, κ, Φ_approx, R, xHat, hy_cont.continuousOn,
    fun _ ↦ continuousOn_const, fun _ ↦ by norm_num, hy_approx, hres_approx, rfl, fun _ ↦ rfl, ?_⟩
  exact cumulative_error_bound_of_ode_lip linearDecayField P one_pos x₀ y lam
    hy_cont.continuousOn (fun x₁ x₂ y' ↦ linearDecayField_lip_x x₁ x₂ y' lam)
    (fun x y₁ y₂ ↦ linearDecayField_lip_y x y₁ y₂ lam) yLocal (fun _ ↦ continuousOn_const) κ
    (fun _ ↦ by norm_num) hy_approx Φ_approx R xHat (fun n ↦ hres_approx n (xHat n.val))
    rfl (fun _ ↦ rfl) ⟨P.numSteps, Nat.lt_succ_self P.numSteps⟩

end Witness

end Papers.arxiv_2301_12538
