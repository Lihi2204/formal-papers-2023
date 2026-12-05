module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Wei Jiang,
   Muwahida Liaquat, Alireza Aghasi, Houman Zarrabi, "Discretized Distributed Optimization over
   Dynamic Digraphs", arXiv:2311.07939, https://arxiv.org/abs/2311.07939. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2311_07939.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strict

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Consensus-Constrained Optimization and Continuous-Time Gradient-Tracking Dynamics

Formalizes the distributed consensus-constrained optimization problem, first-order optimality,
and continuous-time gradient-tracking dynamics from Doostmohammadian, Jiang, Liaquat, Aghasi,
and Zarrabi, *Discretized Distributed Optimization over Dynamic Digraphs* (`arXiv:2311.07939`).

## Main declarations

* `Papers.«arxiv-2311.07939».isConsensusState_iff_negOutLaplacian_mulVec_eq_zero`,
  `Papers.«arxiv-2311.07939».isMinOn_consensus_iff_unconstrained`,
  `Papers.«arxiv-2311.07939».isGlobalMin_of_sum_gradient_eq_zero`,
  `Papers.«arxiv-2311.07939».eq_of_strictConvexOn_isGlobalMin`: equivalence of
  consensus-constrained, Laplacian-constrained, and unconstrained aggregate formulations, plus
  first-order optimality and uniqueness under strict convexity.
* `Papers.«arxiv-2311.07939».sum_weighted_diff_eq_zero_of_isWeightBalanced`,
  `Papers.«arxiv-2311.07939».hasDerivAt_sum_x_of_isCTGradientTrackingSol`,
  `Papers.«arxiv-2311.07939».sum_y_sub_sum_grad_eq_const`: balanced-graph zero-sum cancellation and
  the continuous-time gradient-tracking conservation invariants.
* `Papers.«arxiv-2311.07939».isCTGradientTrackingSol_const_consensus_zero`,
  `Papers.«arxiv-2311.07939».sum_grad_eq_zero_of_tendsto_of_exact_init`: invariant equilibrium set
  and repaired unique-optimizer identification under exact gradient-tracking initialization
  `∑ i, y i 0 = ∑ i, g i (x i 0)`.
* `Papers.«arxiv-2311.07939».zero_y_init_misses_optimizer_ct_counterexample`: explicit exponential
  counterexample showing that initializing `y(0) = 0` when `∑ i, ∇ f_i(x_i(0)) ≠ 0` drives the
  continuous-time dynamics to a non-optimal consensus state rather than the global minimizer.

## Source correspondence

* `main_dsvm2.tex` (`arXiv:2311.07939`):
  * Section II.B Eqs. (1)–(3) (`\label{eq_prob}`, `\label{eq_prob_laplac}`,
    `\label{eq_prob_general}`): `isConsensusState_iff_negOutLaplacian_mulVec_eq_zero`,
    `isMinOn_consensus_iff_unconstrained`, `isGlobalMin_of_sum_gradient_eq_zero`,
    `eq_of_strictConvexOn_isGlobalMin`.
  * Section III.A Eqs. (8)–(9) (`\label{eq_sumxdot}`, `\label{eq_sumydot}`):
    `hasDerivAt_sum_x_of_isCTGradientTrackingSol`, `sum_y_sub_sum_grad_eq_const`.
  * Lemma 3 (`\label{lem_invariant}`): `isCTGradientTrackingSol_const_consensus_zero`,
    `sum_grad_eq_zero_of_tendsto_of_exact_init`, `zero_y_init_misses_optimizer_ct_counterexample`.
-/

@[expose] public section

open Matrix Filter Topology
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2311_07939

/-! ### Consensus-Constrained and Unconstrained Optimization Formulations -/

section ProblemFormulation

variable {V E : Type*} [Fintype V]

/-- Coordinatewise consensus characterization via the negative out-Laplacian `W̄` of a strongly
connected nonnegative weight matrix: `IsConsensusState x` holds if and only if for every
coordinate `k`, `negOutLaplacian W *ᵥ (fun i ↦ x i k) = 0`. -/
theorem isConsensusState_iff_negOutLaplacian_mulVec_eq_zero {m : Type*} [DecidableEq V]
    {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (hconn : W.IsStronglyConnected)
    (x : V → m → ℝ) :
    IsConsensusState x ↔ ∀ k : m, negOutLaplacian W *ᵥ (fun i ↦ x i k) = 0 := by
  constructor
  · intro hcons k
    ext i
    rw [negOutLaplacian_mulVec_apply, Pi.zero_apply, neg_eq_zero]
    exact Finset.sum_eq_zero fun j _ ↦ by
      have hk : x i k = x j k := congrFun (hcons i j) k
      rw [hk, sub_self, mul_zero]
  · intro hmul i j
    funext k
    have hout : W.outLaplacian *ᵥ (fun v ↦ x v k) = 0 := by
      have hk := hmul k
      rw [negOutLaplacian_def, Matrix.neg_mulVec, neg_eq_zero] at hk
      exact hk
    exact (Matrix.outLaplacian_mulVec_eq_zero_iff_forall_eq hW hconn).mp hout i j

/-- `x* = fun _ ↦ xbar` is a global minimizer of the consensus-constrained problem if and only if
`xbar` minimizes `y ↦ ∑ i, f i y` over `E`. -/
theorem isMinOn_consensus_iff_unconstrained [Nonempty V] (f : V → E → ℝ) (xbar : E) :
    (∀ x : V → E, IsConsensusState x →
        aggregateObjective f (fun _ ↦ xbar) ≤ aggregateObjective f x) ↔
      ∀ y : E, (∑ i, f i xbar) ≤ ∑ i, f i y := by
  constructor
  · intro h y
    exact h (fun _ ↦ y) (isConsensusState_const y)
  · intro h x hcons
    obtain ⟨i₀⟩ := (inferInstance : Nonempty V)
    have hx : x = fun _ ↦ x i₀ := funext fun i ↦ hcons i i₀
    rw [aggregateObjective_def, hx, aggregateObjective_def]
    exact h (x i₀)

/-- First-order optimality condition for the unconstrained sum `∑ i, f i`: if each `f i` is
convex on `E` and has gradient `g i` at `xbar` with `∑ i, g i = 0`, then `xbar` is a global
minimizer of `y ↦ ∑ i, f i y`. -/
theorem isGlobalMin_of_sum_gradient_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : V → E → ℝ} {g : V → E} {xbar : E}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hgrad : ∀ i, HasGradientAt (f i) (g i) xbar)
    (hsum : ∑ i, g i = 0) :
    ∀ y : E, ∑ i, f i xbar ≤ ∑ i, f i y := by
  have hF_conv : ConvexOn ℝ Set.univ (fun y ↦ ∑ i, f i y) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ (hconv i).2 trivial trivial ha hb hab
  have hF_grad : HasGradientAt (fun y ↦ ∑ i, f i y) (∑ i, g i) xbar := by
    have h := HasFDerivAt.fun_sum (u := Finset.univ) (A := f)
      (A' := fun i ↦ (InnerProductSpace.toDual ℝ E) (g i)) (x := xbar)
      (fun i _ ↦ (hgrad i).hasFDerivAt)
    rw [hasGradientAt_iff_hasFDerivAt, map_sum]
    exact h
  rw [hsum] at hF_grad
  intro y
  set φ : ℝ → ℝ := fun t ↦ ∑ i, f i (xbar + t • (y - xbar))
  have hφ_deriv : HasDerivAt φ 0 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ xbar + t • (y - xbar)) (y - xbar) 0 := by
      have h0 : HasDerivAt (fun t : ℝ ↦ t • (y - xbar)) ((1 : ℝ) • (y - xbar)) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const (y - xbar)
      simpa using h0.const_add xbar
    have hF0 : HasFDerivAt (fun z : E ↦ ∑ i, f i z)
        ((InnerProductSpace.toDual ℝ E) (0 : E)) (xbar + (0 : ℝ) • (y - xbar)) := by
      simpa [zero_smul, add_zero] using hF_grad.hasFDerivAt
    have hcomp := hF0.comp_hasDerivAt 0 hline
    simpa [φ, Function.comp_def] using hcomp
  by_contra hlt
  push Not at hlt
  have hδ : φ 1 - φ 0 < 0 := by simpa [φ] using sub_neg.mpr hlt
  have hslope := hasDerivAt_iff_tendsto_slope.mp hφ_deriv
  have hgt : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, (φ 1 - φ 0) / 2 < slope φ 0 t :=
    hslope.eventually (lt_mem_nhds (by linarith))
  have hgt' : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), (φ 1 - φ 0) / 2 < slope φ 0 t :=
    hgt.filter_mono (nhdsWithin_mono 0 fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦
      show t ∈ ({0}ᶜ : Set ℝ) from ne_of_gt ht)
  have hle1 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht_gt, ht_mem⟩ := (hgt'.and hle1).exists
  have h1 : xbar + t • (y - xbar) = (1 - t) • xbar + t • y := by
    rw [smul_sub, sub_smul, one_smul]; abel
  have hle := hF_conv.2 (x := xbar) trivial (y := y) trivial
    (by linarith [ht_mem.2] : 0 ≤ 1 - t) ht_mem.1.le (by ring)
  have hφt : φ t ≤ (1 - t) * φ 0 + t * φ 1 := by simpa [φ, h1, smul_eq_mul] using hle
  have hslope_eq : slope φ 0 t = (φ t - φ 0) / t := by simp [slope_def_field]
  rw [hslope_eq] at ht_gt
  have hle_div : (φ t - φ 0) / t ≤ φ 1 - φ 0 := by
    rw [div_le_iff₀ ht_mem.1]; linarith
  linarith

/-- Uniqueness of the global minimizer when every local cost `f i` is strictly convex. -/
theorem eq_of_strictConvexOn_isGlobalMin [Nonempty V] {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : V → E → ℝ} (hstrict : ∀ i, StrictConvexOn ℝ Set.univ (f i))
    {x₁ x₂ : E}
    (h1 : ∀ y : E, ∑ i, f i x₁ ≤ ∑ i, f i y)
    (h2 : ∀ y : E, ∑ i, f i x₂ ≤ ∑ i, f i y) :
    x₁ = x₂ := by
  by_contra hne
  have hmid_lt : ∑ i, f i ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) <
      (1 / 2 : ℝ) * (∑ i, f i x₁) + (1 / 2 : ℝ) * (∑ i, f i x₂) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ by
      simpa [smul_eq_mul] using (hstrict i).2 trivial trivial hne (by norm_num) (by norm_num)
        (by norm_num)
  have hle1 := h1 ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂)
  have hle2 := h2 ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂)
  linarith

end ProblemFormulation

/-! ### Continuous-Time Gradient-Tracking Conservation Laws and Invariants -/

section ContinuousTimeDynamics

variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Balanced-graph zero-sum cancellation: for any weight-balanced matrix `W`,
`∑ i, ∑ j, W i j • (z i - z j) = 0`. -/
theorem sum_weighted_diff_eq_zero_of_isWeightBalanced {W : Matrix V V ℝ}
    (hbal : W.IsWeightBalanced) (z : V → E) :
    ∑ i, ∑ j, W i j • (z i - z j) = 0 := by
  have hsplit : ∑ i, ∑ j, W i j • (z i - z j) =
      (∑ i, W.outWeight i • z i) - ∑ j, W.inWeight j • z j := by
    simp only [smul_sub, Finset.sum_sub_distrib, Matrix.outWeight_def, Matrix.inWeight_def,
      Finset.sum_smul]
    congr 1
    exact Finset.sum_comm
  rw [hsplit]
  have heq : (∑ i, W.outWeight i • z i) = ∑ i, W.inWeight i • z i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hbal i]
  rw [heq, sub_self]

/-- Under weight-balanced `W t`, the state sum evolves as `d/dt (∑ i, x i t) = -α • ∑ i, y i t`. -/
theorem hasDerivAt_sum_x_of_isCTGradientTrackingSol {W A : ℝ → Matrix V V ℝ} {α : ℝ}
    {g : V → E → E} {x y : V → ℝ → E}
    (hbalW : ∀ t, (W t).IsWeightBalanced)
    (hsol : IsCTGradientTrackingSol W A α g x y) (t : ℝ) :
    HasDerivAt (fun s ↦ ∑ i, x i s) (-(α • ∑ i, y i t)) t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hsol.hasDerivAt_x i t
  have hsimp : ∑ i, (-∑ j, W t i j • (x i t - x j t) - α • y i t) = -(α • ∑ i, y i t) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      sum_weighted_diff_eq_zero_of_isWeightBalanced (hbalW t), neg_zero, zero_sub,
      Finset.smul_sum]
  rwa [hsimp] at hsum

/-- Exact continuous-time gradient-tracking conservation invariant: under weight-balanced `A t`,
`t ↦ ∑ i, y i t - ∑ i, g i (x i t)` is constant in time:
`∑ i, y i t - ∑ i, g i (x i t) = ∑ i, y i 0 - ∑ i, g i (x i 0)` for all `t : ℝ`. -/
theorem sum_y_sub_sum_grad_eq_const {W A : ℝ → Matrix V V ℝ} {α : ℝ}
    {g : V → E → E} {x y : V → ℝ → E}
    (hbalA : ∀ t, (A t).IsWeightBalanced)
    (hsol : IsCTGradientTrackingSol W A α g x y) (t : ℝ) :
    (∑ i, y i t) - (∑ i, g i (x i t)) = (∑ i, y i 0) - (∑ i, g i (x i 0)) := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u ↦ (∑ i, y i u) - ∑ i, g i (x i u)) 0 s := by
    intro s
    choose dg hdg_g hdg_y using fun i ↦ hsol.hasDerivAt_grad i s
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hdg_y i
    have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hdg_g i
    have hsub := h1.sub h2
    have hzero : (∑ i, (-∑ j, A s i j • (y i s - y j s) + dg i)) - ∑ i, dg i = 0 := by
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib,
        sum_weighted_diff_eq_zero_of_isWeightBalanced (hbalA s), neg_zero, zero_add, sub_self]
    rwa [hzero] at hsub
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- Every constant consensus-zero trajectory `(x i t, y i t) = (xbar, 0)` is an invariant
equilibrium of the continuous-time gradient-tracking dynamics for any switching matrices `W, A`,
step-size `α`, and local gradients `g`. -/
theorem isCTGradientTrackingSol_const_consensus_zero (W A : ℝ → Matrix V V ℝ) (α : ℝ)
    (g : V → E → E) (xbar : E) :
    IsCTGradientTrackingSol W A α g (fun _ _ ↦ xbar) (fun _ _ ↦ 0) := by
  refine ⟨fun i t ↦ ?_, fun i t ↦ ⟨0, hasDerivAt_const t (g i xbar), ?_⟩⟩
  · simpa using hasDerivAt_const t xbar
  · simpa using hasDerivAt_const t (0 : E)

private lemma tendsto_finset_sum_real {ι F : Type*} [AddCommMonoid F] [TopologicalSpace F]
    [ContinuousAdd F] (s : Finset ι) {f : ι → ℝ → F} {a : ι → F} {Fl : Filter ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Fl (nhds (a i))) :
    Filter.Tendsto (fun t ↦ ∑ i ∈ s, f i t) Fl (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Repaired equilibrium identification under exact gradient-tracking initialization: if a
solution `(x, y)` over weight-balanced `A t` is initialized with `∑ i, y i 0 = ∑ i, g i (x i 0)`
and converges as `t → ∞` to a consensus-zero equilibrium `(fun _ ↦ xbar, 0)` with continuous
gradients `g i`, then `∑ i, g i xbar = 0`. -/
theorem sum_grad_eq_zero_of_tendsto_of_exact_init {W A : ℝ → Matrix V V ℝ} {α : ℝ}
    {g : V → E → E} {x y : V → ℝ → E} {xbar : E}
    (hbalA : ∀ t, (A t).IsWeightBalanced)
    (hsol : IsCTGradientTrackingSol W A α g x y)
    (hinit : ∑ i, y i 0 = ∑ i, g i (x i 0))
    (hg_cont : ∀ i, ContinuousAt (g i) xbar)
    (hx_lim : ∀ i, Filter.Tendsto (x i) Filter.atTop (nhds xbar))
    (hy_lim : ∀ i, Filter.Tendsto (y i) Filter.atTop (nhds 0)) :
    ∑ i, g i xbar = 0 := by
  have hinv : ∀ t, ∑ i, y i t = ∑ i, g i (x i t) := by
    intro t
    have h := sum_y_sub_sum_grad_eq_const hbalA hsol t
    rw [hinit, sub_self, sub_eq_zero] at h
    exact h
  have hlim_y : Filter.Tendsto (fun t ↦ ∑ i, y i t) Filter.atTop (nhds 0) := by
    simpa using tendsto_finset_sum_real Finset.univ fun i _ ↦ hy_lim i
  have hlim_g : Filter.Tendsto (fun t ↦ ∑ i, g i (x i t)) Filter.atTop (nhds (∑ i, g i xbar)) :=
    tendsto_finset_sum_real Finset.univ fun i _ ↦ (hg_cont i).tendsto.comp (hx_lim i)
  have hlim_g' : Filter.Tendsto (fun t ↦ ∑ i, g i (x i t)) Filter.atTop (nhds 0) := by
    simpa only [← hinv] using hlim_y
  exact tendsto_nhds_unique hlim_g hlim_g'

/-- Counterexample to `y(0) = 0` initialization in continuous-time dynamics: on an admissible
symmetric `2`-node graph with strictly convex quadratic costs `f_i(x) = x^2 / 2` (unique
minimizer `x* = 0`), `α = 1/4`, and initial state `x(0) = (9, 11)`, `y(0) = (0, 0)`, the exact
analytic trajectory converges exponentially to the non-optimal consensus state `(10, 10)`. -/
theorem zero_y_init_misses_optimizer_ct_counterexample :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else (1 / 2 : ℝ)
    let f : Fin 2 → ℝ → ℝ := fun _ x ↦ x ^ 2 / 2
    let g : Fin 2 → ℝ → ℝ := fun _ x ↦ x
    let α : ℝ := 1 / 4
    let r₁ : ℝ := -(9 - Real.sqrt 17) / 8
    let r₂ : ℝ := -(9 + Real.sqrt 17) / 8
    let c₁ : ℝ := (Real.sqrt 17 + 1) / (2 * Real.sqrt 17)
    let c₂ : ℝ := (Real.sqrt 17 - 1) / (2 * Real.sqrt 17)
    let u : ℝ → ℝ := fun t ↦ c₁ * Real.exp (r₁ * t) + c₂ * Real.exp (r₂ * t)
    let v : ℝ → ℝ := fun t ↦
      -(4 / Real.sqrt 17) * (Real.exp (r₁ * t) - Real.exp (r₂ * t))
    let x : Fin 2 → ℝ → ℝ := fun i t ↦ if i = 0 then 10 - u t else 10 + u t
    let y : Fin 2 → ℝ → ℝ := fun i t ↦ if i = 0 then -(v t) else v t
    IsAdmissibleWeightMatrix W ∧
      (∀ i, StrictConvexOn ℝ Set.univ (f i)) ∧
      (∀ i x₀, HasDerivAt (f i) (g i x₀) x₀) ∧
      (∀ x₀ : ℝ, ∑ i, f i 0 ≤ ∑ i, f i x₀) ∧
      (∀ i, y i 0 = 0) ∧
      x 0 0 ≠ x 1 0 ∧
      IsCTGradientTrackingSol (fun _ ↦ W) (fun _ ↦ W) α g x y ∧
      (∀ i, Filter.Tendsto (x i) Filter.atTop (nhds 10)) ∧
      (∀ i, Filter.Tendsto (y i) Filter.atTop (nhds 0)) ∧
      (10 : ℝ) ≠ 0 := by
  dsimp only
  set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else (1 / 2 : ℝ)
  set s : ℝ := Real.sqrt 17
  have hs_sq : s ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_lt : s < 9 := by nlinarith
  set r₁ : ℝ := -(9 - s) / 8
  set r₂ : ℝ := -(9 + s) / 8
  set c₁ : ℝ := (s + 1) / (2 * s)
  set c₂ : ℝ := (s - 1) / (2 * s)
  set u : ℝ → ℝ := fun t ↦ c₁ * Real.exp (r₁ * t) + c₂ * Real.exp (r₂ * t)
  set v : ℝ → ℝ := fun t ↦ -(4 / s) * (Real.exp (r₁ * t) - Real.exp (r₂ * t))
  have hr₁_neg : r₁ < 0 := by dsimp [r₁]; linarith
  have hr₂_neg : r₂ < 0 := by dsimp [r₂]; linarith
  have hcoef1 : c₁ * r₁ = -c₁ + (1 / 4 : ℝ) * (4 / s) := by
    dsimp [c₁, r₁]; field_simp [hs_pos.ne']; nlinarith
  have hcoef2 : c₂ * r₂ = -c₂ - (1 / 4 : ℝ) * (4 / s) := by
    dsimp [c₂, r₂]; field_simp [hs_pos.ne']; nlinarith
  have hcoef3 : -(4 / s) * r₁ = (5 / 4 : ℝ) * (4 / s) - c₁ := by
    dsimp [c₁, r₁]; field_simp [hs_pos.ne']; nlinarith
  have hcoef4 : (4 / s) * r₂ = -(5 / 4) * (4 / s) - c₂ := by
    dsimp [c₂, r₂]; field_simp [hs_pos.ne']; nlinarith
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (-u t - (1 / 4 : ℝ) * v t) t := by
    intro t
    have h1 := ((Real.hasDerivAt_exp (r₁ * t)).comp t
      ((hasDerivAt_id t).const_mul r₁)).const_mul c₁
    have h2 := ((Real.hasDerivAt_exp (r₂ * t)).comp t
      ((hasDerivAt_id t).const_mul r₂)).const_mul c₂
    have hadd := h1.add h2
    have hd_eq : c₁ * (Real.exp (r₁ * t) * (r₁ * 1)) + c₂ * (Real.exp (r₂ * t) * (r₂ * 1)) =
        -u t - (1 / 4 : ℝ) * v t := by
      dsimp [u, v]
      have h1' : c₁ * r₁ = -c₁ + 1 / 4 * (4 / s) := hcoef1
      have h2' : c₂ * r₂ = -c₂ - 1 / 4 * (4 / s) := hcoef2
      linear_combination Real.exp (r₁ * t) * h1' + Real.exp (r₂ * t) * h2'
    have hf_eq : ((fun y ↦ c₁ * (Real.exp ∘ HMul.hMul r₁) y) +
        fun y ↦ c₂ * (Real.exp ∘ HMul.hMul r₂) y) = u := funext fun y ↦ rfl
    rw [hf_eq, hd_eq] at hadd
    exact hadd
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (-v t + (-u t - (1 / 4 : ℝ) * v t)) t := by
    intro t
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (r₁ * y)) (Real.exp (r₁ * t) * (r₁ * 1)) t :=
      (Real.hasDerivAt_exp (r₁ * t)).comp t ((hasDerivAt_id t).const_mul r₁)
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (r₂ * y)) (Real.exp (r₂ * t) * (r₂ * 1)) t :=
      (Real.hasDerivAt_exp (r₂ * t)).comp t ((hasDerivAt_id t).const_mul r₂)
    have hsub := (h1.fun_sub h2).const_mul (-(4 / s))
    have hd_eq : -(4 / s) * (Real.exp (r₁ * t) * (r₁ * 1) - Real.exp (r₂ * t) * (r₂ * 1)) =
        -v t + (-u t - (1 / 4 : ℝ) * v t) := by
      dsimp [u, v]
      have h4' : -(4 / s) * r₂ = (5 / 4 : ℝ) * (4 / s) + c₂ := by linarith
      linear_combination Real.exp (r₁ * t) * hcoef3 - Real.exp (r₂ * t) * h4'
    have hf_eq : (fun y ↦ -(4 / s) * (Real.exp (r₁ * y) - Real.exp (r₂ * y))) = v :=
      funext fun y ↦ rfl
    rw [hf_eq, hd_eq] at hsub
    exact hsub
  have hW_adm : IsAdmissibleWeightMatrix W := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [W]
    · intro i; fin_cases i <;> simp [W]
    · intro i; rw [Matrix.outWeight_def, Fin.sum_univ_two]; fin_cases i <;> simp [W] <;> norm_num
    · intro i; rw [Matrix.outWeight_def, Matrix.inWeight_def, Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases i <;> simp [W]
    · intro i j
      have h01 : W.supportDigraph.Adj 0 1 := by simp [W]
      have h10 : W.supportDigraph.Adj 1 0 := by simp [W]
      fin_cases i <;> fin_cases j
      exacts [.refl, .single h01, .single h10, .refl]
  have hexp₁ : Filter.Tendsto (fun t : ℝ ↦ Real.exp (r₁ * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg hr₁_neg Filter.tendsto_id)
  have hexp₂ : Filter.Tendsto (fun t : ℝ ↦ Real.exp (r₂ * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg hr₂_neg Filter.tendsto_id)
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds 0) := by
    simpa [u] using (hexp₁.const_mul c₁).add (hexp₂.const_mul c₂)
  have hv_lim : Filter.Tendsto v Filter.atTop (nhds 0) := by
    simpa [v] using (hexp₁.sub hexp₂).const_mul (-(4 / s))
  refine ⟨hW_adm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · intro _
    refine ⟨convex_univ, fun a _ b _ hab c d hc hd hcd ↦ ?_⟩
    have hdiff : c * (a ^ 2 / 2) + d * (b ^ 2 / 2) - (c * a + d * b) ^ 2 / 2 =
        (c * d / 2) * (a - b) ^ 2 := by
      have h1 : 1 - (c + d) = 0 := by linarith
      linear_combination (c * a ^ 2 / 2 + d * b ^ 2 / 2) * h1
    have hpos : 0 < (c * d / 2) * (a - b) ^ 2 :=
      mul_pos (div_pos (mul_pos hc hd) two_pos) (sq_pos_of_ne_zero (sub_ne_zero.mpr hab))
    simpa [smul_eq_mul] using sub_pos.mp (hdiff ▸ hpos)
  · intro _ x₀
    simpa using (hasDerivAt_pow 2 x₀).div_const (2 : ℝ)
  · intro x₀
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    nlinarith [sq_nonneg x₀]
  · intro i
    fin_cases i
    · change -(v 0) = 0; simp [v]
    · change v 0 = 0; simp [v]
  · have hu0 : u 0 = 1 := by
      have hc : c₁ + c₂ = 1 := by dsimp [c₁, c₂]; field_simp [hs_pos.ne']; ring
      simp only [u, mul_zero, Real.exp_zero, mul_one]; exact hc
    change 10 - u 0 ≠ 10 + u 0
    rw [hu0]; norm_num
  · refine ⟨fun i t ↦ ?_, fun i t ↦ ?_⟩
    · fin_cases i
      · change HasDerivAt (fun s ↦ 10 - u s) _ t
        convert (hu_deriv t).const_sub 10 using 1
        simp [Fin.sum_univ_two, W]; ring
      · change HasDerivAt (fun s ↦ 10 + u s) _ t
        convert (hu_deriv t).const_add 10 using 1
        simp [Fin.sum_univ_two, W]; ring
    · fin_cases i
      · refine ⟨-(-u t - (1 / 4 : ℝ) * v t), (hu_deriv t).const_sub 10, ?_⟩
        change HasDerivAt (fun s ↦ -v s) _ t
        convert (hv_deriv t).neg using 1
        simp [Fin.sum_univ_two, W]; ring
      · refine ⟨-u t - (1 / 4 : ℝ) * v t, (hu_deriv t).const_add 10, ?_⟩
        change HasDerivAt v _ t
        convert hv_deriv t using 1
        simp [Fin.sum_univ_two, W]; ring
  · intro i
    fin_cases i
    · change Filter.Tendsto (fun t ↦ 10 - u t) Filter.atTop (nhds 10)
      simpa using (tendsto_const_nhds (x := (10 : ℝ))).sub hu_lim
    · change Filter.Tendsto (fun t ↦ 10 + u t) Filter.atTop (nhds 10)
      simpa using (tendsto_const_nhds (x := (10 : ℝ))).add hu_lim
  · intro i
    fin_cases i
    · change Filter.Tendsto (fun t ↦ -v t) Filter.atTop (nhds 0)
      simpa using hv_lim.neg
    · exact hv_lim

end ContinuousTimeDynamics

end Papers.arxiv_2311_07939
