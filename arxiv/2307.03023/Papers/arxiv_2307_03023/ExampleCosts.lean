module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Nenna, Paul Pegon, "Convergence rate
   of entropy-regularized multi-marginal optimal transport costs", arXiv:2307.03023v1,
   https://arxiv.org/abs/2307.03023, DOI: https://doi.org/10.4153/s0008414x24000257. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03023.LowerBound

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Euclidean.Volume.Measure
import TauCeti.Analysis.InnerProductSpace.SquaredDistance

/-!
# Section 5 Cost Functions, Exact Signatures, Barycenter Counterexample & Unit-Ball Measure

This module formalizes Section 5 (`\label{sec:examples}`, Examples 5.1–5.4) of Nenna and Pegon
(2024), *Convergence rate of entropy-regularized multi-marginal optimal transport costs*:

* **Two-marginal `(PS(κ))` bridge (`positiveSignatureCondition_two_marginals`)**: deduces
  `PositiveSignatureCondition N 2 d X c κ` from local $C^2$ chart rank bounds
  `κ ≤ rank(D^2_{y_0 y_1} cChart)` via `signature_two_marginals`, together with the global
  Euclidean specialization `positiveSignatureCondition_two_marginals_univ` (Examples 5.1–5.2).
* **Cost definitions & algebraic identities**: `negativeHarmonicCost`, `gangboSwiechCost`,
  `weightedBarycenterCost`, and `unweightedBarycenterCost`, together with `norm_sum_sq_eq`,
  `gangboSwiechCost_eq_sum_lt`, `gangboSwiechCost_eq_sub_norm_sum_sq`,
  `weightedBarycenterCost_eq_pairwise`, `weightedBarycenterCost_eq_sub_norm_sq`, and the uniform
  weight identities `weightedBarycenterCost_uniform_eq` and `unweightedBarycenterCost_uniform_eq`.
* **Unified subspace decomposition & exact signatures**: `diagInj` and `weightedSumProj` yield
  `IsCompl (LinearMap.range (diagInj m d)) (LinearMap.ker (weightedSumProj m d w))` of dimensions
  `d` and `(m - 1) * d` whenever `∑ i, w i = 1`, establishing exact signatures `(d, (m - 1) * d, 0)`
  for `negativeHarmonicCost` (Example 5.3) and `((m - 1) * d, d, 0)` for `gangboSwiechCost` and
  `weightedBarycenterCost` (Example 5.4).
* **Unweighted barycenter non-equivalence & unit-ball measure witness**:
  `counterexample_unweighted_barycenter_not_equiv` proves that for `λ = (1/2, 1/4, 1/4)` on
  `(ℝ^1)^3`, `unweightedBarycenterCost λ` has distinct off-diagonal mixed Hessian blocks (`-3/4`
  and `-5/8`) and cannot be written as `a * gangboSwiechCost x + ∑ i, f_i(x_i)` for any `a : ℝ`
  and functions `f_i`; `uniformUnitBallMeasure` constructs the normalized Lebesgue measure on the
  closed unit ball in `ℝ^d` and verifies `MemLinftyHausdorff d Set.univ`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2307_03023

/-! ### Global Euclidean Charts and Two-Marginal `(PS(κ))` Bridge -/

section TwoMarginalBridge

/-- Every point `x ∈ ℝ^N` admits a local $C^2$ chart on `Set.univ` given by translation
`y ↦ y - x` on `Metric.ball x 1` with radius `R = 1`. -/
theorem isLocalC2Chart_univ {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    IsLocalC2Chart Set.univ x (Metric.ball x 1) 1 (fun y ↦ y - x) (fun z ↦ z + x) := by
  refine ⟨Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one, zero_lt_one,
    (contDiff_id.sub contDiff_const).contDiffOn,
    (contDiff_id.add contDiff_const).contDiffOn, ?_, ?_, ?_, ?_⟩
  · intro y hy
    simpa [Metric.mem_ball, dist_eq_norm] using hy.1
  · intro z hz
    exact ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hz, Set.mem_univ _⟩
  · intro y _
    exact sub_add_cancel y x
  · intro z _
    exact add_sub_cancel_right z x

private lemma fderiv_translate {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x₀ z : E} (hf : DifferentiableAt ℝ f (z + x₀)) :
    fderiv ℝ (fun w ↦ f (w + x₀)) z = fderiv ℝ f (z + x₀) := by
  have h1 : HasFDerivAt (fun w : E ↦ w + x₀) (ContinuousLinearMap.id ℝ E) z :=
    (hasFDerivAt_id z).add_const x₀
  have hcomp : HasFDerivAt (fun w : E ↦ f (w + x₀))
      ((fderiv ℝ f (z + x₀)).comp (ContinuousLinearMap.id ℝ E)) z :=
    hf.hasFDerivAt.comp z h1
  rw [hcomp.fderiv, ContinuousLinearMap.comp_id]

private lemma fderiv_fderiv_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x₀ y : E} (hf : ContDiffAt ℝ 2 f (y + x₀)) :
    fderiv ℝ (fderiv ℝ (fun w ↦ f (w + x₀))) y = fderiv ℝ (fderiv ℝ f) (y + x₀) := by
  obtain ⟨U, hU, hcU⟩ := hf.contDiffOn le_rfl (by simp)
  have hdiff_ev : ∀ᶠ w in 𝓝 (y + x₀), DifferentiableAt ℝ f w :=
    (hcU.differentiableOn (by norm_num)).eventually_differentiableAt hU
  have hev : (fun z ↦ fderiv ℝ (fun w ↦ f (w + x₀)) z) =ᶠ[𝓝 y]
      (fun z ↦ fderiv ℝ f (z + x₀)) := by
    filter_upwards [(continuous_id.add continuous_const).continuousAt.eventually hdiff_ev]
      with z hz
    exact fderiv_translate hz
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) (y + x₀) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt (by norm_num)
  rw [Filter.EventuallyEq.fderiv_eq hev]
  exact fderiv_translate hdf

private lemma uniformMixedForm_translate {m d : ℕ} (hm : 2 ≤ m)
    {c : (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin d)} (hc : ContDiffAt ℝ 2 c x) :
    uniformMixedForm (fun z ↦ c (fun k ↦ z k + x k)) (fun i ↦ x i - x i) =
      uniformMixedForm c x := by
  have h0 : (fun i : Fin m ↦ x i - x i) + x = x := by
    ext i k
    simp
  have hc' : ContDiffAt ℝ 2 c ((fun i ↦ x i - x i) + x) := h0.symm ▸ hc
  have hfun : (fun z : Fin m → EuclideanSpace ℝ (Fin d) ↦ c (fun k ↦ z k + x k)) =
      (fun w ↦ c (w + x)) := rfl
  ext v w
  rw [uniformMixedForm_apply hm, uniformMixedForm_apply hm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mixedHessianBlock_apply, hfun, fderiv_fderiv_translate hc', h0]

/-- On `X _ = Set.univ`, `PositiveSignatureCondition` follows whenever `c` is $C^2$ and
`κ ≤ formSigPos (uniformMixedForm c x)` at every point `x`. -/
theorem positiveSignatureCondition_of_univ_uniformMixedForm {m d κ : ℕ} (hm : 2 ≤ m)
    {c : (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hc : ContDiff ℝ 2 c)
    (hsig : ∀ x : Fin m → EuclideanSpace ℝ (Fin d), κ ≤ formSigPos (uniformMixedForm c x)) :
    PositiveSignatureCondition d m (fun _ ↦ d) (fun _ ↦ Set.univ) c κ := by
  intro x _
  refine ⟨fun i ↦ Metric.ball (x i) 1, fun _ ↦ 1, fun i y ↦ y - x i, fun i z ↦ z + x i,
    uniformMixedForm (fun z ↦ c (fun i ↦ z i + x i)) (fun i ↦ x i - x i),
    fun i ↦ isLocalC2Chart_univ (x i),
    uniformMixedForm_mem_convexHull hm _ _, ?_⟩
  rw [uniformMixedForm_translate hm hc.contDiffAt]
  exact hsig x

/-- **Two-marginal `(PS(κ))` bridge (Examples 5.1 & 5.2)**: if around every `x ∈ X_0 × X_1` there
exist local $C^2$ submanifold charts in which `cChart` is $C^2$ and the mixed second derivative
`D^2_{y_0 y_1} cChart` has rank at least `κ`, then `PositiveSignatureCondition N 2 d X c κ`
holds. -/
theorem positiveSignatureCondition_two_marginals {N : ℕ} {d : Fin 2 → ℕ}
    {X : Fin 2 → Set (EuclideanSpace ℝ (Fin N))}
    {c : (Fin 2 → EuclideanSpace ℝ (Fin N)) → ℝ} {κ : ℕ}
    (h : ∀ x : Fin 2 → EuclideanSpace ℝ (Fin N), (∀ i, x i ∈ X i) →
      ∃ (W : Fin 2 → Set (EuclideanSpace ℝ (Fin N)))
        (R : Fin 2 → ℝ)
        (ψ : ∀ i : Fin 2, EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (d i)))
        (ψ_inv : ∀ i : Fin 2, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin N)),
        (∀ i, IsLocalC2Chart (X i) (x i) (W i) (R i) (ψ i) (ψ_inv i)) ∧
        ContDiffAt ℝ 2 (fun y ↦ c (fun i ↦ ψ_inv i (y i))) (fun i ↦ ψ i (x i)) ∧
        κ ≤ Module.finrank ℝ (LinearMap.range
          (mixedHessianBlock (fun y ↦ c (fun i ↦ ψ_inv i (y i))) (fun i ↦ ψ i (x i)) 0 1))) :
    PositiveSignatureCondition N 2 d X c κ := by
  intro x hx
  obtain ⟨W, R, ψ, ψ_inv, hchart, hc2, hrank⟩ := h x hx
  let cChart := fun y : ∀ i : Fin 2, EuclideanSpace ℝ (Fin (d i)) ↦ c (fun i ↦ ψ_inv i (y i))
  let y₀ : ∀ i : Fin 2, EuclideanSpace ℝ (Fin (d i)) := fun i ↦ ψ i (x i)
  have hg : inConvexHullMixedForms cChart y₀ (uniformMixedForm cChart y₀) :=
    uniformMixedForm_mem_convexHull le_rfl cChart y₀
  obtain ⟨hpos, _, _⟩ := signature_two_marginals hc2 hg
  exact ⟨W, R, ψ, ψ_inv, uniformMixedForm cChart y₀, hchart, hg, hrank.trans_eq hpos.symm⟩

/-- Global Euclidean specialization of `positiveSignatureCondition_two_marginals` when
`X _ = Set.univ`. -/
theorem positiveSignatureCondition_two_marginals_univ {N : ℕ}
    {c : (Fin 2 → EuclideanSpace ℝ (Fin N)) → ℝ} {κ : ℕ}
    (hc : ContDiff ℝ 2 c)
    (hrank : ∀ x : Fin 2 → EuclideanSpace ℝ (Fin N),
      κ ≤ Module.finrank ℝ (LinearMap.range (mixedHessianBlock c x 0 1))) :
    PositiveSignatureCondition N 2 (fun _ ↦ N) (fun _ ↦ Set.univ) c κ := by
  refine positiveSignatureCondition_of_univ_uniformMixedForm le_rfl hc fun x ↦ ?_
  obtain ⟨hpos, _, _⟩ :=
    signature_two_marginals hc.contDiffAt (uniformMixedForm_mem_convexHull le_rfl c x)
  exact (hrank x).trans_eq hpos.symm

end TwoMarginalBridge

/-! ### Section 5 Cost Functions and Algebraic Equivalences -/

section CostDefinitions

/-- Negative harmonic / sum-potential cost `c(x_1, …, x_m) = h(∑_{i=1}^m x_i)` (Example 5.3). -/
@[expose] def negativeHarmonicCost {m d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  h (∑ i : Fin m, x i)

/-- Definitional unfolding of `negativeHarmonicCost`. -/
theorem negativeHarmonicCost_def {m d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    negativeHarmonicCost (m := m) (d := d) h = fun x ↦ h (∑ i : Fin m, x i) :=
  rfl

/-- Evaluates `negativeHarmonicCost` at a tuple `x`. -/
@[simp]
theorem negativeHarmonicCost_apply {m d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    negativeHarmonicCost h x = h (∑ i : Fin m, x i) :=
  rfl

/-- Parallelogram-type identity relating `‖∑_i x_i‖^2`, `∑_i ‖x_i‖^2`, and pairwise squared
distances `∑_{i,j} ‖x_i - x_j‖^2`. -/
theorem norm_sum_sq_eq {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    ‖∑ i : Fin m, x i‖ ^ 2 =
      (m : ℝ) * ∑ i : Fin m, ‖x i‖ ^ 2 -
        (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, ‖x i - x j‖ ^ 2 := by
  have h1 : ‖∑ i : Fin m, x i‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin m, inner ℝ (x i) (x j) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
  have h2 : ∑ i : Fin m, ∑ j : Fin m, ‖x i - x j‖ ^ 2 =
      2 * (m : ℝ) * ∑ i : Fin m, ‖x i‖ ^ 2 -
        2 * ∑ i : Fin m, ∑ j : Fin m, inner ℝ (x i) (x j) := by
    have hexp : ∀ i j : Fin m,
        ‖x i - x j‖ ^ 2 = ‖x i‖ ^ 2 - 2 * inner ℝ (x i) (x j) + ‖x j‖ ^ 2 :=
      fun i j ↦ norm_sub_sq_real (x i) (x j)
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  linarith

/-- The Gangbo–Święch multi-marginal cost `(1 / 2) ∑_{i, j} ‖x_i - x_j‖^2` (Example 5.4). -/
@[expose] def gangboSwiechCost {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, ‖x i - x j‖ ^ 2

/-- Definitional unfolding of `gangboSwiechCost`. -/
theorem gangboSwiechCost_def {m d : ℕ} :
    gangboSwiechCost (m := m) (d := d) =
      fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, ‖x i - x j‖ ^ 2 :=
  rfl

/-- Evaluates `gangboSwiechCost` at a tuple `x`. -/
@[simp]
theorem gangboSwiechCost_apply {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    gangboSwiechCost x = (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, ‖x i - x j‖ ^ 2 :=
  rfl

/-- Rewrites `gangboSwiechCost` as the ordered pair sum `∑_{i < j} ‖x_i - x_j‖^2`. -/
theorem gangboSwiechCost_eq_sum_lt {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    gangboSwiechCost x =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), ‖x i - x j‖ ^ 2 := by
  rw [gangboSwiechCost_apply]
  have hsplit : ∀ i : Fin m,
      (∑ j : Fin m, ‖x i - x j‖ ^ 2) =
        (∑ j : Fin m, if i < j then ‖x i - x j‖ ^ 2 else 0) +
          (∑ j : Fin m, if j < i then ‖x i - x j‖ ^ 2 else 0) := by
    intro i
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, lt_asymm hij]
    · simp
    · simp [hji, lt_asymm hji]
  have hsymm :
      (∑ i : Fin m, ∑ j : Fin m, if j < i then ‖x i - x j‖ ^ 2 else 0) =
        ∑ i : Fin m, ∑ j : Fin m, if i < j then ‖x i - x j‖ ^ 2 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_sub_rev]
  simp_rw [hsplit, Finset.sum_add_distrib, hsymm, ← Finset.sum_filter]
  ring

/-- Rewrites `gangboSwiechCost` as `m ∑_i ‖x_i‖^2 - ‖∑_i x_i‖^2`. -/
theorem gangboSwiechCost_eq_sub_norm_sum_sq {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    gangboSwiechCost x = (m : ℝ) * ∑ i : Fin m, ‖x i‖ ^ 2 - ‖∑ i : Fin m, x i‖ ^ 2 := by
  rw [gangboSwiechCost_apply, norm_sum_sq_eq x]
  ring

/-- Nonnegativity of `gangboSwiechCost`. -/
theorem gangboSwiechCost_nonneg {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    0 ≤ gangboSwiechCost x := by
  rw [gangboSwiechCost_apply]
  positivity

/-- Smoothness (`ContDiff ℝ n`) of `gangboSwiechCost`. -/
theorem contDiff_gangboSwiechCost {m d : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (gangboSwiechCost (m := m) (d := d)) := by
  rw [gangboSwiechCost_def]
  have hcoord : ∀ i : Fin m,
      ContDiff ℝ n (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦ x i) :=
    fun i ↦ contDiff_apply ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) i
  exact contDiff_const.mul
    (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ContDiff.norm_sq ℝ ((hcoord i).sub (hcoord j)))

/-- Weighted Euclidean barycenter cost `∑_{i=1}^m λ_i ‖x_i - ∑_{j=1}^m λ_j x_j‖^2`
(Agueh–Carlier Wasserstein barycenter cost in Example 5.4). -/
@[expose] def weightedBarycenterCost {m d : ℕ} (lam : Fin m → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin m, lam i * ‖x i - ∑ j : Fin m, lam j • x j‖ ^ 2

/-- Definitional unfolding of `weightedBarycenterCost`. -/
theorem weightedBarycenterCost_def {m d : ℕ} (lam : Fin m → ℝ) :
    weightedBarycenterCost (d := d) lam =
      fun x ↦ ∑ i : Fin m, lam i * ‖x i - ∑ j : Fin m, lam j • x j‖ ^ 2 :=
  rfl

/-- Evaluates `weightedBarycenterCost` at a tuple `x`. -/
@[simp]
theorem weightedBarycenterCost_apply {m d : ℕ} (lam : Fin m → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    weightedBarycenterCost lam x =
      ∑ i : Fin m, lam i * ‖x i - ∑ j : Fin m, lam j • x j‖ ^ 2 :=
  rfl

/-- Variance expansion `∑_i λ_i ‖x_i - ∑_j λ_j x_j‖^2 = ∑_i λ_i ‖x_i‖^2 - ‖∑_i λ_i x_i‖^2`
when `∑_i λ_i = 1`. -/
theorem weightedBarycenterCost_eq_sub_norm_sq {m d : ℕ} {lam : Fin m → ℝ}
    (hlam : ∑ i : Fin m, lam i = 1) (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    weightedBarycenterCost lam x =
      ∑ i : Fin m, lam i * ‖x i‖ ^ 2 - ‖∑ i : Fin m, lam i • x i‖ ^ 2 := by
  rw [weightedBarycenterCost_apply]
  set b : EuclideanSpace ℝ (Fin d) := ∑ j : Fin m, lam j • x j
  have hexp : ∀ i : Fin m,
      lam i * ‖x i - b‖ ^ 2 =
        lam i * ‖x i‖ ^ 2 - 2 * inner ℝ (lam i • x i) b + lam i * ‖b‖ ^ 2 := by
    intro i
    rw [norm_sub_sq_real, inner_smul_left, RCLike.conj_to_real]
    ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin m, 2 * inner ℝ (lam i • x i) b) = 2 * ‖b‖ ^ 2 := by
    rw [← Finset.mul_sum, ← sum_inner, real_inner_self_eq_norm_sq]
  have h2 : (∑ i : Fin m, lam i * ‖b‖ ^ 2) = ‖b‖ ^ 2 := by
    rw [← Finset.sum_mul, hlam, one_mul]
  rw [h1, h2]
  ring

/-- Pairwise distance expansion
`∑_i λ_i ‖x_i - ∑_j λ_j x_j‖^2 = (1 / 2) ∑_{i,j} λ_i λ_j ‖x_i - x_j‖^2` when `∑_i λ_i = 1`. -/
theorem weightedBarycenterCost_eq_pairwise {m d : ℕ} {lam : Fin m → ℝ}
    (hlam : ∑ i : Fin m, lam i = 1) (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    weightedBarycenterCost lam x =
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, lam i * lam j * ‖x i - x j‖ ^ 2 := by
  rw [weightedBarycenterCost_eq_sub_norm_sq hlam x]
  set b : EuclideanSpace ℝ (Fin d) := ∑ j : Fin m, lam j • x j
  have hexp : ∀ i j : Fin m,
      lam i * lam j * ‖x i - x j‖ ^ 2 =
        lam i * ‖x i‖ ^ 2 * lam j - 2 * inner ℝ (lam i • x i) (lam j • x j) +
          lam i * (lam j * ‖x j‖ ^ 2) := by
    intro i j
    simp only [norm_sub_sq_real, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hlam, mul_one, one_mul]
  have hinner :
      (∑ i : Fin m, ∑ j : Fin m, inner ℝ (lam i • x i) (lam j • x j)) = ‖b‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
  rw [hinner]
  ring

/-- For uniform weights `λ_i = 1 / m`, `weightedBarycenterCost` equals
`(1 / m^2) * gangboSwiechCost`. -/
theorem weightedBarycenterCost_uniform_eq {m d : ℕ} {lam : Fin m → ℝ}
    (hlam : ∀ i : Fin m, lam i = 1 / (m : ℝ)) (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    weightedBarycenterCost lam x = (1 / (m : ℝ) ^ 2) * gangboSwiechCost x := by
  by_cases hm : m = 0
  · subst hm
    simp [weightedBarycenterCost_apply, gangboSwiechCost_apply]
  · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hsum : ∑ i : Fin m, lam i = 1 := by
      simp [hlam, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hm_ne]
    rw [weightedBarycenterCost_eq_pairwise hsum x, gangboSwiechCost_apply]
    simp_rw [hlam, ← Finset.mul_sum]
    ring

/-- Nonnegativity of `weightedBarycenterCost` under nonnegative weights `0 ≤ λ_i`. -/
theorem weightedBarycenterCost_nonneg {m d : ℕ} {lam : Fin m → ℝ}
    (hlam : ∀ i : Fin m, 0 ≤ lam i) (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    0 ≤ weightedBarycenterCost lam x := by
  rw [weightedBarycenterCost_apply]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i) (sq_nonneg _)

/-- Smoothness (`ContDiff ℝ n`) of `weightedBarycenterCost lam`. -/
theorem contDiff_weightedBarycenterCost {m d : ℕ} {n : WithTop ℕ∞} (lam : Fin m → ℝ) :
    ContDiff ℝ n (weightedBarycenterCost (d := d) lam) := by
  rw [weightedBarycenterCost_def]
  have hcoord : ∀ i : Fin m,
      ContDiff ℝ n (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦ x i) :=
    fun i ↦ contDiff_apply ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) i
  exact ContDiff.sum fun i _ ↦
    contDiff_const.mul
      (ContDiff.norm_sq ℝ
        ((hcoord i).sub (ContDiff.sum fun j _ ↦ (hcoord j).const_smul (lam j))))

/-- Unweighted Euclidean barycenter sum `∑_{i=1}^m ‖x_i - ∑_{j=1}^m λ_j x_j‖^2`. -/
@[expose] def unweightedBarycenterCost {m d : ℕ} (lam : Fin m → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin m, ‖x i - ∑ j : Fin m, lam j • x j‖ ^ 2

/-- Definitional unfolding of `unweightedBarycenterCost`. -/
theorem unweightedBarycenterCost_def {m d : ℕ} (lam : Fin m → ℝ) :
    unweightedBarycenterCost (d := d) lam =
      fun x ↦ ∑ i : Fin m, ‖x i - ∑ j : Fin m, lam j • x j‖ ^ 2 :=
  rfl

/-- Evaluates `unweightedBarycenterCost` at a tuple `x`. -/
@[simp]
theorem unweightedBarycenterCost_apply {m d : ℕ} (lam : Fin m → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    unweightedBarycenterCost lam x =
      ∑ i : Fin m, ‖x i - ∑ j : Fin m, lam j • x j‖ ^ 2 :=
  rfl

/-- For uniform weights `λ_i = 1 / m`, `unweightedBarycenterCost` equals
`(1 / m) * gangboSwiechCost`. -/
theorem unweightedBarycenterCost_uniform_eq {m d : ℕ} {lam : Fin m → ℝ}
    (hlam : ∀ i : Fin m, lam i = 1 / (m : ℝ)) (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    unweightedBarycenterCost lam x = (1 / (m : ℝ)) * gangboSwiechCost x := by
  by_cases hm : m = 0
  · subst hm
    simp [unweightedBarycenterCost_apply, gangboSwiechCost_apply]
  · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hrel : unweightedBarycenterCost lam x = (m : ℝ) * weightedBarycenterCost lam x := by
      rw [unweightedBarycenterCost_apply, weightedBarycenterCost_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hlam i]
      field_simp [hm_ne]
    rw [hrel, weightedBarycenterCost_uniform_eq hlam x]
    field_simp [hm_ne]

/-- Nonnegativity of `unweightedBarycenterCost`. -/
theorem unweightedBarycenterCost_nonneg {m d : ℕ} (lam : Fin m → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    0 ≤ unweightedBarycenterCost lam x := by
  rw [unweightedBarycenterCost_apply]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Smoothness (`ContDiff ℝ n`) of `unweightedBarycenterCost lam`. -/
theorem contDiff_unweightedBarycenterCost {m d : ℕ} {n : WithTop ℕ∞} (lam : Fin m → ℝ) :
    ContDiff ℝ n (unweightedBarycenterCost (d := d) lam) := by
  rw [unweightedBarycenterCost_def]
  have hcoord : ∀ i : Fin m,
      ContDiff ℝ n (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦ x i) :=
    fun i ↦ contDiff_apply ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) i
  exact ContDiff.sum fun i _ ↦
    ((hcoord i).sub (ContDiff.sum fun j _ ↦ (hcoord j).const_smul (lam j))).norm_sq ℝ

end CostDefinitions

/-! ### Unified Subspace Decomposition and Exact Signatures (Examples 5.3 & 5.4) -/

section SubspaceAndSignatures

/-- Diagonal embedding `u ↦ (u, …, u)` of `ℝ^d` into `(ℝ^d)^m`. -/
@[expose] def diagInj (m d : ℕ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] TangentProd (fun _ : Fin m ↦ d) where
  toFun u := WithLp.toLp 2 (fun ik : Σ _ : Fin m, Fin d ↦ u.ofLp ik.2)
  map_add' _ _ := by ext ⟨_, _⟩; rfl
  map_smul' _ _ := by ext ⟨_, _⟩; rfl

/-- Definitional unfolding of `diagInj`. -/
theorem diagInj_def (m d : ℕ) :
    diagInj m d =
      { toFun := fun u ↦ WithLp.toLp 2 (fun ik : Σ _ : Fin m, Fin d ↦ u.ofLp ik.2)
        map_add' := fun _ _ ↦ by ext ⟨_, _⟩; rfl
        map_smul' := fun _ _ ↦ by ext ⟨_, _⟩; rfl } :=
  rfl

/-- Every coordinate block of `diagInj m d u` equals `u`. -/
@[simp]
theorem tangentBlockProj_diagInj (m d : ℕ) (i : Fin m) (u : EuclideanSpace ℝ (Fin d)) :
    tangentBlockProj (fun _ : Fin m ↦ d) i (diagInj m d u) = u := by
  ext k
  rfl

/-- Weighted sum projection `v ↦ ∑_{i=1}^m w_i v_i` from `(ℝ^d)^m` to `ℝ^d`. -/
@[expose] def weightedSumProj (m d : ℕ) (w : Fin m → ℝ) :
    TangentProd (fun _ : Fin m ↦ d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun v := ∑ i : Fin m, w i • tangentBlockProj (fun _ : Fin m ↦ d) i v
  map_add' v₁ v₂ := by simp only [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' r v := by simp only [map_smul, smul_comm r, Finset.smul_sum, RingHom.id_apply]

/-- Definitional unfolding of `weightedSumProj`. -/
theorem weightedSumProj_def (m d : ℕ) (w : Fin m → ℝ) :
    weightedSumProj m d w =
      { toFun := fun v ↦ ∑ i : Fin m, w i • tangentBlockProj (fun _ : Fin m ↦ d) i v
        map_add' := fun v₁ v₂ ↦ by simp only [map_add, smul_add, Finset.sum_add_distrib]
        map_smul' := fun r v ↦ by
          simp only [map_smul, smul_comm r, Finset.smul_sum, RingHom.id_apply] } :=
  rfl

/-- Evaluates `weightedSumProj m d w` on a tangent vector `v`. -/
@[simp]
theorem weightedSumProj_apply (m d : ℕ) (w : Fin m → ℝ) (v : TangentProd (fun _ : Fin m ↦ d)) :
    weightedSumProj m d w v = ∑ i : Fin m, w i • tangentBlockProj (fun _ : Fin m ↦ d) i v :=
  rfl

/-- When `∑_i w_i = 1`, `weightedSumProj m d w` is a left inverse to `diagInj m d`. -/
theorem weightedSumProj_diagInj {m d : ℕ} {w : Fin m → ℝ} (hw : ∑ i : Fin m, w i = 1)
    (u : EuclideanSpace ℝ (Fin d)) :
    weightedSumProj m d w (diagInj m d u) = u := by
  simp [weightedSumProj_apply, ← Finset.sum_smul, hw]

/-- Complementary splitting `(ℝ^d)^m = range(diagInj m d) ⊕ ker(weightedSumProj m d w)` whenever
`∑_i w_i = 1`. -/
theorem isCompl_range_diagInj_ker_weightedSumProj {m d : ℕ} {w : Fin m → ℝ}
    (hw : ∑ i : Fin m, w i = 1) :
    IsCompl (LinearMap.range (diagInj m d)) (LinearMap.ker (weightedSumProj m d w)) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨?_, ?_⟩
  · rw [Submodule.eq_bot_iff]
    rintro v ⟨⟨u, rfl⟩, hker⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, weightedSumProj_diagInj hw] at hker
    subst hker
    simp
  · rw [eq_top_iff]
    intro v _
    let u := weightedSumProj m d w v
    have hv : v = diagInj m d u + (v - diagInj m d u) := (add_sub_cancel _ v).symm
    rw [hv]
    refine Submodule.add_mem_sup ⟨u, rfl⟩ ?_
    rw [LinearMap.mem_ker, map_sub, weightedSumProj_diagInj hw, sub_self]

/-- The diagonal subspace `range(diagInj m d)` has dimension `d` whenever `1 ≤ m`. -/
theorem finrank_range_diagInj {m d : ℕ} (hm : 1 ≤ m) :
    Module.finrank ℝ (LinearMap.range (diagInj m d)) = d := by
  have hinj : Function.Injective (diagInj m d) := by
    intro u₁ u₂ h
    let i₀ : Fin m := ⟨0, hm⟩
    have := congrArg (tangentBlockProj (fun _ : Fin m ↦ d) i₀) h
    simpa using this
  rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace, Fintype.card_fin]

/-- The zero-weighted-sum subspace `ker(weightedSumProj m d w)` has dimension `(m - 1) * d` whenever
`1 ≤ m` and `∑_i w_i = 1`. -/
theorem finrank_ker_weightedSumProj {m d : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : ∑ i : Fin m, w i = 1) :
    Module.finrank ℝ (LinearMap.ker (weightedSumProj m d w)) = (m - 1) * d := by
  have hsum := LinearMap.finrank_range_add_finrank_ker (weightedSumProj m d w)
  have hrange : LinearMap.range (weightedSumProj m d w) = ⊤ :=
    LinearMap.range_eq_top.mpr fun u ↦ ⟨diagInj m d u, weightedSumProj_diagInj hw u⟩
  rw [hrange, finrank_top, finrank_euclideanSpace, Fintype.card_fin, finrank_tangentProd] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hm_eq : m * d = d + (m - 1) * d := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
    simp [Nat.succ_mul]
    omega
  omega

private lemma fderiv_fderiv_comp_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} (hf : ContDiff ℝ 2 f) (L : E →L[ℝ] F) (y a b : E) :
    fderiv ℝ (fderiv ℝ (fun x ↦ f (L x))) y a b =
      fderiv ℝ (fderiv ℝ f) (L y) (L a) (L b) := by
  have hg : ContDiff ℝ 2 (fun x ↦ f (L x)) := hf.comp L.contDiff
  have h1_eq : ∀ z : E, fderiv ℝ (fun x ↦ f (L x)) z = (fderiv ℝ f (L z)).comp L := fun z ↦
    ((hf.differentiable (by norm_num) (L z)).hasFDerivAt.comp z L.hasFDerivAt).fderiv
  have hd1 : HasFDerivAt (fun z ↦ fderiv ℝ (fun x ↦ f (L x)) z b)
      ((ContinuousLinearMap.apply ℝ ℝ b).comp (fderiv ℝ (fderiv ℝ (fun x ↦ f (L x))) y)) y :=
    (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp y
      ((hg.fderiv_right (m := 1) le_rfl).differentiable (by norm_num) y).hasFDerivAt
  have hd2 : HasFDerivAt (fun z ↦ fderiv ℝ f (L z) (L b))
      ((ContinuousLinearMap.apply ℝ ℝ (L b)).comp ((fderiv ℝ (fderiv ℝ f) (L y)).comp L)) y :=
    (ContinuousLinearMap.apply ℝ ℝ (L b)).hasFDerivAt.comp y
      (((hf.fderiv_right (m := 1) le_rfl).differentiable (by norm_num) (L y)).hasFDerivAt.comp
        y L.hasFDerivAt)
  have hfun : (fun z ↦ fderiv ℝ (fun x ↦ f (L x)) z b) = (fun z ↦ fderiv ℝ f (L z) (L b)) := by
    ext z
    rw [h1_eq z, ContinuousLinearMap.comp_apply]
  rw [hfun] at hd1
  exact DFunLike.congr_fun (hd1.unique hd2) a

private lemma fderiv_fderiv_sum {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ι → E → ℝ) (hg : ∀ k, ContDiff ℝ 2 (g k)) (y a b : E) :
    fderiv ℝ (fderiv ℝ (fun x ↦ ∑ k, g k x)) y a b =
      ∑ k, fderiv ℝ (fderiv ℝ (g k)) y a b := by
  have hd1 : ∀ z : E, fderiv ℝ (fun x ↦ ∑ k, g k x) z = ∑ k, fderiv ℝ (g k) z := fun z ↦
    fderiv_fun_sum fun k _ ↦ (hg k).differentiable (by norm_num) z
  have hd2 : fderiv ℝ (fun z ↦ ∑ k, fderiv ℝ (g k) z) y = ∑ k, fderiv ℝ (fderiv ℝ (g k)) y :=
    fderiv_fun_sum fun k _ ↦ ((hg k).fderiv_right (m := 1) le_rfl).differentiable (by norm_num) y
  have hfun : fderiv ℝ (fun x ↦ ∑ k, g k x) = fun z ↦ ∑ k, fderiv ℝ (g k) z := funext hd1
  rw [hfun, hd2, sum_apply, sum_apply]

private lemma fderiv_fderiv_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (y a b : E) :
    fderiv ℝ (fderiv ℝ (fun x ↦ f x + g x)) y a b =
      fderiv ℝ (fderiv ℝ f) y a b + fderiv ℝ (fderiv ℝ g) y a b := by
  have hd1 : ∀ z : E, fderiv ℝ (fun x ↦ f x + g x) z = fderiv ℝ f z + fderiv ℝ g z := fun z ↦
    fderiv_fun_add ((hf.differentiable (by norm_num)) z) ((hg.differentiable (by norm_num)) z)
  have hd2 : fderiv ℝ (fun z ↦ fderiv ℝ f z + fderiv ℝ g z) y =
      fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y :=
    fderiv_fun_add (((hf.fderiv_right (m := 1) le_rfl).differentiable (by norm_num)) y)
      (((hg.fderiv_right (m := 1) le_rfl).differentiable (by norm_num)) y)
  have hfun : fderiv ℝ (fun x ↦ f x + g x) = fun z ↦ fderiv ℝ f z + fderiv ℝ g z := funext hd1
  rw [hfun, hd2, add_apply, add_apply]

private lemma fderiv_fderiv_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {g : E → ℝ} (hg : ContDiff ℝ 2 g) (y a b : E) :
    fderiv ℝ (fderiv ℝ (fun x ↦ c * g x)) y a b = c * fderiv ℝ (fderiv ℝ g) y a b := by
  have hd1 : ∀ z : E, fderiv ℝ (fun x ↦ c * g x) z = c • fderiv ℝ g z := fun z ↦ by
    simpa [smul_eq_mul] using fderiv_fun_const_smul ((hg.differentiable (by norm_num)) z) c
  have hd2 : fderiv ℝ (fun z ↦ c • fderiv ℝ g z) y = c • fderiv ℝ (fderiv ℝ g) y :=
    fderiv_fun_const_smul (((hg.fderiv_right (m := 1) le_rfl).differentiable (by norm_num)) y) c
  have hfun : fderiv ℝ (fun x ↦ c * g x) = fun z ↦ c • fderiv ℝ g z := funext hd1
  rw [hfun, hd2, smul_apply, smul_apply, smul_eq_mul]

private def weightedSumCLM (m d : ℕ) (lam : Fin m → ℝ) :
    (Fin m → EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ∑ k : Fin m, lam k • x k
      map_add' := fun x y ↦ by simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by simp [smul_comm r, Finset.smul_sum] }

private lemma weightedSumCLM_single {m d : ℕ} (lam : Fin m → ℝ) (i : Fin m)
    (u : EuclideanSpace ℝ (Fin d)) :
    weightedSumCLM m d lam (Pi.single i u) = lam i • u := by
  change ∑ k : Fin m, lam k • (Pi.single i u : Fin m → EuclideanSpace ℝ (Fin d)) k = lam i • u
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [Pi.single_eq_of_ne hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma mixedHessianBlock_negativeHarmonicCost {m d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) (i j : Fin m)
    (u w : EuclideanSpace ℝ (Fin d)) :
    mixedHessianBlock (negativeHarmonicCost h) y i j u w =
      fderiv ℝ (fderiv ℝ h) (∑ k : Fin m, y k) u w := by
  let L := weightedSumCLM m d (fun _ ↦ 1)
  have hcost : negativeHarmonicCost h = fun x ↦ h (L x) := by
    ext x
    simp [negativeHarmonicCost_apply, L, weightedSumCLM]
  have hLy : L y = ∑ k : Fin m, y k := by
    simp [L, weightedSumCLM]
  have hLi : L (Pi.single i u) = u := by
    simpa [L] using weightedSumCLM_single (fun _ : Fin m ↦ (1 : ℝ)) i u
  have hLj : L (Pi.single j w) = w := by
    simpa [L] using weightedSumCLM_single (fun _ : Fin m ↦ (1 : ℝ)) j w
  rw [mixedHessianBlock_apply, hcost, fderiv_fderiv_comp_clm hh L y, hLy, hLi, hLj]

private lemma mixedHessianBlock_weightedBarycenterCost {m d : ℕ}
    {lam : Fin m → ℝ} (hlam : ∑ k : Fin m, lam k = 1)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) {i j : Fin m} (hij : i ≠ j)
    (u w : EuclideanSpace ℝ (Fin d)) :
    mixedHessianBlock (weightedBarycenterCost lam) y i j u w =
      -2 * lam i * lam j * inner ℝ u w := by
  let L := weightedSumCLM m d lam
  have hcost : weightedBarycenterCost lam =
      fun x ↦ (∑ k : Fin m, lam k * ‖x k‖ ^ 2) + (-1 : ℝ) * ‖L x‖ ^ 2 := by
    ext x
    rw [weightedBarycenterCost_eq_sub_norm_sq hlam x]
    simp [L, weightedSumCLM, sub_eq_add_neg]
  have hcoord : ∀ k : Fin m,
      ContDiff ℝ 2 (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦ x k) :=
    fun k ↦ contDiff_apply ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) k
  have hnorm_sq : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) :=
    contDiff_norm_sq ℝ
  have h1 : ContDiff ℝ 2 (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦
      ∑ k : Fin m, lam k * ‖x k‖ ^ 2) :=
    ContDiff.sum fun k _ ↦ contDiff_const.mul ((hcoord k).norm_sq ℝ)
  have h2 : ContDiff ℝ 2 (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ) * ‖L x‖ ^ 2) :=
    contDiff_const.mul (L.contDiff.norm_sq ℝ)
  have hterm1 :
      fderiv ℝ (fderiv ℝ (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦
        ∑ k : Fin m, lam k * ‖x k‖ ^ 2)) y (Pi.single i u) (Pi.single j w) = 0 := by
    rw [fderiv_fderiv_sum (fun k (x : Fin m → EuclideanSpace ℝ (Fin d)) ↦ lam k * ‖x k‖ ^ 2)
      fun k ↦ contDiff_const.mul ((hcoord k).norm_sq ℝ)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [fderiv_fderiv_const_mul _ ((hcoord k).norm_sq ℝ)]
    let Pk : (Fin m → EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearMap.proj (R := ℝ) k
    have hpk : (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦ ‖x k‖ ^ 2) = fun x ↦ ‖Pk x‖ ^ 2 := rfl
    rw [hpk, fderiv_fderiv_comp_clm hnorm_sq Pk, TauCeti.fderiv_fderiv_norm_sq_apply]
    by_cases hki : k = i
    · subst hki
      simp [Pk, Pi.single_eq_of_ne hij]
    · simp [Pk, Pi.single_eq_of_ne hki]
  have hterm2 :
      fderiv ℝ (fderiv ℝ (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ) * ‖L x‖ ^ 2))
        y (Pi.single i u) (Pi.single j w) = -2 * lam i * lam j * inner ℝ u w := by
    rw [fderiv_fderiv_const_mul _ (L.contDiff.norm_sq ℝ),
      fderiv_fderiv_comp_clm hnorm_sq L, TauCeti.fderiv_fderiv_norm_sq_apply]
    simp only [L, weightedSumCLM_single, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    ring
  rw [mixedHessianBlock_apply, hcost, fderiv_fderiv_add h1 h2, hterm1, hterm2]
  ring

private lemma uniformMixedForm_const_mul {m d : ℕ} (hm : 2 ≤ m) (a : ℝ)
    {c : (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ} (hc : ContDiff ℝ 2 c)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    uniformMixedForm (fun x ↦ a * c x) y = a • uniformMixedForm c y := by
  ext v w
  rw [uniformMixedForm_apply hm]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [uniformMixedForm_apply hm]
  have hblock : ∀ i j : Fin m,
      mixedHessianBlock (fun x ↦ a * c x) y i j
        (tangentBlockProj (fun _ ↦ d) i v) (tangentBlockProj (fun _ ↦ d) j w) =
      a * mixedHessianBlock c y i j
        (tangentBlockProj (fun _ ↦ d) i v) (tangentBlockProj (fun _ ↦ d) j w) := fun i j ↦ by
    rw [mixedHessianBlock_apply, mixedHessianBlock_apply, fderiv_fderiv_const_mul a hc]
  simp_rw [hblock, ← Finset.mul_sum]
  ring

private lemma formSigTriple_smul_of_pos {m : ℕ} {d : Fin m → ℕ}
    (g : LinearMap.BilinForm ℝ (TangentProd d)) {a : ℝ} (ha : 0 < a) :
    formSigPos (a • g) = formSigPos g ∧
      formSigNeg (a • g) = formSigNeg g ∧
      formSigZero (a • g) = formSigZero g := by
  have hq : (a • g).toQuadraticMap = a • g.toQuadraticMap := by
    ext v
    rfl
  have hp : formSigPos (a • g) = formSigPos g := by
    rw [formSigPos_def, formSigPos_def, hq]
    exact QuadraticForm.sigPos_smul_of_pos g.toQuadraticMap ha
  have hn : formSigNeg (a • g) = formSigNeg g := by
    rw [formSigNeg_def, formSigNeg_def, hq]
    exact QuadraticForm.sigNeg_smul_of_pos g.toQuadraticMap ha
  have hz : formSigZero (a • g) = formSigZero g := by
    rw [formSigZero_def, formSigZero_def, hp, hn]
  exact ⟨hp, hn, hz⟩

private lemma exists_ne_zero_block_of_ne_zero {m d : ℕ}
    {v : TangentProd (fun _ : Fin m ↦ d)} (hv : v ≠ 0) :
    ∃ i : Fin m, tangentBlockProj (fun _ : Fin m ↦ d) i v ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hv
  rw [← sum_tangentBlockInj_tangentBlockProj (fun _ : Fin m ↦ d) v]
  simp [hall]

private lemma uniformMixedForm_factor_pos {m : ℕ} (hm : 2 ≤ m) :
    0 < ((2 ^ (m - 1) - 1 : ℝ)⁻¹) * (2 ^ (m - 2) : ℝ) := by
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
    have : 1 ≤ m - 1 := by omega
    calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (m - 1) := pow_le_pow_right₀ (by norm_num) this
  have hden : 0 < (2 : ℝ) ^ (m - 1) - 1 := by linarith
  positivity

private lemma signature_of_isCompl_pos_neg {m : ℕ} {d : Fin m → ℕ}
    (g : LinearMap.BilinForm ℝ (TangentProd d))
    {A B : Subspace ℝ (TangentProd d)} (hAB : IsCompl A B)
    (hA_pos : ∀ v ∈ A, v ≠ 0 → 0 < g v v)
    (hB_neg : ∀ v ∈ B, v ≠ 0 → g v v < 0) :
    formSigPos g = Module.finrank ℝ A ∧
      formSigNeg g = Module.finrank ℝ B ∧
      formSigZero g = (∑ i : Fin m, d i) - Module.finrank ℝ A - Module.finrank ℝ B := by
  let Q := g.toQuadraticMap
  have hA_pd : (Q.restrict A).PosDef := by
    rw [QuadraticMap.PosDef]
    rintro ⟨v, hvA⟩ hv0
    exact hA_pos v hvA (fun h ↦ hv0 (Subtype.ext h))
  have hB_nonpos : ∀ v ∈ B, Q v ≤ 0 := fun v hvB ↦ by
    by_cases hv0 : v = 0
    · subst hv0; simp [Q]
    · exact (hB_neg v hvB hv0).le
  have hB_nd : ((-Q).restrict B).PosDef := by
    rw [QuadraticMap.PosDef]
    rintro ⟨v, hvB⟩ hv0
    have hlt := hB_neg v hvB (fun h ↦ hv0 (Subtype.ext h))
    simp only [QuadraticMap.restrict_apply, neg_apply, Q, LinearMap.BilinMap.toQuadraticMap_apply]
    linarith
  have hA_nonneg : ∀ v ∈ A, 0 ≤ Q v := fun v hvA ↦ by
    by_cases hv0 : v = 0
    · subst hv0; simp [Q]
    · exact (hA_pos v hvA hv0).le
  have hp : formSigPos g = Module.finrank ℝ A := by
    rw [formSigPos_def]
    exact QuadraticForm.sigPos_eq_finrank_of_isCompl_of_posDef Q hAB hA_pd hB_nonpos
  have hn : formSigNeg g = Module.finrank ℝ B := by
    rw [formSigNeg_def]
    exact QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef Q hAB.symm hB_nd hA_nonneg
  have hz : formSigZero g = (∑ i : Fin m, d i) - Module.finrank ℝ A - Module.finrank ℝ B := by
    have htot := formSigPos_add_formSigNeg_add_formSigZero g
    omega
  exact ⟨hp, hn, hz⟩

private lemma mul_eq_add_sub_one_mul {m d : ℕ} (hm : 1 ≤ m) :
    m * d = d + (m - 1) * d := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
  simp [Nat.succ_mul]
  omega

private lemma uniformMixedForm_negativeHarmonicCost_eval {m d : ℕ} (hm : 2 ≤ m)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) (v : TangentProd (fun _ : Fin m ↦ d)) :
    uniformMixedForm (negativeHarmonicCost h) y v v =
      (((2 ^ (m - 1) - 1 : ℝ)⁻¹) * (2 ^ (m - 2) : ℝ)) *
        (fderiv ℝ (fderiv ℝ h) (∑ k : Fin m, y k)
          (∑ i : Fin m, tangentBlockProj (fun _ ↦ d) i v)
          (∑ i : Fin m, tangentBlockProj (fun _ ↦ d) i v) -
          ∑ i : Fin m, fderiv ℝ (fderiv ℝ h) (∑ k : Fin m, y k)
            (tangentBlockProj (fun _ ↦ d) i v) (tangentBlockProj (fun _ ↦ d) i v)) := by
  let H := fderiv ℝ (fderiv ℝ h) (∑ k : Fin m, y k)
  rw [uniformMixedForm_apply hm]
  simp_rw [mixedHessianBlock_negativeHarmonicCost hh]
  let u : Fin m → EuclideanSpace ℝ (Fin d) := fun i ↦ tangentBlockProj (fun _ ↦ d) i v
  have htot : H (∑ i : Fin m, u i) (∑ j : Fin m, u j) =
      (∑ i : Fin m, H (u i) (u i)) +
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, H (u i) (u j) := by
    rw [← Finset.sum_add_distrib, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum, sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact (hh.contDiffAt.isSymmSndFDerivAt (by simp)).eq (u x) (u j)
  change (((2 ^ (m - 1) - 1 : ℝ)⁻¹) * (2 ^ (m - 2) : ℝ)) *
      (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, H (u i) (u j)) =
    (((2 ^ (m - 1) - 1 : ℝ)⁻¹) * (2 ^ (m - 2) : ℝ)) *
      (H (∑ i : Fin m, u i) (∑ i : Fin m, u i) - ∑ i : Fin m, H (u i) (u i))
  rw [htot]
  ring

private lemma sig_negativeHarmonicCost_at {m d : ℕ} (hm : 2 ≤ m)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h)
    (hh_pos : ∀ z u : EuclideanSpace ℝ (Fin d), u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ h) z u u)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    formSigPos (uniformMixedForm (negativeHarmonicCost h) y) = d ∧
      formSigNeg (uniformMixedForm (negativeHarmonicCost h) y) = (m - 1) * d ∧
      formSigZero (uniformMixedForm (negativeHarmonicCost h) y) = 0 := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm
    linarith
  let α : ℝ := ((2 ^ (m - 1) - 1 : ℝ)⁻¹) * (2 ^ (m - 2) : ℝ)
  have hα_pos : 0 < α := uniformMixedForm_factor_pos hm
  let s := ∑ k : Fin m, y k
  let H := fderiv ℝ (fderiv ℝ h) s
  have hH_nn : ∀ u, 0 ≤ H u u := fun u ↦ by
    by_cases hu : u = 0
    · subst hu; simp
    · exact (hh_pos s u hu).le
  let w : Fin m → ℝ := fun _ ↦ 1 / (m : ℝ)
  have hw : ∑ i : Fin m, w i = 1 := by
    simp [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hm_ne]
  let A : Subspace ℝ (TangentProd (fun _ : Fin m ↦ d)) := LinearMap.range (diagInj m d)
  let B : Subspace ℝ (TangentProd (fun _ : Fin m ↦ d)) := LinearMap.ker (weightedSumProj m d w)
  have hB_sum : ∀ v ∈ B, ∑ i : Fin m, tangentBlockProj (fun _ ↦ d) i v = 0 := by
    intro v hv
    rw [LinearMap.mem_ker, weightedSumProj_apply] at hv
    have hv' : (1 / (m : ℝ)) • ∑ i : Fin m, tangentBlockProj (fun _ ↦ d) i v = 0 := by
      simpa [w, Finset.smul_sum] using hv
    exact (smul_eq_zero.mp hv').resolve_left (one_div_ne_zero hm_ne)
  have hA_pos : ∀ v ∈ A, v ≠ 0 →
      0 < uniformMixedForm (negativeHarmonicCost h) y v v := by
    rintro _ ⟨u, rfl⟩ hv0
    have hu : u ≠ 0 := fun hu0 ↦ hv0 (by simp [hu0])
    rw [uniformMixedForm_negativeHarmonicCost_eval hm hh]
    simp only [tangentBlockProj_diagInj, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      map_nsmul, nsmul_eq_mul, smul_apply]
    have hfactor : α * ((m : ℝ) * ((m : ℝ) * H u u) - (m : ℝ) * H u u) =
        α * (m : ℝ) * ((m : ℝ) - 1) * H u u := by ring
    change α * ((m : ℝ) * ((m : ℝ) * H u u) - (m : ℝ) * H u u) > 0
    rw [hfactor]
    have hHu : 0 < H u u := hh_pos s u hu
    positivity
  have hB_neg : ∀ v ∈ B, v ≠ 0 →
      uniformMixedForm (negativeHarmonicCost h) y v v < 0 := by
    intro v hvB hv0
    obtain ⟨i₀, hi₀⟩ := exists_ne_zero_block_of_ne_zero hv0
    rw [uniformMixedForm_negativeHarmonicCost_eval hm hh, hB_sum v hvB]
    simp only [map_zero, zero_sub]
    have hsum_pos : 0 < ∑ i : Fin m, H (tangentBlockProj (fun _ ↦ d) i v)
        (tangentBlockProj (fun _ ↦ d) i v) :=
      Finset.sum_pos' (fun i _ ↦ hH_nn _) ⟨i₀, Finset.mem_univ i₀, hh_pos s _ hi₀⟩
    change α * (-(∑ i : Fin m, H (tangentBlockProj (fun _ ↦ d) i v)
      (tangentBlockProj (fun _ ↦ d) i v))) < 0
    nlinarith
  obtain ⟨hp, hn, hz⟩ := signature_of_isCompl_pos_neg
    (uniformMixedForm (negativeHarmonicCost h) y)
    (isCompl_range_diagInj_ker_weightedSumProj hw) hA_pos hB_neg
  rw [finrank_range_diagInj (by omega)] at hp hz
  rw [finrank_ker_weightedSumProj (by omega) hw] at hn hz
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hz
  have hm_eq := mul_eq_add_sub_one_mul (d := d) (by omega : 1 ≤ m)
  exact ⟨hp, hn, by omega⟩

private lemma sig_negativeHarmonicCost_concave_at {m d : ℕ} (hm : 2 ≤ m)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h)
    (hh_neg : ∀ z u : EuclideanSpace ℝ (Fin d), u ≠ 0 → fderiv ℝ (fderiv ℝ h) z u u < 0)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    formSigPos (uniformMixedForm (negativeHarmonicCost h) y) = (m - 1) * d ∧
      formSigNeg (uniformMixedForm (negativeHarmonicCost h) y) = d ∧
      formSigZero (uniformMixedForm (negativeHarmonicCost h) y) = 0 := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm
    linarith
  let α : ℝ := ((2 ^ (m - 1) - 1 : ℝ)⁻¹) * (2 ^ (m - 2) : ℝ)
  have hα_pos : 0 < α := uniformMixedForm_factor_pos hm
  let s := ∑ k : Fin m, y k
  let H := fderiv ℝ (fderiv ℝ h) s
  have hH_np : ∀ u, H u u ≤ 0 := fun u ↦ by
    by_cases hu : u = 0
    · subst hu; simp
    · exact (hh_neg s u hu).le
  let w : Fin m → ℝ := fun _ ↦ 1 / (m : ℝ)
  have hw : ∑ i : Fin m, w i = 1 := by
    simp [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hm_ne]
  let A : Subspace ℝ (TangentProd (fun _ : Fin m ↦ d)) := LinearMap.range (diagInj m d)
  let B : Subspace ℝ (TangentProd (fun _ : Fin m ↦ d)) := LinearMap.ker (weightedSumProj m d w)
  have hB_sum : ∀ v ∈ B, ∑ i : Fin m, tangentBlockProj (fun _ ↦ d) i v = 0 := by
    intro v hv
    rw [LinearMap.mem_ker, weightedSumProj_apply] at hv
    have hv' : (1 / (m : ℝ)) • ∑ i : Fin m, tangentBlockProj (fun _ ↦ d) i v = 0 := by
      simpa [w, Finset.smul_sum] using hv
    exact (smul_eq_zero.mp hv').resolve_left (one_div_ne_zero hm_ne)
  have hB_pos : ∀ v ∈ B, v ≠ 0 →
      0 < uniformMixedForm (negativeHarmonicCost h) y v v := by
    intro v hvB hv0
    obtain ⟨i₀, hi₀⟩ := exists_ne_zero_block_of_ne_zero hv0
    rw [uniformMixedForm_negativeHarmonicCost_eval hm hh, hB_sum v hvB]
    simp only [map_zero, zero_sub]
    have hsum_neg : ∑ i : Fin m, H (tangentBlockProj (fun _ ↦ d) i v)
        (tangentBlockProj (fun _ ↦ d) i v) < 0 :=
      Finset.sum_neg' (fun i _ ↦ hH_np _) ⟨i₀, Finset.mem_univ i₀, hh_neg s _ hi₀⟩
    change 0 < α * (-(∑ i : Fin m, H (tangentBlockProj (fun _ ↦ d) i v)
      (tangentBlockProj (fun _ ↦ d) i v)))
    nlinarith
  have hA_neg : ∀ v ∈ A, v ≠ 0 →
      uniformMixedForm (negativeHarmonicCost h) y v v < 0 := by
    rintro _ ⟨u, rfl⟩ hv0
    have hu : u ≠ 0 := fun hu0 ↦ hv0 (by simp [hu0])
    rw [uniformMixedForm_negativeHarmonicCost_eval hm hh]
    simp only [tangentBlockProj_diagInj, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      map_nsmul, nsmul_eq_mul, smul_apply]
    have hfactor : α * ((m : ℝ) * ((m : ℝ) * H u u) - (m : ℝ) * H u u) =
        α * (m : ℝ) * ((m : ℝ) - 1) * H u u := by ring
    change α * ((m : ℝ) * ((m : ℝ) * H u u) - (m : ℝ) * H u u) < 0
    rw [hfactor]
    have hHu : H u u < 0 := hh_neg s u hu
    nlinarith [mul_pos (mul_pos hα_pos hm_pos) hm1_pos]
  obtain ⟨hp, hn, hz⟩ := signature_of_isCompl_pos_neg
    (uniformMixedForm (negativeHarmonicCost h) y)
    (isCompl_range_diagInj_ker_weightedSumProj hw).symm hB_pos hA_neg
  rw [finrank_ker_weightedSumProj (by omega) hw] at hp hz
  rw [finrank_range_diagInj (by omega)] at hn hz
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hz
  have hm_eq := mul_eq_add_sub_one_mul (d := d) (by omega : 1 ≤ m)
  exact ⟨hp, hn, by omega⟩

/-- **Example 5.3 (Negative harmonic cost)**: for `2 ≤ m`, `h ∈ C^2(ℝ^d)` strictly convex
(`D^2 h(z) > 0` for all `z`), and `c(x_1, …, x_m) = h(∑_i x_i)`, the uniform average bilinear form
`g = uniformMixedForm c y` has signature `(d, (m - 1) * d, 0)`, and `c` satisfies `(PS(d))` on
`(ℝ^d)^m`. -/
theorem signature_negativeHarmonicCost {m d : ℕ} (hm : 2 ≤ m)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h)
    (hh_pos : ∀ z u : EuclideanSpace ℝ (Fin d), u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ h) z u u)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    let g := uniformMixedForm (negativeHarmonicCost h) y
    formSigPos g = d ∧ formSigNeg g = (m - 1) * d ∧ formSigZero g = 0 ∧
      PositiveSignatureCondition d m (fun _ ↦ d) (fun _ ↦ Set.univ) (negativeHarmonicCost h) d := by
  dsimp only
  obtain ⟨hp, hn, hz⟩ := sig_negativeHarmonicCost_at hm hh hh_pos y
  refine ⟨hp, hn, hz, ?_⟩
  have hc_c2 : ContDiff ℝ 2 (negativeHarmonicCost (m := m) (d := d) h) := by
    rw [negativeHarmonicCost_def]
    exact hh.comp (ContDiff.sum fun i _ ↦
      contDiff_apply ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) i)
  exact positiveSignatureCondition_of_univ_uniformMixedForm hm hc_c2 fun x ↦
    (sig_negativeHarmonicCost_at hm hh hh_pos x).1.ge

/-- **Example 5.4 (Strictly concave sum-potential cost)**: for `2 ≤ m`, `h ∈ C^2(ℝ^d)` strictly
concave (`D^2 h(z) < 0` for all `z`), and `c(x_1, …, x_m) = h(∑_i x_i)`, the uniform average
bilinear form `g = uniformMixedForm c y` has signature `((m - 1) * d, d, 0)`, and `c` satisfies
`(PS((m - 1) * d))` on `(ℝ^d)^m`. -/
theorem signature_negativeHarmonicCost_concave {m d : ℕ} (hm : 2 ≤ m)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h)
    (hh_neg : ∀ z u : EuclideanSpace ℝ (Fin d), u ≠ 0 → fderiv ℝ (fderiv ℝ h) z u u < 0)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    let g := uniformMixedForm (negativeHarmonicCost h) y
    formSigPos g = (m - 1) * d ∧ formSigNeg g = d ∧ formSigZero g = 0 ∧
      PositiveSignatureCondition d m (fun _ ↦ d) (fun _ ↦ Set.univ)
        (negativeHarmonicCost h) ((m - 1) * d) := by
  dsimp only
  obtain ⟨hp, hn, hz⟩ := sig_negativeHarmonicCost_concave_at hm hh hh_neg y
  refine ⟨hp, hn, hz, ?_⟩
  have hc_c2 : ContDiff ℝ 2 (negativeHarmonicCost (m := m) (d := d) h) := by
    rw [negativeHarmonicCost_def]
    exact hh.comp (ContDiff.sum fun i _ ↦
      contDiff_apply ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) i)
  exact positiveSignatureCondition_of_univ_uniformMixedForm hm hc_c2 fun x ↦
    (sig_negativeHarmonicCost_concave_at hm hh hh_neg x).1.ge

/-- **Example 5.4b (Weighted Wasserstein barycenter cost)**: for `2 ≤ m`, positive weights
`0 < λ_i` summing to `1`, and `c(x) = ∑_i λ_i ‖x_i - ∑_j λ_j x_j‖^2`, the uniform average
bilinear form `g = uniformMixedForm c y` has signature `((m - 1) * d, d, 0)`, and `c` satisfies
`(PS((m - 1) * d))` on `(ℝ^d)^m`. -/
theorem signature_weightedBarycenterCost {m d : ℕ} (hm : 2 ≤ m)
    {lam : Fin m → ℝ} (hlam_pos : ∀ i : Fin m, 0 < lam i) (hlam_sum : ∑ i : Fin m, lam i = 1)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    let g := uniformMixedForm (weightedBarycenterCost lam) y
    formSigPos g = (m - 1) * d ∧ formSigNeg g = d ∧ formSigZero g = 0 ∧
      PositiveSignatureCondition d m (fun _ ↦ d) (fun _ ↦ Set.univ)
        (weightedBarycenterCost lam) ((m - 1) * d) := by
  dsimp only
  let α : ℝ := ((2 ^ (m - 1) - 1 : ℝ)⁻¹) * (2 ^ (m - 2) : ℝ)
  have hα_pos : 0 < α := uniformMixedForm_factor_pos hm
  have hsum_sq_lt : ∑ i : Fin m, lam i ^ 2 < 1 := by
    have hi_lt : ∀ i : Fin m, lam i < 1 := by
      intro i
      obtain ⟨j, hj⟩ : ∃ j : Fin m, j ≠ i := by
        by_cases hi0 : i = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, fun h ↦ by
            have := congrArg Fin.val (h.trans hi0)
            norm_num at this⟩
        · exact ⟨⟨0, by omega⟩, Ne.symm hi0⟩
      have hle : lam i + lam j ≤ ∑ k : Fin m, lam k := by
        have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ (hlam_pos k).le
        rw [Finset.sum_pair hj.symm] at hsum_le
        exact hsum_le
      linarith [hlam_pos j]
    have hlt_each : ∀ i ∈ (Finset.univ : Finset (Fin m)), lam i ^ 2 < lam i := by
      intro i _
      rw [sq]
      exact mul_lt_of_lt_one_right (hlam_pos i) (hi_lt i)
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
      have : 0 < m := by omega
      exact Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp this)
    calc
      ∑ i : Fin m, lam i ^ 2 < ∑ i : Fin m, lam i := Finset.sum_lt_sum_of_nonempty hne hlt_each
      _ = 1 := hlam_sum
  let A : Subspace ℝ (TangentProd (fun _ : Fin m ↦ d)) := LinearMap.range (diagInj m d)
  let B : Subspace ℝ (TangentProd (fun _ : Fin m ↦ d)) := LinearMap.ker (weightedSumProj m d lam)
  have hAB : IsCompl A B := isCompl_range_diagInj_ker_weightedSumProj hlam_sum
  have hg_eval_pt : ∀ (z : Fin m → EuclideanSpace ℝ (Fin d))
      (v : TangentProd (fun _ : Fin m ↦ d)),
      uniformMixedForm (weightedBarycenterCost lam) z v v =
        2 * α * ((∑ i : Fin m, lam i ^ 2 * ‖tangentBlockProj (fun _ ↦ d) i v‖ ^ 2) -
          ‖weightedSumProj m d lam v‖ ^ 2) := by
    intro z v
    rw [uniformMixedForm_apply hm]
    let u : Fin m → EuclideanSpace ℝ (Fin d) := fun i ↦ tangentBlockProj (fun _ ↦ d) i v
    have hsum_off :
        (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          mixedHessianBlock (weightedBarycenterCost lam) z i j (u i) (u j)) =
        -2 * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          inner ℝ (lam i • u i) (lam j • u j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [mixedHessianBlock_weightedBarycenterCost hlam_sum z hij,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    have htot : ‖weightedSumProj m d lam v‖ ^ 2 =
        (∑ i : Fin m, lam i ^ 2 * ‖u i‖ ^ 2) +
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, inner ℝ (lam i • u i) (lam j • u j) := by
      change ‖∑ i : Fin m, lam i • u i‖ ^ 2 =
        (∑ i : Fin m, lam i ^ 2 * ‖u i‖ ^ 2) +
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, inner ℝ (lam i • u i) (lam j • u j)
      rw [← real_inner_self_eq_norm_sq, sum_inner, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      ring
    change α * (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
      mixedHessianBlock (weightedBarycenterCost lam) z i j (u i) (u j)) =
      2 * α * ((∑ i : Fin m, lam i ^ 2 * ‖u i‖ ^ 2) - ‖weightedSumProj m d lam v‖ ^ 2)
    rw [hsum_off, htot]
    ring
  have hsig_at : ∀ z : Fin m → EuclideanSpace ℝ (Fin d),
      formSigPos (uniformMixedForm (weightedBarycenterCost lam) z) = (m - 1) * d ∧
      formSigNeg (uniformMixedForm (weightedBarycenterCost lam) z) = d ∧
      formSigZero (uniformMixedForm (weightedBarycenterCost lam) z) = 0 := by
    intro z
    have hB_pos : ∀ v ∈ B, v ≠ 0 →
        0 < uniformMixedForm (weightedBarycenterCost lam) z v v := by
      intro v hvB hv0
      obtain ⟨i₀, hi₀⟩ := exists_ne_zero_block_of_ne_zero hv0
      have hker : weightedSumProj m d lam v = 0 := LinearMap.mem_ker.mp hvB
      rw [hg_eval_pt z v, hker]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      have hsum_pos : 0 < ∑ i : Fin m, lam i ^ 2 * ‖tangentBlockProj (fun _ ↦ d) i v‖ ^ 2 := by
        refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
          ⟨i₀, Finset.mem_univ i₀, mul_pos (sq_pos_of_pos (hlam_pos i₀))
            (sq_pos_of_pos (norm_pos_iff.mpr hi₀))⟩
      positivity
    have hA_neg : ∀ v ∈ A, v ≠ 0 →
        uniformMixedForm (weightedBarycenterCost lam) z v v < 0 := by
      rintro _ ⟨u, rfl⟩ hv0
      have hu : u ≠ 0 := fun hu0 ↦ hv0 (by simp [hu0])
      rw [hg_eval_pt z (diagInj m d u), weightedSumProj_diagInj hlam_sum]
      simp only [tangentBlockProj_diagInj, ← Finset.sum_mul]
      have hfactor :
          2 * α * ((∑ i : Fin m, lam i ^ 2) * ‖u‖ ^ 2 - ‖u‖ ^ 2) =
            2 * α * ((∑ i : Fin m, lam i ^ 2) - 1) * ‖u‖ ^ 2 := by ring
      rw [hfactor]
      have hneg : (∑ i : Fin m, lam i ^ 2) - 1 < 0 := by linarith
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      exact mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by positivity) hneg) (sq_pos_of_pos hu_pos)
    obtain ⟨hp, hn, hz⟩ := signature_of_isCompl_pos_neg
      (uniformMixedForm (weightedBarycenterCost lam) z) hAB.symm hB_pos hA_neg
    rw [finrank_ker_weightedSumProj (by omega) hlam_sum] at hp hz
    rw [finrank_range_diagInj (by omega)] at hn hz
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hz
    have hm_eq := mul_eq_add_sub_one_mul (d := d) (by omega : 1 ≤ m)
    exact ⟨hp, hn, by omega⟩
  obtain ⟨hp, hn, hz⟩ := hsig_at y
  refine ⟨hp, hn, hz, ?_⟩
  exact positiveSignatureCondition_of_univ_uniformMixedForm hm
    (contDiff_weightedBarycenterCost lam) fun x ↦ (hsig_at x).1.ge

/-- **Example 5.4a (Gangbo–Święch cost)**: for `2 ≤ m` and `c(x) = (1 / 2) ∑_{i,j} ‖x_i - x_j‖^2`,
the uniform average bilinear form `g = uniformMixedForm c y` has signature `((m - 1) * d, d, 0)`,
and `c` satisfies `(PS((m - 1) * d))` on `(ℝ^d)^m`. -/
theorem signature_gangboSwiechCost {m d : ℕ} (hm : 2 ≤ m)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    let g := uniformMixedForm gangboSwiechCost y
    formSigPos g = (m - 1) * d ∧ formSigNeg g = d ∧ formSigZero g = 0 ∧
      PositiveSignatureCondition d m (fun _ ↦ d) (fun _ ↦ Set.univ)
        gangboSwiechCost ((m - 1) * d) := by
  dsimp only
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  let lam : Fin m → ℝ := fun _ ↦ 1 / (m : ℝ)
  have hlam_pos : ∀ i : Fin m, 0 < lam i := fun _ ↦ by positivity
  have hlam_sum : ∑ i : Fin m, lam i = 1 := by
    simp [lam, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hm_ne]
  have hgs_eq : (gangboSwiechCost (m := m) (d := d)) =
      fun x ↦ (m : ℝ) ^ 2 * weightedBarycenterCost lam x := by
    ext x
    rw [weightedBarycenterCost_uniform_eq (fun _ ↦ rfl) x]
    field_simp [hm_ne]
  have hsig_at : ∀ z : Fin m → EuclideanSpace ℝ (Fin d),
      formSigPos (uniformMixedForm gangboSwiechCost z) = (m - 1) * d ∧
      formSigNeg (uniformMixedForm gangboSwiechCost z) = d ∧
      formSigZero (uniformMixedForm gangboSwiechCost z) = 0 := by
    intro z
    rw [hgs_eq, uniformMixedForm_const_mul hm ((m : ℝ) ^ 2) (contDiff_weightedBarycenterCost lam) z]
    obtain ⟨hp, hn, hz, _⟩ := signature_weightedBarycenterCost hm hlam_pos hlam_sum z
    obtain ⟨hp', hn', hz'⟩ := formSigTriple_smul_of_pos
      (uniformMixedForm (weightedBarycenterCost lam) z) (sq_pos_of_pos hm_pos)
    exact ⟨hp'.trans hp, hn'.trans hn, hz'.trans hz⟩
  obtain ⟨hp, hn, hz⟩ := hsig_at y
  refine ⟨hp, hn, hz, ?_⟩
  exact positiveSignatureCondition_of_univ_uniformMixedForm hm contDiff_gangboSwiechCost
    fun x ↦ (hsig_at x).1.ge

end SubspaceAndSignatures

/-! ### Unweighted Barycenter Counterexample & Unit-Ball Measure Witness -/

section CounterexampleAndWitness

/-- **Unweighted barycenter non-equivalence counterexample**: for `λ = ![1 / 2, 1 / 4, 1 / 4]`
on `(ℝ^1)^3`, the unweighted sum `c(x) = ∑_{i=1}^3 ‖x_i - ∑_{j=1}^3 λ_j x_j‖^2` has distinct
off-diagonal mixed second derivatives (`-3/4` vs `-5/8`) and cannot be written as
`a * gangboSwiechCost x + ∑_i f_i(x_i)` for any `a : ℝ` and functions `f_i : ℝ^1 → ℝ`. -/
theorem counterexample_unweighted_barycenter_not_equiv :
    let lam : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    ((∀ i, 0 < lam i) ∧ ∑ i, lam i = 1) ∧
    mixedHessianBlock (unweightedBarycenterCost lam) 0 0 1 e e = -3 / 4 ∧
    mixedHessianBlock (unweightedBarycenterCost lam) 0 1 2 e e = -5 / 8 ∧
    ¬ ∃ (a : ℝ) (f : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ),
      ∀ x : Fin 3 → EuclideanSpace ℝ (Fin 1),
        unweightedBarycenterCost lam x = a * gangboSwiechCost x + ∑ i, f i (x i) := by
  dsimp only
  let lam : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hlam_pos : ∀ i : Fin 3, 0 < lam i := by
    intro i
    fin_cases i <;> norm_num [lam]
  have hlam_sum : ∑ i : Fin 3, lam i = 1 := by
    norm_num [Fin.sum_univ_three, lam]
  have he_inner : inner ℝ e e = 1 := by
    simp [e]
  have hnorm_sq : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2) :=
    contDiff_norm_sq ℝ
  let L : Fin 3 → (Fin 3 → EuclideanSpace ℝ (Fin 1)) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) k - weightedSumCLM 3 1 lam
  have hcost : unweightedBarycenterCost lam = fun x ↦ ∑ k : Fin 3, ‖L k x‖ ^ 2 := by
    ext x
    simp [unweightedBarycenterCost_apply, L, weightedSumCLM]
  have hL_single : ∀ (k i : Fin 3),
      L k (Pi.single i e) = (if k = i then (1 : ℝ) - lam i else -lam i) • e := by
    intro k i
    simp only [L, sub_apply, ContinuousLinearMap.proj_apply, weightedSumCLM_single]
    split_ifs with hki
    · subst hki
      simp [sub_smul]
    · simp [Pi.single_eq_of_ne hki, neg_smul]
  have hblock : ∀ i j : Fin 3,
      mixedHessianBlock (unweightedBarycenterCost lam) 0 i j e e =
        ∑ k : Fin 3,
          2 * (if k = i then (1 : ℝ) - lam i else -lam i) *
            (if k = j then (1 : ℝ) - lam j else -lam j) := by
    intro i j
    rw [mixedHessianBlock_apply, hcost,
      fderiv_fderiv_sum (fun k x ↦ ‖L k x‖ ^ 2) fun k ↦ (L k).contDiff.norm_sq ℝ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fderiv_fderiv_comp_clm hnorm_sq (L k), TauCeti.fderiv_fderiv_norm_sq_apply,
      hL_single k i, hL_single k j, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, he_inner]
    ring
  have h01 : mixedHessianBlock (unweightedBarycenterCost lam) 0 0 1 e e = -3 / 4 := by
    rw [hblock 0 1]
    norm_num [Fin.sum_univ_three, lam]
  have h12 : mixedHessianBlock (unweightedBarycenterCost lam) 0 1 2 e e = -5 / 8 := by
    rw [hblock 1 2]
    norm_num [Fin.sum_univ_three, lam]
  refine ⟨⟨hlam_pos, hlam_sum⟩, h01, h12, ?_⟩
  rintro ⟨a, f, hEq⟩
  let x00 : Fin 3 → EuclideanSpace ℝ (Fin 1) := 0
  let x10 : Fin 3 → EuclideanSpace ℝ (Fin 1) := Pi.single 0 e
  let x01 : Fin 3 → EuclideanSpace ℝ (Fin 1) := Pi.single 1 e
  let x02 : Fin 3 → EuclideanSpace ℝ (Fin 1) := Pi.single 2 e
  let x11 : Fin 3 → EuclideanSpace ℝ (Fin 1) := Pi.single 0 e + Pi.single 1 e
  let x12 : Fin 3 → EuclideanSpace ℝ (Fin 1) := Pi.single 1 e + Pi.single 2 e
  have hnorm1 : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp [sq_abs]
  have he_ofLp : e.ofLp 0 = 1 := by simp [e]
  have hc_00 : unweightedBarycenterCost lam x00 = 0 := by
    simp [x00, unweightedBarycenterCost_apply]
  have hc_10 : unweightedBarycenterCost lam x10 = 3 / 4 := by
    simp [x10, unweightedBarycenterCost_apply, hnorm1, Fin.sum_univ_three, he_ofLp, lam]
    norm_num
  have hc_01 : unweightedBarycenterCost lam x01 = 11 / 16 := by
    simp [x01, unweightedBarycenterCost_apply, hnorm1, Fin.sum_univ_three, he_ofLp, lam]
    norm_num
  have hc_02 : unweightedBarycenterCost lam x02 = 11 / 16 := by
    simp [x02, unweightedBarycenterCost_apply, hnorm1, Fin.sum_univ_three, he_ofLp, lam]
    norm_num
  have hc_11 : unweightedBarycenterCost lam x11 = 11 / 16 := by
    simp [x11, unweightedBarycenterCost_apply, hnorm1, Fin.sum_univ_three, he_ofLp, lam]
    norm_num
  have hc_12 : unweightedBarycenterCost lam x12 = 3 / 4 := by
    simp [x12, unweightedBarycenterCost_apply, hnorm1, Fin.sum_univ_three, he_ofLp, lam]
    norm_num
  have hgs_00 : gangboSwiechCost x00 = 0 := by simp [x00, gangboSwiechCost_apply]
  have hgs_10 : gangboSwiechCost x10 = 2 := by
    simp [x10, gangboSwiechCost_apply, hnorm1, Fin.sum_univ_three, he_ofLp]
    norm_num
  have hgs_01 : gangboSwiechCost x01 = 2 := by
    simp [x01, gangboSwiechCost_apply, hnorm1, Fin.sum_univ_three, he_ofLp]
    norm_num
  have hgs_02 : gangboSwiechCost x02 = 2 := by
    simp [x02, gangboSwiechCost_apply, hnorm1, Fin.sum_univ_three, he_ofLp]
    norm_num
  have hgs_11 : gangboSwiechCost x11 = 2 := by
    simp [x11, gangboSwiechCost_apply, hnorm1, Fin.sum_univ_three, he_ofLp]
    norm_num
  have hgs_12 : gangboSwiechCost x12 = 2 := by
    simp [x12, gangboSwiechCost_apply, hnorm1, Fin.sum_univ_three, he_ofLp]
    norm_num
  have hf_01 :
      (∑ i : Fin 3, f i (x11 i)) - (∑ i : Fin 3, f i (x10 i)) -
        (∑ i : Fin 3, f i (x01 i)) + (∑ i : Fin 3, f i (x00 i)) = 0 := by
    simp only [x11, x10, x01, x00, Fin.sum_univ_three, Pi.add_apply, Pi.zero_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), add_zero, zero_add]
    ring
  have hf_12 :
      (∑ i : Fin 3, f i (x12 i)) - (∑ i : Fin 3, f i (x01 i)) -
        (∑ i : Fin 3, f i (x02 i)) + (∑ i : Fin 3, f i (x00 i)) = 0 := by
    simp only [x12, x01, x02, x00, Fin.sum_univ_three, Pi.add_apply, Pi.zero_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), add_zero, zero_add]
    ring
  have h1 := hEq x11
  have h2 := hEq x10
  have h3 := hEq x01
  have h4 := hEq x02
  have h5 := hEq x12
  have h6 := hEq x00
  rw [hc_11, hgs_11] at h1
  rw [hc_10, hgs_10] at h2
  rw [hc_01, hgs_01] at h3
  rw [hc_02, hgs_02] at h4
  rw [hc_12, hgs_12] at h5
  rw [hc_00, hgs_00] at h6
  linarith

/-- Normalized uniform probability measure on the closed unit ball `Metric.closedBall 0 1` in
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] def uniformUnitBallMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ •
    volume.restrict (Metric.closedBall 0 1)

/-- Definitional unfolding of `uniformUnitBallMeasure`. -/
theorem uniformUnitBallMeasure_def (d : ℕ) :
    uniformUnitBallMeasure d =
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ •
        volume.restrict (Metric.closedBall 0 1) :=
  rfl

/-- Evaluates `uniformUnitBallMeasure d` on a set `s`. -/
@[simp]
theorem uniformUnitBallMeasure_apply (d : ℕ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    uniformUnitBallMeasure d s =
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        volume.restrict (Metric.closedBall 0 1) s :=
  rfl

private lemma volume_unitClosedBall_ne_zero (d : ℕ) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 := by
  have hball : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  exact (lt_of_lt_of_le hball (measure_mono Metric.ball_subset_closedBall)).ne'

private lemma volume_unitClosedBall_ne_top (d : ℕ) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).measure_lt_top.ne

/-- `uniformUnitBallMeasure d` is a probability measure on `EuclideanSpace ℝ (Fin d)`. -/
instance isProbabilityMeasure_uniformUnitBallMeasure (d : ℕ) :
    IsProbabilityMeasure (uniformUnitBallMeasure d) where
  measure_univ := by
    rw [uniformUnitBallMeasure_apply, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel (volume_unitClosedBall_ne_zero d) (volume_unitClosedBall_ne_top d)]

/-- `uniformUnitBallMeasure d` is concentrated on `Metric.closedBall 0 1`. -/
theorem uniformUnitBallMeasure_compl_closedBall_eq_zero (d : ℕ) :
    uniformUnitBallMeasure d (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = 0 := by
  rw [uniformUnitBallMeasure_apply,
    Measure.restrict_apply measurableSet_closedBall.compl, compl_inter_self, measure_empty,
    mul_zero]

/-- `uniformUnitBallMeasure d` has bounded `d`-dimensional Hausdorff density on `Set.univ`. -/
theorem memLinftyHausdorff_uniformUnitBallMeasure (d : ℕ) :
    MemLinftyHausdorff d Set.univ (uniformUnitBallMeasure d) := by
  rw [memLinftyHausdorff_iff]
  let c : ℝ≥0∞ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹
  let k : ℝ≥0 :=
    Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d]
  let B : ℝ≥0∞ := c * (k : ℝ≥0∞)
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ B)
  have hf_meas : Measurable f := measurable_const.indicator measurableSet_closedBall
  have hvol_eq : (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      (k : ℝ≥0∞) • (μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume d,
      Measure.euclideanHausdorffMeasure_def d]
    rfl
  refine ⟨f, ?_, ?_⟩
  · ext s hs
    rw [Measure.restrict_univ, withDensity_apply _ hs, uniformUnitBallMeasure_apply,
      Measure.restrict_apply hs]
    have hvol_set : volume (s ∩ Metric.closedBall 0 1) =
        (k : ℝ≥0∞) * μH[(d : ℝ)] (s ∩ Metric.closedBall 0 1) := by
      rw [hvol_eq]
      rfl
    have hind : ∫⁻ x in s, f x ∂(μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin d))) =
        B * μH[(d : ℝ)] (s ∩ Metric.closedBall 0 1) := by
      rw [← lintegral_indicator hs]
      have hcomp : s.indicator f = (s ∩ Metric.closedBall 0 1).indicator (fun _ ↦ B) := by
        ext x
        by_cases hxs : x ∈ s <;> by_cases hxb : x ∈ Metric.closedBall 0 1 <;>
          simp [f, hxs, hxb]
      rw [hcomp, lintegral_indicator_const (hs.inter measurableSet_closedBall) B]
    rw [hvol_set, hind]
    simp only [c, B, mul_assoc]
  · rw [eLpNorm_exponent_top hf_meas.aemeasurable.aestronglyMeasurable]
    have hc_ne_top : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (volume_unitClosedBall_ne_zero d)
    have hB_ne_top : B ≠ ⊤ := ENNReal.mul_ne_top hc_ne_top ENNReal.coe_ne_top
    refine ne_top_of_le_ne_top hB_ne_top (eLpNormEssSup_le_of_ae_eNorm_bound ?_)
    refine ae_of_all _ fun x ↦ ?_
    by_cases hxb : x ∈ Metric.closedBall 0 1 <;> simp [eNorm_eq_self, f, hxb]

/-- End-to-end non-degenerate instantiation (`m = 3`, `d = 2`, `κ = 4`) of Proposition 4.2
(`prop_lower_bound`) for the Gangbo–Święch cost and uniform unit-ball marginals. -/
theorem lower_bound_gangboSwiechCost_unitBall_witness :
    let μ : Fin 3 → Measure (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ uniformUnitBallMeasure 2
    ∃ C_star : ℝ, 0 ≤ C_star ∧ ∀ ε : ℝ, 0 < ε →
      motZero (gangboSwiechCost (m := 3) (d := 2)) μ +
        ((4 : ℕ) / 2 : ℝ) * ε * Real.log (1 / ε) - C_star * ε ≤
          motEps (gangboSwiechCost (m := 3) (d := 2)) ε μ := by
  dsimp only
  have hPS := (signature_gangboSwiechCost (m := 3) (d := 2) (by decide) 0).2.2.2
  have hκ : (3 - 1) * 2 = 4 := rfl
  rw [hκ] at hPS
  exact prop_lower_bound (m := 3) (N := 2) (κ := 4) (d := fun _ ↦ 2)
    (X := fun _ ↦ Set.univ) (μ := fun _ ↦ uniformUnitBallMeasure 2)
    (K := fun _ ↦ Metric.closedBall 0 1)
    (fun _ ↦ isCompact_closedBall 0 1)
    (fun _ ↦ Set.subset_univ _)
    (fun _ ↦ uniformUnitBallMeasure_compl_closedBall_eq_zero 2)
    (fun _ ↦ memLinftyHausdorff_uniformUnitBallMeasure 2)
    (IsC2OnProduct.of_contDiff contDiff_gangboSwiechCost)
    hPS

end CounterexampleAndWitness

end Papers.arxiv_2307_03023
