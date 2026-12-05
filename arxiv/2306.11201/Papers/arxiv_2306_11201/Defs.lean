/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyung Lyle Kim, Mohammad Taha Toghani,
   César A. Uribe, Anastasios Kyrillidis, "Adaptive Federated Learning with Auto-Tuned Clients",
   arXiv:2306.11201 (v1), https://arxiv.org/abs/2306.11201. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.WeaklyConvex
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Topology
import Mathlib.Probability.Independence.Integration

/-!
# Core Definitions, Smoothness Lemmas, and Algorithm 1 Recurrences for DELTA-SGD

This module formalizes the foundational definitions, preliminary vector inequalities, local
smoothness lemmas, Algorithm 1 adaptive step-size recurrences, and standing assumptions from
Kim, Toghani, Uribe, and Kyrillidis, *"Adaptive Federated Learning with Auto-Tuned Clients"*
(`arXiv:2306.11201v1`).

## Main declarations

* `avgObj`, `avgGrad`, `hasFDerivAt_avgObj`: distributed finite-sum objective
  $f(x) = \frac{1}{m} \sum_{i=1}^m f_i(x)$ and its gradient.
* `stochClientObj`, `miniBatchGrad`, `integral_miniBatchGrad_eq`,
  `integral_norm_sq_miniBatchGrad_sub_le`: stochastic local objective
  $f_i(x) = \mathbb{E}_{z \sim \mathcal{D}_i}[F_i(x, z)]$, mini-batch stochastic gradient,
  unbiasedness, and $\sigma^2 / b$ variance reduction.
* `inner_le_half_norm_sq_add`, `norm_sum_sq_le_card_mul_sum_sq`, `norm_avg_sq_le_avg_norm_sq`:
  preliminary inner-product and finite-sum Cauchy–Schwarz inequalities.
* `exists_isLipschitzGradOn_convexHull`, `local_smooth_descent_on`: local smoothness on the
  convex hull of finitely many iterates and quadratic descent inequality.
* `avg_isLipschitzGradOn`, `avg_local_smooth_max`, `avg_local_smooth_descent`: local smoothness
  and quadratic descent for the average objective $f$.
* `deltaAdaptiveStep`, `deltaLocalPt`, `deltaLocalStepSize`, `deltaLocalRatio`,
  `detDeltaPt`, `detDeltaStep`, `detDeltaRatio`: guarded locality-adaptive step-size rule and
  client inner-loop recurrences,
  with exponential-in-$k$ upper bound and deterministic Lipschitz lower bound.
* `HasBoundedGrad`, `HasBoundedHeterogeneity`: bounded gradient and strong-growth heterogeneity
  assumptions.

## Source correspondence

From `adaptive-FL-ICLR2024.tex` (`arXiv:2306.11201v1`):
* `\label{eq:obj}`: `avgObj`, `avgGrad`, `stochClientObj`, `miniBatchGrad`.
* `\label{eq:locality-stepsize}`, `\label{alg:dist-adap-gd}`: `deltaAdaptiveStep`,
  `deltaLocalPt`, `deltaLocalStepSize`, `deltaLocalRatio`.
* `\label{assump:all}`, `\label{eq:bounded-heterogeneity}`:
  `HasBoundedGrad`, `HasBoundedHeterogeneity`.
* `\label{eq:gen-ineq-1}`, `\label{eq:gen-ineq-2}`: `inner_le_half_norm_sq_add`,
  `norm_sum_sq_le_card_mul_sum_sq`.
* `\label{lem:local-smooth}`: `exists_isLipschitzGradOn_convexHull`, `local_smooth_descent_on`.
* `\label{lem:avg-local-smooth}`: `avg_isLipschitzGradOn`, `avg_local_smooth_max`,
  `avg_local_smooth_descent`.

## Formalization Notes

In `\label{lem:local-smooth}`, boundedness of the finite convex hull $\mathcal{S}_{i,t}$ holds
unconditionally in real normed spaces (`Set.Finite.isCompact_convexHull`) without requiring
`\eqref{eq:bounded-var}`–`\eqref{eq:bounded-grad}`, whereas uniform boundedness across random
rounds cannot be deduced from second-moment bounds alone (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2306_11201

/-! ### Preliminary inequalities -/

section PreliminaryInequalities

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Young's inner-product inequality: `⟪u, v⟫ ≤ (1 / 2) * ‖u‖ ^ 2 + (1 / 2) * ‖v‖ ^ 2`. -/
theorem inner_le_half_norm_sq_add (u v : E) :
    ⟪u, v⟫ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  have h0 : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at h0
  linarith

/-- Scaled Young's inner-product inequality for `0 < c`:
`⟪u, v⟫ ≤ (c / 2) * ‖u‖ ^ 2 + (2 * c)⁻¹ * ‖v‖ ^ 2`. -/
theorem inner_le_half_mul_norm_sq_add {c : ℝ} (hc : 0 < c) (u v : E) :
    ⟪u, v⟫ ≤ (c / 2) * ‖u‖ ^ 2 + (2 * c)⁻¹ * ‖v‖ ^ 2 := by
  have hcs : ⟪u, v⟫ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hprod : Real.sqrt c * ‖u‖ * ((Real.sqrt c)⁻¹ * ‖v‖) = ‖u‖ * ‖v‖ := by
    field_simp [hsc]
  have hsqc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have hinv : ((Real.sqrt c)⁻¹) ^ 2 = c⁻¹ := by rw [inv_pow, hsqc]
  have hlin : (c / 2) * ‖u‖ ^ 2 + (2 * c)⁻¹ * ‖v‖ ^ 2 =
      ((Real.sqrt c * ‖u‖) ^ 2 + ((Real.sqrt c)⁻¹ * ‖v‖) ^ 2) / 2 := by
    rw [mul_pow, mul_pow, hsqc, hinv]
    field_simp
  nlinarith [sq_nonneg (Real.sqrt c * ‖u‖ - (Real.sqrt c)⁻¹ * ‖v‖), hcs, hprod, hlin]

end InnerProduct

section NormedGroup

variable {E : Type*} [NormedAddCommGroup E]

/-- Squared norm of a finite sum is at most `s.card` times the sum of squared norms. -/
theorem norm_sum_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (v : ι → E) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  have htri : ‖∑ i ∈ s, v i‖ ≤ ∑ i ∈ s, ‖v i‖ := norm_sum_le s v
  have hsq : ‖∑ i ∈ s, v i‖ ^ 2 ≤ (∑ i ∈ s, ‖v i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  exact hsq.trans (sq_sum_le_card_mul_sum_sq (s := s) (f := fun i ↦ ‖v i‖))

/-- Squared norm of a uniform finite average is at most the average of squared norms. -/
theorem norm_avg_sq_le_avg_norm_sq [Module ℝ E] [NormSMulClass ℝ E]
    {ι : Type*} (s : Finset ι) (v : ι → E) :
    ‖(s.card : ℝ)⁻¹ • ∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  by_cases hs : s.card = 0
  · simp [Finset.card_eq_zero.mp hs]
  · have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    have hmul := norm_sum_sq_le_card_mul_sum_sq s v
    calc
      ((s.card : ℝ)⁻¹) ^ 2 * ‖∑ i ∈ s, v i‖ ^ 2
        ≤ ((s.card : ℝ)⁻¹) ^ 2 * ((s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmul (sq_nonneg _)
      _ = (s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖v i‖ ^ 2 := by field_simp [hpos.ne']

end NormedGroup

end PreliminaryInequalities

/-! ### Distributed objective, gradient, and stochastic mini-batch variance -/

section Objective

variable {ι E : Type*} [Fintype ι]

/-- Distributed finite-sum objective `f(x) = m⁻¹ * ∑ i, f_i(x)`. -/
def avgObj (f : ι → E → ℝ) (x : E) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i x

/-- Definitional unfolding of `avgObj`. -/
theorem avgObj_def (f : ι → E → ℝ) (x : E) :
    avgObj f x = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i x := by
  unfold avgObj; rfl

/-- Evaluation of `avgObj` as a uniform finite average. -/
@[simp, grind =]
theorem avgObj_apply (f : ι → E → ℝ) (x : E) :
    avgObj f x = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i x := by
  unfold avgObj; rfl

section Grad

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Distributed average gradient `avgGrad g x = m⁻¹ • ∑ i, g_i(x)`. -/
def avgGrad (g : ι → E → E) (x : E) : E :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, g i x

/-- Definitional unfolding of `avgGrad`. -/
theorem avgGrad_def (g : ι → E → E) (x : E) :
    avgGrad g x = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, g i x := by
  unfold avgGrad; rfl

/-- Evaluation of `avgGrad`. -/
@[simp, grind =]
theorem avgGrad_apply (g : ι → E → E) (x : E) :
    avgGrad g x = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, g i x := by
  unfold avgGrad; rfl

/-- If each local objective `f i` has gradient `g i x` at `x`, then `avgObj f` has gradient
`avgGrad g x` at `x`. -/
theorem hasFDerivAt_avgObj {f : ι → E → ℝ} {g : ι → E → E} {x : E}
    (hf : ∀ i : ι, HasFDerivAt (f i) (innerSL ℝ (g i x)) x) :
    HasFDerivAt (avgObj f) (innerSL ℝ (avgGrad g x)) x := by
  have hsum : HasFDerivAt (fun y ↦ ∑ i : ι, f i y) (∑ i : ι, innerSL ℝ (g i x)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hf i
  have hsmul : HasFDerivAt (fun y ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i y)
      ((Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, innerSL ℝ (g i x)) x :=
    hsum.const_smul (Fintype.card ι : ℝ)⁻¹
  have heq : (fun y ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i y) = avgObj f := by
    ext y; simp [avgObj_apply]
  rw [heq] at hsmul
  convert hsmul using 1
  simp only [avgGrad_apply, map_smul, map_sum]

end Grad

end Objective

section StochasticObj

variable {E Z : Type*}

/-- Expected local objective `f_i(x) = ∫ z, F_i(x, z) ∂D_i`. -/
def stochClientObj [MeasurableSpace Z] (D : Measure Z) (F : E → Z → ℝ) (x : E) : ℝ :=
  ∫ z, F x z ∂D

/-- Definitional unfolding of `stochClientObj`. -/
theorem stochClientObj_def [MeasurableSpace Z] (D : Measure Z) (F : E → Z → ℝ) (x : E) :
    stochClientObj D F x = ∫ z, F x z ∂D := by
  unfold stochClientObj; rfl

end StochasticObj

section StochasticBatch

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Mini-batch stochastic gradient `b⁻¹ • ∑ j : Fin b, G x (batch j)`. -/
def miniBatchGrad {b : ℕ} (G : E → Z → E) (x : E) (batch : Fin b → Z) : E :=
  (b : ℝ)⁻¹ • ∑ j : Fin b, G x (batch j)

/-- Definitional unfolding of `miniBatchGrad`. -/
theorem miniBatchGrad_def {b : ℕ} (G : E → Z → E) (x : E) (batch : Fin b → Z) :
    miniBatchGrad G x batch = (b : ℝ)⁻¹ • ∑ j : Fin b, G x (batch j) := by
  unfold miniBatchGrad; rfl

/-- Evaluation of `miniBatchGrad`. -/
@[simp, grind =]
theorem miniBatchGrad_apply {b : ℕ} (G : E → Z → E) (x : E) (batch : Fin b → Z) :
    miniBatchGrad G x batch = (b : ℝ)⁻¹ • ∑ j : Fin b, G x (batch j) := by
  unfold miniBatchGrad; rfl

section MiniBatchExpectation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Unbiasedness of the mini-batch stochastic gradient for `b > 0` when each sample gradient
has expectation `g`. -/
theorem integral_miniBatchGrad_eq {b : ℕ} (hb : 0 < b)
    {G : E → Z → E} {x : E} {g : E} {B : Ω → Fin b → Z}
    (hint : ∀ j : Fin b, Integrable (fun ω ↦ G x (B ω j)) μ)
    (hmean : ∀ j : Fin b, ∫ ω, G x (B ω j) ∂μ = g) :
    ∫ ω, miniBatchGrad G x (B ω) ∂μ = g := by
  simp_rw [miniBatchGrad_apply]
  rw [integral_smul, integral_finsetSum _ (fun j _ ↦ hint j)]
  simp_rw [hmean, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [inv_mul_cancel₀ hb0, one_smul]

/-- Mini-batch variance reduction: for `b > 0` independent sample draws with common mean `g` and
second-moment variance at most `σ ^ 2`, the mini-batch gradient variance is at most `σ ^ 2 / b`. -/
theorem integral_norm_sq_miniBatchGrad_sub_le [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {b : ℕ} (hb : 0 < b) {G : E → Z → E} {x : E} {g : E}
    {B : Ω → Fin b → Z}
    (hIndep : iIndepFun (fun j ω ↦ G x (B ω j)) μ)
    (hint : ∀ j : Fin b, Integrable (fun ω ↦ G x (B ω j) - g) μ)
    (hsqInt : ∀ j k : Fin b,
      Integrable (fun ω ↦ ⟪G x (B ω j) - g, G x (B ω k) - g⟫) μ)
    (hmean : ∀ j : Fin b, ∫ ω, (G x (B ω j) - g) ∂μ = 0)
    {σ : ℝ} (hvar : ∀ j : Fin b, ∫ ω, ‖G x (B ω j) - g‖ ^ 2 ∂μ ≤ σ ^ 2) :
    ∫ ω, ‖miniBatchGrad G x (B ω) - g‖ ^ 2 ∂μ ≤ σ ^ 2 / b := by
  have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hb0 : (b : ℝ) ≠ 0 := hbpos.ne'
  let Y : Fin b → Ω → E := fun j ω ↦ G x (B ω j) - g
  have hrew : ∀ ω : Ω,
      miniBatchGrad G x (B ω) - g = (b : ℝ)⁻¹ • ∑ j : Fin b, Y j ω := fun ω ↦ by
    simp only [miniBatchGrad_apply, Y, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [smul_smul, inv_mul_cancel₀ hb0, one_smul]
  have hnorm : ∀ ω : Ω, ‖miniBatchGrad G x (B ω) - g‖ ^ 2 =
      ((b : ℝ)⁻¹) ^ 2 * ∑ j : Fin b, ∑ k : Fin b, ⟪Y j ω, Y k ω⟫ := fun ω ↦ by
    rw [hrew ω, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact inner_sum _ _ _
  have hint_pair : ∀ j ∈ (Finset.univ : Finset (Fin b)),
      Integrable (fun ω ↦ ∑ k : Fin b, ⟪Y j ω, Y k ω⟫) μ := fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ hsqInt j k
  simp_rw [hnorm]
  rw [integral_const_mul, integral_finsetSum _ hint_pair]
  have hcross : ∀ j k : Fin b, j ≠ k → ∫ ω, ⟪Y j ω, Y k ω⟫ ∂μ = 0 := by
    intro j k hjk
    have hij : (fun ω ↦ Y j ω) ⟂ᵢ[μ] (fun ω ↦ Y k ω) :=
      (hIndep.indepFun hjk).comp (measurable_id.sub_const g) (measurable_id.sub_const g)
    have hbilin := hij.integral_bilin (hint j) (hint k) (innerSL ℝ (E := E))
    have hmeanJ : ∫ ω, Y j ω ∂μ = 0 := hmean j
    have hmeanK : ∫ ω, Y k ω ∂μ = 0 := hmean k
    rw [hmeanJ, map_zero, zero_apply] at hbilin
    exact hbilin
  have hdiag : ∀ j : Fin b,
      (∑ k : Fin b, ∫ ω, ⟪Y j ω, Y k ω⟫ ∂μ) = ∫ ω, ‖Y j ω‖ ^ 2 ∂μ := fun j ↦ by
    rw [Finset.sum_eq_single j]
    · simp only [real_inner_self_eq_norm_sq]
    · intro k _ hkj
      exact hcross j k hkj.symm
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hsum_eq :
      ∑ j : Fin b, ∫ ω, ∑ k : Fin b, ⟪Y j ω, Y k ω⟫ ∂μ =
        ∑ j : Fin b, ∫ ω, ‖Y j ω‖ ^ 2 ∂μ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hsqInt j k, hdiag j]
  rw [hsum_eq]
  have hsum_le : ∑ j : Fin b, ∫ ω, ‖Y j ω‖ ^ 2 ∂μ ≤ (b : ℝ) * σ ^ 2 := by
    calc
      ∑ j : Fin b, ∫ ω, ‖Y j ω‖ ^ 2 ∂μ ≤ ∑ _j : Fin b, σ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hvar j
      _ = (b : ℝ) * σ ^ 2 := by simp
  calc
    ((b : ℝ)⁻¹) ^ 2 * ∑ j : Fin b, ∫ ω, ‖Y j ω‖ ^ 2 ∂μ
      ≤ ((b : ℝ)⁻¹) ^ 2 * ((b : ℝ) * σ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = σ ^ 2 / b := by field_simp [hb0]

end MiniBatchExpectation

end StochasticBatch

/-! ### Local smoothness lemmas (`lem:local-smooth` and `lem:avg-local-smooth`) -/

section LocalSmoothness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Existence of local smoothness on a finite convex hull: if `g` is locally Lipschitz on `E`
and `f` has gradient `g` on `convexHull ℝ s` for a finite set `s`, then `f` satisfies
`PaperLib.Optimization.IsLipschitzGradOn L f g (convexHull ℝ s)` for some `L ≥ 0`. -/
theorem exists_isLipschitzGradOn_convexHull {f : E → ℝ} {g : E → E} {s : Set E}
    (hs : s.Finite) (hlip : LocallyLipschitz g)
    (hf : ∀ x ∈ convexHull ℝ s, HasFDerivAt f (innerSL ℝ (g x)) x) :
    ∃ L : ℝ, 0 ≤ L ∧ PaperLib.Optimization.IsLipschitzGradOn L f g (convexHull ℝ s) := by
  have hK : IsCompact (convexHull ℝ s) := hs.isCompact_convexHull ℝ
  obtain ⟨L, hL⟩ := hlip.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  refine ⟨L, L.coe_nonneg, PaperLib.Optimization.isLipschitzGradOn_iff.mpr
    ⟨L.coe_nonneg, hf, fun x hx y hy ↦ ?_⟩⟩
  simpa [dist_eq_norm] using hL.dist_le_mul x hx y hy

/-- Local smoothness descent inequality: if `f` has `L`-Lipschitz gradient `g` on a convex
set `S`, then `f y ≤ f x + ⟪g x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2` for all `x, y ∈ S`. -/
theorem local_smooth_descent_on {L : ℝ} {f : E → ℝ} {g : E → E} {S : Set E}
    (hS : Convex ℝ S) (hsmooth : PaperLib.Optimization.IsLipschitzGradOn L f g S) {x y : E}
    (hx : x ∈ S) (hy : y ∈ S) :
    f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 :=
  hsmooth.apply_le_add_inner_add_div_norm_sq hS hx hy

/-- Exact average local smoothness: the finite average `avgObj f` of `L i`-locally smooth
functions `f i` on `S` is locally smooth on `S` with constant
`(Fintype.card ι : ℝ)⁻¹ * ∑ i, L i`. -/
theorem avg_isLipschitzGradOn {ι : Type*} [Fintype ι] {L : ι → ℝ}
    {f : ι → E → ℝ} {g : ι → E → E} {S : Set E}
    (hf : ∀ i : ι, PaperLib.Optimization.IsLipschitzGradOn (L i) (f i) (g i) S) :
    PaperLib.Optimization.IsLipschitzGradOn ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, L i)
      (avgObj f) (avgGrad g) S := by
  have hsum := PaperLib.Optimization.IsLipschitzGradOn.sum Finset.univ fun i _ ↦ hf i
  have hsmul := hsum.smul (Fintype.card ι : ℝ)⁻¹
  rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))] at hsmul
  have hf_eq : ((Fintype.card ι : ℝ)⁻¹ • fun x ↦ ∑ i : ι, f i x) = avgObj f := by
    ext x; simp [avgObj_apply]
  have hg_eq : ((Fintype.card ι : ℝ)⁻¹ • fun x ↦ ∑ i : ι, g i x) = avgGrad g := by
    ext x; simp [avgGrad_apply]
  rwa [hf_eq, hg_eq] at hsmul

/-- Uniform maximum local smoothness: if `L i ≤ Lmax` for every client `i` (with `[Nonempty ι]`),
then `avgObj f` satisfies `PaperLib.Optimization.IsLipschitzGradOn Lmax (avgObj f) (avgGrad g) S`.
-/
theorem avg_local_smooth_max {ι : Type*} [Fintype ι] [Nonempty ι] {L : ι → ℝ} {Lmax : ℝ}
    {f : ι → E → ℝ} {g : ι → E → E} {S : Set E}
    (hf : ∀ i : ι, PaperLib.Optimization.IsLipschitzGradOn (L i) (f i) (g i) S)
    (hL : ∀ i : ι, L i ≤ Lmax) :
    PaperLib.Optimization.IsLipschitzGradOn Lmax (avgObj f) (avgGrad g) S := by
  have havg := avg_isLipschitzGradOn hf
  refine havg.mono ?_
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ i : ι, L i ≤ (Fintype.card ι : ℝ) * Lmax := by
    calc
      ∑ i : ι, L i ≤ ∑ _i : ι, Lmax := Finset.sum_le_sum fun i _ ↦ hL i
      _ = (Fintype.card ι : ℝ) * Lmax := by simp
  calc
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, L i
      ≤ (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * Lmax) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard.le)
    _ = Lmax := by field_simp [hcard.ne']

/-- Quadratic descent inequality for the average objective `avgObj f` on a convex set `S` when
each `f i` is locally `L i`-smooth on `S` with `L i ≤ Lmax`. -/
theorem avg_local_smooth_descent {ι : Type*} [Fintype ι] [Nonempty ι] {L : ι → ℝ} {Lmax : ℝ}
    {f : ι → E → ℝ} {g : ι → E → E} {S : Set E}
    (hS : Convex ℝ S) (hf : ∀ i : ι, PaperLib.Optimization.IsLipschitzGradOn (L i) (f i) (g i) S)
    (hL : ∀ i : ι, L i ≤ Lmax) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    avgObj f y ≤ avgObj f x + ⟪avgGrad g x, y - x⟫ + Lmax / 2 * ‖y - x‖ ^ 2 :=
  (avg_local_smooth_max hf hL).apply_le_add_inner_add_div_norm_sq hS hx hy

end LocalSmoothness

/-! ### Algorithm 1 adaptive step-size recurrence (`alg:dist-adap-gd`, `eq:locality-stepsize`) -/

section AdaptiveStep

variable {E : Type*} [NormedAddCommGroup E]

/-- Locality-adaptive step-size update, guarded at `‖dg‖ = 0` so zero gradient difference
falls back to the growth bound `√(1 + θPrev) * ηPrev` rather than `0`. -/
def deltaAdaptiveStep (γ ηPrev θPrev : ℝ) (dx dg : E) : ℝ :=
  if ‖dg‖ = 0 then Real.sqrt (1 + θPrev) * ηPrev
  else min (γ * ‖dx‖ / (2 * ‖dg‖)) (Real.sqrt (1 + θPrev) * ηPrev)

/-- Definitional unfolding of `deltaAdaptiveStep`. -/
theorem deltaAdaptiveStep_def (γ ηPrev θPrev : ℝ) (dx dg : E) :
    deltaAdaptiveStep γ ηPrev θPrev dx dg =
      if ‖dg‖ = 0 then Real.sqrt (1 + θPrev) * ηPrev
      else min (γ * ‖dx‖ / (2 * ‖dg‖)) (Real.sqrt (1 + θPrev) * ηPrev) := by
  unfold deltaAdaptiveStep; rfl

/-- When `dg = 0`, `deltaAdaptiveStep` reduces to the growth cap `√(1 + θPrev) * ηPrev`. -/
@[simp]
theorem deltaAdaptiveStep_zero_grad (γ ηPrev θPrev : ℝ) (dx : E) :
    deltaAdaptiveStep γ ηPrev θPrev dx 0 = Real.sqrt (1 + θPrev) * ηPrev := by
  rw [deltaAdaptiveStep_def]
  simp

/-- When `dg ≠ 0`, `deltaAdaptiveStep` takes the minimum of the local smoothness ratio and the
growth cap. -/
theorem deltaAdaptiveStep_of_ne_zero (γ ηPrev θPrev : ℝ) (dx dg : E) (hdg : dg ≠ 0) :
    deltaAdaptiveStep γ ηPrev θPrev dx dg =
      min (γ * ‖dx‖ / (2 * ‖dg‖)) (Real.sqrt (1 + θPrev) * ηPrev) := by
  simp [deltaAdaptiveStep_def, hdg]

/-- Nonnegativity of `deltaAdaptiveStep` for nonnegative `γ` and `ηPrev`. -/
theorem deltaAdaptiveStep_nonneg {γ ηPrev θPrev : ℝ} (hγ : 0 ≤ γ) (hη : 0 ≤ ηPrev)
    (dx dg : E) :
    0 ≤ deltaAdaptiveStep γ ηPrev θPrev dx dg := by
  rw [deltaAdaptiveStep_def]
  split_ifs
  · exact mul_nonneg (Real.sqrt_nonneg _) hη
  · exact le_min (div_nonneg (mul_nonneg hγ (norm_nonneg _)) (by positivity))
      (mul_nonneg (Real.sqrt_nonneg _) hη)

/-- Upper bound `deltaAdaptiveStep γ ηPrev θPrev dx dg ≤ √(1 + θPrev) * ηPrev`. -/
theorem deltaAdaptiveStep_le_sqrt (γ ηPrev θPrev : ℝ) (dx dg : E) :
    deltaAdaptiveStep γ ηPrev θPrev dx dg ≤ Real.sqrt (1 + θPrev) * ηPrev := by
  rw [deltaAdaptiveStep_def]
  split_ifs
  · exact le_rfl
  · exact min_le_right _ _

/-- Upper bound by the local smoothness ratio whenever `dg ≠ 0`. -/
theorem deltaAdaptiveStep_le_div (γ ηPrev θPrev : ℝ) (dx dg : E) (hdg : dg ≠ 0) :
    deltaAdaptiveStep γ ηPrev θPrev dx dg ≤ γ * ‖dx‖ / (2 * ‖dg‖) := by
  rw [deltaAdaptiveStep_of_ne_zero _ _ _ _ _ hdg]
  exact min_le_left _ _

/-- Multiplicative form of the local smoothness bound, valid for all `dg : E` (including `0`):
`2 * deltaAdaptiveStep γ ηPrev θPrev dx dg * ‖dg‖ ≤ γ * ‖dx‖` when `0 ≤ γ`. -/
theorem two_mul_deltaAdaptiveStep_mul_norm_le {γ ηPrev θPrev : ℝ} (hγ : 0 ≤ γ)
    (dx dg : E) :
    2 * deltaAdaptiveStep γ ηPrev θPrev dx dg * ‖dg‖ ≤ γ * ‖dx‖ := by
  by_cases hdg : dg = 0
  · subst hdg
    simp [mul_nonneg hγ (norm_nonneg dx)]
  · have hpos : 0 < 2 * ‖dg‖ := mul_pos two_pos (norm_pos_iff.mpr hdg)
    have hle := deltaAdaptiveStep_le_div γ ηPrev θPrev dx dg hdg
    calc
      2 * deltaAdaptiveStep γ ηPrev θPrev dx dg * ‖dg‖
        = deltaAdaptiveStep γ ηPrev θPrev dx dg * (2 * ‖dg‖) := by ring
      _ ≤ (γ * ‖dx‖ / (2 * ‖dg‖)) * (2 * ‖dg‖) :=
          mul_le_mul_of_nonneg_right hle hpos.le
      _ = γ * ‖dx‖ := div_mul_cancel₀ _ hpos.ne'

/-- If `‖dg‖ ≤ L * ‖dx‖` with `0 < L`, `0 ≤ γ`, `0 ≤ θPrev`, and `0 ≤ ηPrev`, then
`min ηPrev (γ / (2 * L)) ≤ deltaAdaptiveStep γ ηPrev θPrev dx dg`. -/
theorem min_div_le_deltaAdaptiveStep_of_lipschitz {γ ηPrev θPrev L : ℝ}
    (hγ : 0 ≤ γ) (hη : 0 ≤ ηPrev) (hθ : 0 ≤ θPrev) (hL : 0 < L) {dx dg : E}
    (hlip : ‖dg‖ ≤ L * ‖dx‖) :
    min ηPrev (γ / (2 * L)) ≤ deltaAdaptiveStep γ ηPrev θPrev dx dg := by
  have hsqrt_ge_one : 1 ≤ Real.sqrt (1 + θPrev) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + θPrev) := Real.sqrt_le_sqrt (by linarith)
  have hgrowth : min ηPrev (γ / (2 * L)) ≤ Real.sqrt (1 + θPrev) * ηPrev :=
    (min_le_left _ _).trans (le_mul_of_one_le_left hη hsqrt_ge_one)
  by_cases hdg : dg = 0
  · rw [hdg, deltaAdaptiveStep_zero_grad]
    exact hgrowth
  · rw [deltaAdaptiveStep_of_ne_zero _ _ _ _ _ hdg]
    refine le_min ?_ hgrowth
    have hdg_pos : 0 < ‖dg‖ := norm_pos_iff.mpr hdg
    have hdx_pos : 0 < ‖dx‖ := by
      by_contra hle
      have h0 : ‖dx‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      rw [h0, mul_zero] at hlip
      linarith
    have hratio : γ / (2 * L) ≤ γ * ‖dx‖ / (2 * ‖dg‖) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        γ * (2 * ‖dg‖) = 2 * γ * ‖dg‖ := by ring
        _ ≤ 2 * γ * (L * ‖dx‖) := mul_le_mul_of_nonneg_left hlip (by positivity)
        _ = γ * ‖dx‖ * (2 * L) := by ring
    exact (min_le_right _ _).trans hratio

section LocalLoop

variable [SMul ℝ E]

private def deltaLocalState (γ η₀ θ₀ : ℝ) (gUpd gEval : ℕ → E) (x₀ : E) :
    ℕ → E × ℝ × ℝ
  | 0 => (x₀, η₀, θ₀)
  | k + 1 =>
    let st := deltaLocalState γ η₀ θ₀ gUpd gEval x₀ k
    let xNext := st.1 - st.2.1 • gUpd k
    let ηNext := deltaAdaptiveStep γ st.2.1 st.2.2 (xNext - st.1) (gEval (k + 1) - gEval k)
    let θNext := if st.2.1 = 0 then 0 else ηNext / st.2.1
    (xNext, ηNext, θNext)

/-- Local parameter iterate `x_{t,k}^i` in the client inner loop. -/
def deltaLocalPt (γ η₀ θ₀ : ℝ) (gUpd gEval : ℕ → E) (x₀ : E) (k : ℕ) : E :=
  (deltaLocalState γ η₀ θ₀ gUpd gEval x₀ k).1

/-- Local adaptive step size `η_{t,k}^i` in the client inner loop. -/
def deltaLocalStepSize (γ η₀ θ₀ : ℝ) (gUpd gEval : ℕ → E) (x₀ : E) (k : ℕ) : ℝ :=
  (deltaLocalState γ η₀ θ₀ gUpd gEval x₀ k).2.1

/-- Step-size ratio `θ_{t,k}^i` in the client inner loop. -/
def deltaLocalRatio (γ η₀ θ₀ : ℝ) (gUpd gEval : ℕ → E) (x₀ : E) (k : ℕ) : ℝ :=
  (deltaLocalState γ η₀ θ₀ gUpd gEval x₀ k).2.2

/-- Initial local iterate `x_{t,0}^i = x_t`. -/
@[simp]
theorem deltaLocalPt_zero (γ η₀ θ₀ : ℝ) (gUpd gEval : ℕ → E) (x₀ : E) :
    deltaLocalPt γ η₀ θ₀ gUpd gEval x₀ 0 = x₀ := by
  unfold deltaLocalPt deltaLocalState; rfl

/-- Local gradient step `x_{k+1} = x_k - η_k • gUpd k`. -/
@[simp]
theorem deltaLocalPt_succ (γ η₀ θ₀ : ℝ) (gUpd gEval : ℕ → E) (x₀ : E) (k : ℕ) :
    deltaLocalPt γ η₀ θ₀ gUpd gEval x₀ (k + 1) =
      deltaLocalPt γ η₀ θ₀ gUpd gEval x₀ k -
        deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ k • gUpd k := by
  simp only [deltaLocalPt, deltaLocalStepSize, deltaLocalState]

/-- Initial local step size `η_{t,0}^i = η₀`. -/
@[simp]
theorem deltaLocalStepSize_zero (γ η₀ θ₀ : ℝ) (gUpd gEval : ℕ → E) (x₀ : E) :
    deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ 0 = η₀ := by
  unfold deltaLocalStepSize deltaLocalState; rfl

/-- Local step-size recurrence `η_{k+1}`. -/
@[simp]
theorem deltaLocalStepSize_succ (γ η₀ θ₀ : ℝ) (gUpd gEval : ℕ → E) (x₀ : E) (k : ℕ) :
    deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ (k + 1) =
      deltaAdaptiveStep γ (deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ k)
        (deltaLocalRatio γ η₀ θ₀ gUpd gEval x₀ k)
        (deltaLocalPt γ η₀ θ₀ gUpd gEval x₀ (k + 1) -
          deltaLocalPt γ η₀ θ₀ gUpd gEval x₀ k)
        (gEval (k + 1) - gEval k) := by
  simp only [deltaLocalPt, deltaLocalStepSize, deltaLocalRatio, deltaLocalState]

/-- Initial step-size ratio `θ_{t,0}^i = θ₀`. -/
@[simp]
theorem deltaLocalRatio_zero (γ η₀ θ₀ : ℝ) (gUpd gEval : ℕ → E) (x₀ : E) :
    deltaLocalRatio γ η₀ θ₀ gUpd gEval x₀ 0 = θ₀ := by
  unfold deltaLocalRatio deltaLocalState; rfl

/-- Step-size ratio recurrence `θ_{k+1} = η_{k+1} / η_k` (guarded at `η_k = 0`). -/
@[simp]
theorem deltaLocalRatio_succ (γ η₀ θ₀ : ℝ) (gUpd gEval : ℕ → E) (x₀ : E) (k : ℕ) :
    deltaLocalRatio γ η₀ θ₀ gUpd gEval x₀ (k + 1) =
      if deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ k = 0 then 0
      else deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ (k + 1) /
        deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ k := by
  simp only [deltaLocalStepSize, deltaLocalRatio, deltaLocalState]; rfl

/-- Telescoping sum representation of the `K`-step local displacement:
`x_K - x_0 = - ∑ k ∈ Finset.range K, η_k • gUpd k`. -/
theorem deltaLocalPt_sub_zero (γ η₀ θ₀ : ℝ) (gUpd gEval : ℕ → E) (x₀ : E) (K : ℕ) :
    deltaLocalPt γ η₀ θ₀ gUpd gEval x₀ K - x₀ =
      - ∑ k ∈ Finset.range K,
        deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ k • gUpd k := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [deltaLocalPt_succ, Finset.sum_range_succ]
    calc
      deltaLocalPt γ η₀ θ₀ gUpd gEval x₀ k -
          deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ k • gUpd k - x₀
        = (deltaLocalPt γ η₀ θ₀ gUpd gEval x₀ k - x₀) -
            deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ k • gUpd k := by abel
      _ = -(∑ j ∈ Finset.range k,
            deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ j • gUpd j) -
            deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ k • gUpd k := by rw [ih]
      _ = -(∑ j ∈ Finset.range k,
            deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ j • gUpd j +
            deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ k • gUpd k) := by abel

/-- Nonnegativity of `deltaLocalStepSize` and `deltaLocalRatio` for all `k : ℕ`. -/
theorem deltaLocalStepSize_nonneg {γ η₀ θ₀ : ℝ} (hγ : 0 ≤ γ) (hη : 0 ≤ η₀) (hθ : 0 ≤ θ₀)
    (gUpd gEval : ℕ → E) (x₀ : E) (k : ℕ) :
    0 ≤ deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ k ∧
      0 ≤ deltaLocalRatio γ η₀ θ₀ gUpd gEval x₀ k := by
  induction k with
  | zero => exact ⟨hη, hθ⟩
  | succ k ih =>
    have hη_next : 0 ≤ deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ (k + 1) := by
      rw [deltaLocalStepSize_succ]
      exact deltaAdaptiveStep_nonneg hγ ih.1 _ _
    refine ⟨hη_next, ?_⟩
    rw [deltaLocalRatio_succ]
    split_ifs
    · exact le_rfl
    · exact div_nonneg hη_next ih.1

/-- Ratio bound `θ_k ≤ max θ₀ 2` for all `k : ℕ` when `0 ≤ γ`, `0 ≤ η₀`, `0 ≤ θ₀`. -/
theorem deltaLocalRatio_le_max {γ η₀ θ₀ : ℝ} (hγ : 0 ≤ γ) (hη : 0 ≤ η₀) (hθ : 0 ≤ θ₀)
    (gUpd gEval : ℕ → E) (x₀ : E) (k : ℕ) :
    deltaLocalRatio γ η₀ θ₀ gUpd gEval x₀ k ≤ max θ₀ 2 := by
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
    rw [deltaLocalRatio_succ]
    split_ifs with h0
    · exact le_trans zero_le_two (le_max_right _ _)
    · have hnonneg := (deltaLocalStepSize_nonneg hγ hη hθ gUpd gEval x₀ k).1
      have hpos : 0 < deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ k :=
        lt_of_le_of_ne hnonneg (Ne.symm h0)
      have hstep : deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ (k + 1) ≤
          Real.sqrt (1 + deltaLocalRatio γ η₀ θ₀ gUpd gEval x₀ k) *
            deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ k := by
        rw [deltaLocalStepSize_succ]
        exact deltaAdaptiveStep_le_sqrt _ _ _ _ _
      have hdiv : deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ (k + 1) /
            deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ k ≤
          Real.sqrt (1 + deltaLocalRatio γ η₀ θ₀ gUpd gEval x₀ k) :=
        (div_le_iff₀ hpos).mpr hstep
      have hM : 2 ≤ max θ₀ 2 := le_max_right _ _
      have hsqrt_le : Real.sqrt (1 + deltaLocalRatio γ η₀ θ₀ gUpd gEval x₀ k) ≤ max θ₀ 2 := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [ih, hM]
      exact hdiv.trans hsqrt_le

/-- Exponential-in-`k` upper bound on the local adaptive step size:
`η_k ≤ (max θ₀ 2) ^ k * η₀`. -/
theorem deltaLocalStepSize_le {γ η₀ θ₀ : ℝ} (hγ : 0 ≤ γ) (hη : 0 ≤ η₀) (hθ : 0 ≤ θ₀)
    (gUpd gEval : ℕ → E) (x₀ : E) (k : ℕ) :
    deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ k ≤ (max θ₀ 2) ^ k * η₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnonneg := deltaLocalStepSize_nonneg hγ hη hθ gUpd gEval x₀ k
    have hle := deltaAdaptiveStep_le_sqrt γ
      (deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ k)
      (deltaLocalRatio γ η₀ θ₀ gUpd gEval x₀ k)
      (deltaLocalPt γ η₀ θ₀ gUpd gEval x₀ (k + 1) - deltaLocalPt γ η₀ θ₀ gUpd gEval x₀ k)
      (gEval (k + 1) - gEval k)
    have hM : 2 ≤ max θ₀ 2 := le_max_right _ _
    have hsqrt_le : Real.sqrt (1 + deltaLocalRatio γ η₀ θ₀ gUpd gEval x₀ k) ≤ max θ₀ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [deltaLocalRatio_le_max hγ hη hθ gUpd gEval x₀ k, hM]
    calc
      deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ (k + 1)
        ≤ Real.sqrt (1 + deltaLocalRatio γ η₀ θ₀ gUpd gEval x₀ k) *
            deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ k := by
          simpa [deltaLocalStepSize_succ] using hle
      _ ≤ max θ₀ 2 * ((max θ₀ 2) ^ k * η₀) :=
          mul_le_mul hsqrt_le ih hnonneg.1 (by positivity)
      _ = (max θ₀ 2) ^ (k + 1) * η₀ := by rw [pow_succ']; ring

/-- Deterministic Lipschitz lower bound on the local adaptive step size: when `gEval k = g x_k`
with `L`-Lipschitz `g` (`0 < L`) on the local iterates, `min η₀ (γ / (2 * L)) ≤ η_k`. -/
theorem min_div_le_deltaLocalStepSize {γ η₀ θ₀ L : ℝ}
    (hγ : 0 ≤ γ) (hη : 0 ≤ η₀) (hθ : 0 ≤ θ₀) (hL : 0 < L)
    (gUpd gEval : ℕ → E) (x₀ : E)
    (hlip : ∀ k : ℕ, ‖gEval (k + 1) - gEval k‖ ≤
      L * ‖deltaLocalPt γ η₀ θ₀ gUpd gEval x₀ (k + 1) -
        deltaLocalPt γ η₀ θ₀ gUpd gEval x₀ k‖)
    (k : ℕ) :
    min η₀ (γ / (2 * L)) ≤ deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ k := by
  induction k with
  | zero => exact min_le_left _ _
  | succ k ih =>
    have hnonneg := deltaLocalStepSize_nonneg hγ hη hθ gUpd gEval x₀ k
    have hmin_step := min_div_le_deltaAdaptiveStep_of_lipschitz hγ hnonneg.1 hnonneg.2 hL (hlip k)
    have hmono : min η₀ (γ / (2 * L)) ≤
        min (deltaLocalStepSize γ η₀ θ₀ gUpd gEval x₀ k) (γ / (2 * L)) :=
      le_min ih (min_le_right _ _)
    rw [deltaLocalStepSize_succ]
    exact hmono.trans hmin_step

end LocalLoop

section DeterministicLoop

variable [Module ℝ E]

private def detDeltaState (γ η₀ θ₀ : ℝ) (g : E → E) (x₀ : E) : ℕ → E × ℝ × ℝ
  | 0 => (x₀, η₀, θ₀)
  | k + 1 =>
    let st := detDeltaState γ η₀ θ₀ g x₀ k
    let xNext := st.1 - st.2.1 • g st.1
    let ηNext := deltaAdaptiveStep γ st.2.1 st.2.2 (xNext - st.1) (g xNext - g st.1)
    let θNext := if st.2.1 = 0 then 0 else ηNext / st.2.1
    (xNext, ηNext, θNext)

/-- Deterministic locality-adaptive iterate sequence for gradient map `g : E → E`. -/
def detDeltaPt (γ η₀ θ₀ : ℝ) (g : E → E) (x₀ : E) (k : ℕ) : E :=
  (detDeltaState γ η₀ θ₀ g x₀ k).1

/-- Deterministic locality-adaptive step-size sequence for gradient map `g : E → E`. -/
def detDeltaStep (γ η₀ θ₀ : ℝ) (g : E → E) (x₀ : E) (k : ℕ) : ℝ :=
  (detDeltaState γ η₀ θ₀ g x₀ k).2.1

/-- Deterministic locality-adaptive step-size ratio sequence for gradient map `g : E → E`. -/
def detDeltaRatio (γ η₀ θ₀ : ℝ) (g : E → E) (x₀ : E) (k : ℕ) : ℝ :=
  (detDeltaState γ η₀ θ₀ g x₀ k).2.2

/-- Initial deterministic iterate `x_0`. -/
@[simp]
theorem detDeltaPt_zero (γ η₀ θ₀ : ℝ) (g : E → E) (x₀ : E) :
    detDeltaPt γ η₀ θ₀ g x₀ 0 = x₀ := by
  unfold detDeltaPt detDeltaState; rfl

/-- Deterministic gradient update `x_{k+1} = x_k - η_k • g x_k`. -/
@[simp]
theorem detDeltaPt_succ (γ η₀ θ₀ : ℝ) (g : E → E) (x₀ : E) (k : ℕ) :
    detDeltaPt γ η₀ θ₀ g x₀ (k + 1) =
      detDeltaPt γ η₀ θ₀ g x₀ k -
        detDeltaStep γ η₀ θ₀ g x₀ k • g (detDeltaPt γ η₀ θ₀ g x₀ k) := by
  simp only [detDeltaPt, detDeltaStep, detDeltaState]

/-- Initial deterministic step size `η_0`. -/
@[simp]
theorem detDeltaStep_zero (γ η₀ θ₀ : ℝ) (g : E → E) (x₀ : E) :
    detDeltaStep γ η₀ θ₀ g x₀ 0 = η₀ := by
  unfold detDeltaStep detDeltaState; rfl

/-- Deterministic adaptive step-size update `η_{k+1}`. -/
@[simp]
theorem detDeltaStep_succ (γ η₀ θ₀ : ℝ) (g : E → E) (x₀ : E) (k : ℕ) :
    detDeltaStep γ η₀ θ₀ g x₀ (k + 1) =
      deltaAdaptiveStep γ (detDeltaStep γ η₀ θ₀ g x₀ k)
        (detDeltaRatio γ η₀ θ₀ g x₀ k)
        (detDeltaPt γ η₀ θ₀ g x₀ (k + 1) - detDeltaPt γ η₀ θ₀ g x₀ k)
        (g (detDeltaPt γ η₀ θ₀ g x₀ (k + 1)) - g (detDeltaPt γ η₀ θ₀ g x₀ k)) := by
  simp only [detDeltaPt, detDeltaStep, detDeltaRatio, detDeltaState]

/-- Initial deterministic step-size ratio `θ_0`. -/
@[simp]
theorem detDeltaRatio_zero (γ η₀ θ₀ : ℝ) (g : E → E) (x₀ : E) :
    detDeltaRatio γ η₀ θ₀ g x₀ 0 = θ₀ := by
  unfold detDeltaRatio detDeltaState; rfl

/-- Deterministic step-size ratio update `θ_{k+1} = η_{k+1} / η_k`. -/
@[simp]
theorem detDeltaRatio_succ (γ η₀ θ₀ : ℝ) (g : E → E) (x₀ : E) (k : ℕ) :
    detDeltaRatio γ η₀ θ₀ g x₀ (k + 1) =
      if detDeltaStep γ η₀ θ₀ g x₀ k = 0 then 0
      else detDeltaStep γ η₀ θ₀ g x₀ (k + 1) / detDeltaStep γ η₀ θ₀ g x₀ k := by
  simp only [detDeltaStep, detDeltaRatio, detDeltaState]; rfl

private theorem detDeltaState_eq_deltaLocalState (γ η₀ θ₀ : ℝ) (g : E → E) (x₀ : E) (k : ℕ) :
    detDeltaState γ η₀ θ₀ g x₀ k =
      deltaLocalState γ η₀ θ₀
        (fun j ↦ g (detDeltaPt γ η₀ θ₀ g x₀ j))
        (fun j ↦ g (detDeltaPt γ η₀ θ₀ g x₀ j)) x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (let st := detDeltaState γ η₀ θ₀ g x₀ k
      let xNext := st.1 - st.2.1 • g st.1
      let ηNext := deltaAdaptiveStep γ st.2.1 st.2.2 (xNext - st.1) (g xNext - g st.1)
      let θNext := if st.2.1 = 0 then 0 else ηNext / st.2.1
      (xNext, ηNext, θNext)) = _
    rw [ih]
    have hx : (deltaLocalState γ η₀ θ₀
        (fun j ↦ g (detDeltaPt γ η₀ θ₀ g x₀ j))
        (fun j ↦ g (detDeltaPt γ η₀ θ₀ g x₀ j)) x₀ k).1 =
        detDeltaPt γ η₀ θ₀ g x₀ k := by
      rw [detDeltaPt, ih]
    have hxSucc : detDeltaPt γ η₀ θ₀ g x₀ (k + 1) =
        detDeltaPt γ η₀ θ₀ g x₀ k -
          (deltaLocalState γ η₀ θ₀
            (fun j ↦ g (detDeltaPt γ η₀ θ₀ g x₀ j))
            (fun j ↦ g (detDeltaPt γ η₀ θ₀ g x₀ j)) x₀ k).2.1 •
            g (detDeltaPt γ η₀ θ₀ g x₀ k) := by
      rw [detDeltaPt_succ, detDeltaStep, ih]
    dsimp only [deltaLocalState]
    simp only [hx, hxSucc]

/-- `detDeltaPt` coincides with `deltaLocalPt` evaluated along the trajectory gradients. -/
theorem detDeltaPt_eq_deltaLocalPt (γ η₀ θ₀ : ℝ) (g : E → E) (x₀ : E) (k : ℕ) :
    detDeltaPt γ η₀ θ₀ g x₀ k =
      deltaLocalPt γ η₀ θ₀
        (fun j ↦ g (detDeltaPt γ η₀ θ₀ g x₀ j))
        (fun j ↦ g (detDeltaPt γ η₀ θ₀ g x₀ j)) x₀ k := by
  rw [detDeltaPt, deltaLocalPt, detDeltaState_eq_deltaLocalState]

/-- `detDeltaStep` coincides with `deltaLocalStepSize` along the trajectory gradients. -/
theorem detDeltaStep_eq_deltaLocalStepSize (γ η₀ θ₀ : ℝ) (g : E → E) (x₀ : E) (k : ℕ) :
    detDeltaStep γ η₀ θ₀ g x₀ k =
      deltaLocalStepSize γ η₀ θ₀
        (fun j ↦ g (detDeltaPt γ η₀ θ₀ g x₀ j))
        (fun j ↦ g (detDeltaPt γ η₀ θ₀ g x₀ j)) x₀ k := by
  rw [detDeltaStep, deltaLocalStepSize, detDeltaState_eq_deltaLocalState]

/-- `detDeltaRatio` coincides with `deltaLocalRatio` along the trajectory gradients. -/
theorem detDeltaRatio_eq_deltaLocalRatio (γ η₀ θ₀ : ℝ) (g : E → E) (x₀ : E) (k : ℕ) :
    detDeltaRatio γ η₀ θ₀ g x₀ k =
      deltaLocalRatio γ η₀ θ₀
        (fun j ↦ g (detDeltaPt γ η₀ θ₀ g x₀ j))
        (fun j ↦ g (detDeltaPt γ η₀ θ₀ g x₀ j)) x₀ k := by
  rw [detDeltaRatio, deltaLocalRatio, detDeltaState_eq_deltaLocalState]

/-- Nonnegativity of `detDeltaStep` and `detDeltaRatio` for all `k : ℕ`. -/
theorem detDeltaStep_nonneg {γ η₀ θ₀ : ℝ} (hγ : 0 ≤ γ) (hη : 0 ≤ η₀) (hθ : 0 ≤ θ₀)
    (g : E → E) (x₀ : E) (k : ℕ) :
    0 ≤ detDeltaStep γ η₀ θ₀ g x₀ k ∧ 0 ≤ detDeltaRatio γ η₀ θ₀ g x₀ k := by
  rw [detDeltaStep_eq_deltaLocalStepSize, detDeltaRatio_eq_deltaLocalRatio]
  exact deltaLocalStepSize_nonneg hγ hη hθ _ _ x₀ k

/-- Strict positivity of `detDeltaStep` when `0 < γ`, `0 < η₀`, and `0 ≤ θ₀`. -/
theorem detDeltaStep_pos {γ η₀ θ₀ : ℝ} (hγ : 0 < γ) (hη : 0 < η₀) (hθ : 0 ≤ θ₀)
    (g : E → E) (x₀ : E) (k : ℕ) :
    0 < detDeltaStep γ η₀ θ₀ g x₀ k := by
  induction k with
  | zero => simpa using hη
  | succ k ih =>
    have hθ_nonneg := (detDeltaStep_nonneg hγ.le hη.le hθ g x₀ k).2
    have hsqrt : 0 < Real.sqrt (1 + detDeltaRatio γ η₀ θ₀ g x₀ k) *
        detDeltaStep γ η₀ θ₀ g x₀ k :=
      mul_pos (Real.sqrt_pos.mpr (by linarith)) ih
    rw [detDeltaStep_succ]
    by_cases hdg : g (detDeltaPt γ η₀ θ₀ g x₀ (k + 1)) - g (detDeltaPt γ η₀ θ₀ g x₀ k) = 0
    · rw [hdg, deltaAdaptiveStep_zero_grad]
      exact hsqrt
    · rw [deltaAdaptiveStep_of_ne_zero _ _ _ _ _ hdg]
      have hdx : detDeltaPt γ η₀ θ₀ g x₀ (k + 1) - detDeltaPt γ η₀ θ₀ g x₀ k ≠ 0 := by
        intro h0
        have heq : detDeltaPt γ η₀ θ₀ g x₀ (k + 1) = detDeltaPt γ η₀ θ₀ g x₀ k :=
          sub_eq_zero.mp h0
        exact hdg (by rw [heq, sub_self])
      have hratio : 0 < γ * ‖detDeltaPt γ η₀ θ₀ g x₀ (k + 1) - detDeltaPt γ η₀ θ₀ g x₀ k‖ /
          (2 * ‖g (detDeltaPt γ η₀ θ₀ g x₀ (k + 1)) - g (detDeltaPt γ η₀ θ₀ g x₀ k)‖) :=
        div_pos (mul_pos hγ (norm_pos_iff.mpr hdx)) (mul_pos two_pos (norm_pos_iff.mpr hdg))
      exact lt_min hratio hsqrt

/-- Exponential-in-`k` upper bound `detDeltaStep γ η₀ θ₀ g x₀ k ≤ (max θ₀ 2) ^ k * η₀`. -/
theorem detDeltaStep_le {γ η₀ θ₀ : ℝ} (hγ : 0 ≤ γ) (hη : 0 ≤ η₀) (hθ : 0 ≤ θ₀)
    (g : E → E) (x₀ : E) (k : ℕ) :
    detDeltaStep γ η₀ θ₀ g x₀ k ≤ (max θ₀ 2) ^ k * η₀ := by
  rw [detDeltaStep_eq_deltaLocalStepSize]
  exact deltaLocalStepSize_le hγ hη hθ _ _ x₀ k

/-- Telescoping sum representation of the `K`-step deterministic displacement. -/
theorem detDeltaPt_sub_zero (γ η₀ θ₀ : ℝ) (g : E → E) (x₀ : E) (K : ℕ) :
    detDeltaPt γ η₀ θ₀ g x₀ K - x₀ =
      - ∑ k ∈ Finset.range K,
        detDeltaStep γ η₀ θ₀ g x₀ k • g (detDeltaPt γ η₀ θ₀ g x₀ k) := by
  rw [detDeltaPt_eq_deltaLocalPt]
  simpa [detDeltaStep_eq_deltaLocalStepSize] using
    deltaLocalPt_sub_zero γ η₀ θ₀
      (fun j ↦ g (detDeltaPt γ η₀ θ₀ g x₀ j))
      (fun j ↦ g (detDeltaPt γ η₀ θ₀ g x₀ j)) x₀ K

/-- Growth-cap bound on step size product: `η_{k+1} * θ_{k+1} ≤ (1 + θ_k) * η_k`. -/
theorem detDeltaStep_mul_ratio_le {γ η₀ θ₀ : ℝ} (hγ : 0 < γ) (hη : 0 < η₀) (hθ : 0 ≤ θ₀)
    (g : E → E) (x₀ : E) (k : ℕ) :
    detDeltaStep γ η₀ θ₀ g x₀ (k + 1) * detDeltaRatio γ η₀ θ₀ g x₀ (k + 1) ≤
      (1 + detDeltaRatio γ η₀ θ₀ g x₀ k) * detDeltaStep γ η₀ θ₀ g x₀ k := by
  have hk_pos : 0 < detDeltaStep γ η₀ θ₀ g x₀ k := detDeltaStep_pos hγ hη hθ g x₀ k
  have hk_nonneg : 0 ≤ detDeltaStep γ η₀ θ₀ g x₀ (k + 1) :=
    (detDeltaStep_nonneg hγ.le hη.le hθ g x₀ (k + 1)).1
  have hθk_nonneg : 0 ≤ detDeltaRatio γ η₀ θ₀ g x₀ k :=
    (detDeltaStep_nonneg hγ.le hη.le hθ g x₀ k).2
  have hsqrt : detDeltaStep γ η₀ θ₀ g x₀ (k + 1) ≤
      Real.sqrt (1 + detDeltaRatio γ η₀ θ₀ g x₀ k) * detDeltaStep γ η₀ θ₀ g x₀ k := by
    rw [detDeltaStep_succ]
    exact deltaAdaptiveStep_le_sqrt _ _ _ _ _
  have hsq : detDeltaStep γ η₀ θ₀ g x₀ (k + 1) ^ 2 ≤
      (1 + detDeltaRatio γ η₀ θ₀ g x₀ k) * detDeltaStep γ η₀ θ₀ g x₀ k ^ 2 := by
    calc
      detDeltaStep γ η₀ θ₀ g x₀ (k + 1) ^ 2
        ≤ (Real.sqrt (1 + detDeltaRatio γ η₀ θ₀ g x₀ k) * detDeltaStep γ η₀ θ₀ g x₀ k) ^ 2 :=
          pow_le_pow_left₀ hk_nonneg hsqrt 2
      _ = (1 + detDeltaRatio γ η₀ θ₀ g x₀ k) * detDeltaStep γ η₀ θ₀ g x₀ k ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]
  have hne : detDeltaStep γ η₀ θ₀ g x₀ k ≠ 0 := hk_pos.ne'
  simp only [detDeltaRatio_succ, hne, ↓reduceIte]
  calc
    detDeltaStep γ η₀ θ₀ g x₀ (k + 1) *
        (detDeltaStep γ η₀ θ₀ g x₀ (k + 1) / detDeltaStep γ η₀ θ₀ g x₀ k)
      = detDeltaStep γ η₀ θ₀ g x₀ (k + 1) ^ 2 / detDeltaStep γ η₀ θ₀ g x₀ k := by ring
    _ ≤ ((1 + detDeltaRatio γ η₀ θ₀ g x₀ k) * detDeltaStep γ η₀ θ₀ g x₀ k ^ 2) /
          detDeltaStep γ η₀ θ₀ g x₀ k :=
        div_le_div_of_nonneg_right hsq hk_pos.le
    _ = (1 + detDeltaRatio γ η₀ θ₀ g x₀ k) * detDeltaStep γ η₀ θ₀ g x₀ k := by
        field_simp [hne]

/-- Local smoothness ratio bound in multiplicative form for deterministic steps `k + 1`. -/
theorem two_mul_detDeltaStep_mul_norm_le {γ η₀ θ₀ : ℝ} (hγ : 0 ≤ γ)
    (g : E → E) (x₀ : E) (k : ℕ) :
    2 * detDeltaStep γ η₀ θ₀ g x₀ (k + 1) *
        ‖g (detDeltaPt γ η₀ θ₀ g x₀ (k + 1)) - g (detDeltaPt γ η₀ θ₀ g x₀ k)‖ ≤
      γ * ‖detDeltaPt γ η₀ θ₀ g x₀ (k + 1) - detDeltaPt γ η₀ θ₀ g x₀ k‖ := by
  rw [detDeltaStep_succ]
  exact two_mul_deltaAdaptiveStep_mul_norm_le hγ _ _

/-- Deterministic Lipschitz lower bound along the first `N` iterates: if `‖g x_{j+1} - g x_j‖ ≤
L * ‖x_{j+1} - x_j‖` for all `j < k`, then `min η₀ (γ / (2 * L)) ≤ detDeltaStep γ η₀ θ₀ g x₀ k`. -/
theorem min_div_le_detDeltaStep_of_lipschitz {γ η₀ θ₀ L : ℝ}
    (hγ : 0 ≤ γ) (hη : 0 ≤ η₀) (hθ : 0 ≤ θ₀) (hL : 0 < L)
    (g : E → E) (x₀ : E) {k : ℕ}
    (hlip : ∀ j : ℕ, j < k →
      ‖g (detDeltaPt γ η₀ θ₀ g x₀ (j + 1)) - g (detDeltaPt γ η₀ θ₀ g x₀ j)‖ ≤
        L * ‖detDeltaPt γ η₀ θ₀ g x₀ (j + 1) - detDeltaPt γ η₀ θ₀ g x₀ j‖) :
    min η₀ (γ / (2 * L)) ≤ detDeltaStep γ η₀ θ₀ g x₀ k := by
  induction k with
  | zero => rw [detDeltaStep_zero]; exact min_le_left _ _
  | succ k ih =>
    have ihk := ih fun j hj ↦ hlip j (Nat.lt_succ_of_lt hj)
    have hnonneg := detDeltaStep_nonneg hγ hη hθ g x₀ k
    have hstep := min_div_le_deltaAdaptiveStep_of_lipschitz hγ hnonneg.1 hnonneg.2 hL
      (hlip k (Nat.lt_succ_self k))
    have hmono : min η₀ (γ / (2 * L)) ≤
        min (detDeltaStep γ η₀ θ₀ g x₀ k) (γ / (2 * L)) :=
      le_min ihk (min_le_right _ _)
    rw [detDeltaStep_succ]
    exact hmono.trans hstep

end DeterministicLoop

end AdaptiveStep

/-! ### Standing assumptions (`assump:all`, `eq:bounded-grad`, `eq:bounded-heterogeneity`) -/

section Assumptions

variable {ι E : Type*}

/-- Uniform bounded-gradient assumption: `∀ i x, ‖g i x‖ ≤ G`. -/
def HasBoundedGrad [NormedAddCommGroup E] (G : ℝ) (g : ι → E → E) : Prop :=
  ∀ i : ι, ∀ x : E, ‖g i x‖ ≤ G

/-- Definitional unfolding of `HasBoundedGrad`. -/
theorem hasBoundedGrad_def [NormedAddCommGroup E] (G : ℝ) (g : ι → E → E) :
    HasBoundedGrad G g = (∀ i : ι, ∀ x : E, ‖g i x‖ ≤ G) := by
  unfold HasBoundedGrad; rfl

/-- Characterization of `HasBoundedGrad`. -/
@[simp, grind =]
theorem hasBoundedGrad_iff [NormedAddCommGroup E] (G : ℝ) (g : ι → E → E) :
    HasBoundedGrad G g ↔ ∀ i : ι, ∀ x : E, ‖g i x‖ ≤ G := by
  unfold HasBoundedGrad; rfl

section Heterogeneity

variable [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Strong-growth gradient heterogeneity assumption:
`∀ i x, ‖g i x - avgGrad g x‖ ^ 2 ≤ ρ * ‖avgGrad g x‖ ^ 2`. -/
def HasBoundedHeterogeneity (ρ : ℝ) (g : ι → E → E) : Prop :=
  ∀ i : ι, ∀ x : E, ‖g i x - avgGrad g x‖ ^ 2 ≤ ρ * ‖avgGrad g x‖ ^ 2

/-- Definitional unfolding of `HasBoundedHeterogeneity`. -/
theorem hasBoundedHeterogeneity_def (ρ : ℝ) (g : ι → E → E) :
    HasBoundedHeterogeneity ρ g =
      (∀ i : ι, ∀ x : E, ‖g i x - avgGrad g x‖ ^ 2 ≤ ρ * ‖avgGrad g x‖ ^ 2) := by
  unfold HasBoundedHeterogeneity; rfl

/-- Characterization of `HasBoundedHeterogeneity`. -/
@[simp, grind =]
theorem hasBoundedHeterogeneity_iff (ρ : ℝ) (g : ι → E → E) :
    HasBoundedHeterogeneity ρ g ↔
      ∀ i : ι, ∀ x : E, ‖g i x - avgGrad g x‖ ^ 2 ≤ ρ * ‖avgGrad g x‖ ^ 2 := by
  unfold HasBoundedHeterogeneity; rfl

/-- Cauchy–Schwarz consequence of `HasBoundedHeterogeneity` for `0 ≤ ρ`:
`‖g i x - avgGrad g x‖ ≤ √ρ * ‖avgGrad g x‖`. -/
theorem HasBoundedHeterogeneity.norm_sub_le {ρ : ℝ} (hρ : 0 ≤ ρ) {g : ι → E → E}
    (hhet : HasBoundedHeterogeneity ρ g) (i : ι) (x : E) :
    ‖g i x - avgGrad g x‖ ≤ Real.sqrt ρ * ‖avgGrad g x‖ := by
  have hsq : ‖g i x - avgGrad g x‖ ^ 2 ≤ (Real.sqrt ρ * ‖avgGrad g x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hρ]
    exact hhet i x
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

end Heterogeneity

end Assumptions

end Papers.arxiv_2306_11201
