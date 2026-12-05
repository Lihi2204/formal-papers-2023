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

public import Papers.arxiv_2306_11201.NonconvexConvergence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# End-to-End Mini-Batch Stochastic Algorithm and Joint Non-Vacuity Witness for DELTA-SGD

This module connects the expected client objective `stochClientObj`, mini-batch stochastic gradient
`miniBatchGrad`, unbiasedness and variance-reduction lemmas (`integral_miniBatchGrad_eq`,
`integral_norm_sq_miniBatchGrad_sub_le`), and locality-adaptive local loop (`deltaAdaptiveStep`,
`deltaLocalPt`, `deltaLocalStepSize`, `deltaLocalRatio`) from `Defs.lean` end-to-end into the
filtered stochastic nonconvex convergence bound (`nonconvex_convergence_stochastic_deltaLocal`) from
`NonconvexConvergence.lean`, and constructs a concrete non-degenerate joint non-vacuity witness for
both the deterministic and stochastic convergence theorems under standard Lean axioms.

## Main declarations

* `miniBatchLocalPt`, `miniBatchLocalStepSize`, `miniBatchLocalRatio`,
  `miniBatchLocalPt_eq_deltaLocalPt`, `miniBatchLocalStepSize_eq_deltaLocalStepSize`,
  `miniBatchLocalRatio_eq_deltaLocalRatio`: client inner-loop recurrence driven directly by sample
  gradient `G` and mini-batch streams `BUpd`, `BEval`, and its exact equivalence with
  `deltaLocalPt`, `deltaLocalStepSize`, and `deltaLocalRatio` evaluated along `miniBatchGrad`.
* `condExp_miniBatchGrad_eq_of_indep`, `mul_integral_norm_sq_miniBatchGrad_le_of_indep`:
  conditional unbiasedness and $\sigma^2 / b$ variance reduction for `miniBatchGrad` at a
  filtration-measurable iterate `X` under an independent i.i.d. mini-batch draw `B`.
* `nonconvex_convergence_stochastic_miniBatch`: end-to-end stochastic convergence rate for
  distributed locality-adaptive SGD on `stochClientObj` with `miniBatchGrad` and `miniBatchLocalPt`.
* `nonconvex_repaired_nonvacuity_witness`: concrete `Fin 2` heterogeneous pseudo-Huber witness on
  `ℝ` simultaneously inhabiting the deterministic local-smoothness convergence theorem (with
  $K = 2$ and explicit uniform smoothness $\tilde{L} = 5$ across all $T > 0$) and the end-to-end
  mini-batch stochastic convergence theorem on a genuine finite product probability space with
  partial client participation ($s = 1 < m = 2$), multi-step adaptive updates ($K = 2$), batch size
  $b = 2$, and strictly positive mini-batch gradient variance ($1 / 2 > 0$).

## Source correspondence

From `adaptive-FL-ICLR2024.tex` (`arXiv:2306.11201v1`):
* `\label{eq:obj}`, `\label{thm:nonconvex}`:
  `miniBatchLocalPt`, `miniBatchLocalStepSize`, `miniBatchLocalRatio`,
  `condExp_miniBatchGrad_eq_of_indep`, `mul_integral_norm_sq_miniBatchGrad_le_of_indep`,
  `nonconvex_convergence_stochastic_miniBatch`, `nonconvex_repaired_nonvacuity_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped RealInnerProductSpace ENNReal

namespace Papers.arxiv_2306_11201

/-! ### Mini-batch locality-adaptive client inner loop -/

section MiniBatchLocalLoop

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def miniBatchLocalState {b : ℕ} (γ η₀ θ₀ : ℝ) (G : E → Z → E)
    (BUpd BEval : ℕ → Fin b → Z) (x₀ : E) : ℕ → E × ℝ × ℝ
  | 0 => (x₀, η₀, θ₀)
  | k + 1 =>
    let st := miniBatchLocalState γ η₀ θ₀ G BUpd BEval x₀ k
    let xNext := st.1 - st.2.1 • miniBatchGrad G st.1 (BUpd k)
    let dg := miniBatchGrad G xNext (BEval (k + 1)) - miniBatchGrad G st.1 (BEval k)
    let ηNext := deltaAdaptiveStep γ st.2.1 st.2.2 (xNext - st.1) dg
    let θNext := if st.2.1 = 0 then 0 else ηNext / st.2.1
    (xNext, ηNext, θNext)

/-- Client inner-loop iterate `x_{t,k}^i` driven directly by sample gradient `G` and update and
evaluation mini-batch streams `BUpd` and `BEval`. -/
def miniBatchLocalPt {b : ℕ} (γ η₀ θ₀ : ℝ) (G : E → Z → E) (BUpd BEval : ℕ → Fin b → Z)
    (x₀ : E) (k : ℕ) : E :=
  (miniBatchLocalState γ η₀ θ₀ G BUpd BEval x₀ k).1

/-- Client inner-loop adaptive step size `η_{t,k}^i` driven by `G`, `BUpd`, and `BEval`. -/
def miniBatchLocalStepSize {b : ℕ} (γ η₀ θ₀ : ℝ) (G : E → Z → E) (BUpd BEval : ℕ → Fin b → Z)
    (x₀ : E) (k : ℕ) : ℝ :=
  (miniBatchLocalState γ η₀ θ₀ G BUpd BEval x₀ k).2.1

/-- Client inner-loop step-size ratio `θ_{t,k}^i` driven by `G`, `BUpd`, and `BEval`. -/
def miniBatchLocalRatio {b : ℕ} (γ η₀ θ₀ : ℝ) (G : E → Z → E) (BUpd BEval : ℕ → Fin b → Z)
    (x₀ : E) (k : ℕ) : ℝ :=
  (miniBatchLocalState γ η₀ θ₀ G BUpd BEval x₀ k).2.2

/-- Initial iterate of `miniBatchLocalPt`. -/
@[simp]
theorem miniBatchLocalPt_zero {b : ℕ} (γ η₀ θ₀ : ℝ) (G : E → Z → E)
    (BUpd BEval : ℕ → Fin b → Z) (x₀ : E) :
    miniBatchLocalPt γ η₀ θ₀ G BUpd BEval x₀ 0 = x₀ := by
  simp [miniBatchLocalPt, miniBatchLocalState]

/-- Inner-loop gradient step of `miniBatchLocalPt`. -/
@[simp]
theorem miniBatchLocalPt_succ {b : ℕ} (γ η₀ θ₀ : ℝ) (G : E → Z → E)
    (BUpd BEval : ℕ → Fin b → Z) (x₀ : E) (k : ℕ) :
    miniBatchLocalPt γ η₀ θ₀ G BUpd BEval x₀ (k + 1) =
      miniBatchLocalPt γ η₀ θ₀ G BUpd BEval x₀ k -
        miniBatchLocalStepSize γ η₀ θ₀ G BUpd BEval x₀ k •
          miniBatchGrad G (miniBatchLocalPt γ η₀ θ₀ G BUpd BEval x₀ k) (BUpd k) := by
  simp only [miniBatchLocalPt, miniBatchLocalStepSize, miniBatchLocalState]

/-- Initial adaptive step size of `miniBatchLocalStepSize`. -/
@[simp]
theorem miniBatchLocalStepSize_zero {b : ℕ} (γ η₀ θ₀ : ℝ) (G : E → Z → E)
    (BUpd BEval : ℕ → Fin b → Z) (x₀ : E) :
    miniBatchLocalStepSize γ η₀ θ₀ G BUpd BEval x₀ 0 = η₀ := by
  simp [miniBatchLocalStepSize, miniBatchLocalState]

/-- Adaptive step-size recurrence of `miniBatchLocalStepSize`. -/
@[simp]
theorem miniBatchLocalStepSize_succ {b : ℕ} (γ η₀ θ₀ : ℝ) (G : E → Z → E)
    (BUpd BEval : ℕ → Fin b → Z) (x₀ : E) (k : ℕ) :
    miniBatchLocalStepSize γ η₀ θ₀ G BUpd BEval x₀ (k + 1) =
      deltaAdaptiveStep γ (miniBatchLocalStepSize γ η₀ θ₀ G BUpd BEval x₀ k)
        (miniBatchLocalRatio γ η₀ θ₀ G BUpd BEval x₀ k)
        (miniBatchLocalPt γ η₀ θ₀ G BUpd BEval x₀ (k + 1) -
          miniBatchLocalPt γ η₀ θ₀ G BUpd BEval x₀ k)
        (miniBatchGrad G (miniBatchLocalPt γ η₀ θ₀ G BUpd BEval x₀ (k + 1)) (BEval (k + 1)) -
          miniBatchGrad G (miniBatchLocalPt γ η₀ θ₀ G BUpd BEval x₀ k) (BEval k)) := by
  simp only [miniBatchLocalPt, miniBatchLocalStepSize, miniBatchLocalRatio, miniBatchLocalState]

/-- Initial step-size ratio of `miniBatchLocalRatio`. -/
@[simp]
theorem miniBatchLocalRatio_zero {b : ℕ} (γ η₀ θ₀ : ℝ) (G : E → Z → E)
    (BUpd BEval : ℕ → Fin b → Z) (x₀ : E) :
    miniBatchLocalRatio γ η₀ θ₀ G BUpd BEval x₀ 0 = θ₀ := by
  simp [miniBatchLocalRatio, miniBatchLocalState]

/-- Step-size ratio recurrence of `miniBatchLocalRatio`. -/
@[simp]
theorem miniBatchLocalRatio_succ {b : ℕ} (γ η₀ θ₀ : ℝ) (G : E → Z → E)
    (BUpd BEval : ℕ → Fin b → Z) (x₀ : E) (k : ℕ) :
    miniBatchLocalRatio γ η₀ θ₀ G BUpd BEval x₀ (k + 1) =
      if miniBatchLocalStepSize γ η₀ θ₀ G BUpd BEval x₀ k = 0 then 0
      else miniBatchLocalStepSize γ η₀ θ₀ G BUpd BEval x₀ (k + 1) /
        miniBatchLocalStepSize γ η₀ θ₀ G BUpd BEval x₀ k := by
  simp only [miniBatchLocalStepSize, miniBatchLocalRatio, miniBatchLocalState]; rfl

private lemma miniBatchLocal_eq_deltaLocal_all {b : ℕ} (γ η₀ θ₀ : ℝ) (G : E → Z → E)
    (BUpd BEval : ℕ → Fin b → Z) (x₀ : E) :
    let gU := fun j ↦ miniBatchGrad G (miniBatchLocalPt γ η₀ θ₀ G BUpd BEval x₀ j) (BUpd j)
    let gE := fun j ↦ miniBatchGrad G (miniBatchLocalPt γ η₀ θ₀ G BUpd BEval x₀ j) (BEval j)
    ∀ k : ℕ,
      miniBatchLocalPt γ η₀ θ₀ G BUpd BEval x₀ k = deltaLocalPt γ η₀ θ₀ gU gE x₀ k ∧
      miniBatchLocalStepSize γ η₀ θ₀ G BUpd BEval x₀ k = deltaLocalStepSize γ η₀ θ₀ gU gE x₀ k ∧
      miniBatchLocalRatio γ η₀ θ₀ G BUpd BEval x₀ k = deltaLocalRatio γ η₀ θ₀ gU gE x₀ k := by
  intro gU gE k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hx, hη, hθ⟩ := ih
    have hx1 : miniBatchLocalPt γ η₀ θ₀ G BUpd BEval x₀ (k + 1) =
        deltaLocalPt γ η₀ θ₀ gU gE x₀ (k + 1) := by
      rw [miniBatchLocalPt_succ, deltaLocalPt_succ, hx, hη]; simp only [gU, hx]
    have hη1 : miniBatchLocalStepSize γ η₀ θ₀ G BUpd BEval x₀ (k + 1) =
        deltaLocalStepSize γ η₀ θ₀ gU gE x₀ (k + 1) := by
      rw [miniBatchLocalStepSize_succ, deltaLocalStepSize_succ, hx1, hx, hη, hθ]
      simp only [gE, hx1, hx]
    have hθ1 : miniBatchLocalRatio γ η₀ θ₀ G BUpd BEval x₀ (k + 1) =
        deltaLocalRatio γ η₀ θ₀ gU gE x₀ (k + 1) := by
      rw [miniBatchLocalRatio_succ, deltaLocalRatio_succ, hη, hη1]
    exact ⟨hx1, hη1, hθ1⟩

/-- Equivalence of `miniBatchLocalPt` with `deltaLocalPt` evaluated on the induced mini-batch
gradient streams. -/
theorem miniBatchLocalPt_eq_deltaLocalPt {b : ℕ} (γ η₀ θ₀ : ℝ) (G : E → Z → E)
    (BUpd BEval : ℕ → Fin b → Z) (x₀ : E) (k : ℕ) :
    miniBatchLocalPt γ η₀ θ₀ G BUpd BEval x₀ k =
      deltaLocalPt γ η₀ θ₀
        (fun j ↦ miniBatchGrad G (miniBatchLocalPt γ η₀ θ₀ G BUpd BEval x₀ j) (BUpd j))
        (fun j ↦ miniBatchGrad G (miniBatchLocalPt γ η₀ θ₀ G BUpd BEval x₀ j) (BEval j)) x₀ k :=
  (miniBatchLocal_eq_deltaLocal_all γ η₀ θ₀ G BUpd BEval x₀ k).1

/-- Equivalence of `miniBatchLocalStepSize` with `deltaLocalStepSize` evaluated on the induced
mini-batch gradient streams. -/
theorem miniBatchLocalStepSize_eq_deltaLocalStepSize {b : ℕ} (γ η₀ θ₀ : ℝ) (G : E → Z → E)
    (BUpd BEval : ℕ → Fin b → Z) (x₀ : E) (k : ℕ) :
    miniBatchLocalStepSize γ η₀ θ₀ G BUpd BEval x₀ k =
      deltaLocalStepSize γ η₀ θ₀
        (fun j ↦ miniBatchGrad G (miniBatchLocalPt γ η₀ θ₀ G BUpd BEval x₀ j) (BUpd j))
        (fun j ↦ miniBatchGrad G (miniBatchLocalPt γ η₀ θ₀ G BUpd BEval x₀ j) (BEval j)) x₀ k :=
  (miniBatchLocal_eq_deltaLocal_all γ η₀ θ₀ G BUpd BEval x₀ k).2.1

/-- Equivalence of `miniBatchLocalRatio` with `deltaLocalRatio` evaluated on the induced mini-batch
gradient streams. -/
theorem miniBatchLocalRatio_eq_deltaLocalRatio {b : ℕ} (γ η₀ θ₀ : ℝ) (G : E → Z → E)
    (BUpd BEval : ℕ → Fin b → Z) (x₀ : E) (k : ℕ) :
    miniBatchLocalRatio γ η₀ θ₀ G BUpd BEval x₀ k =
      deltaLocalRatio γ η₀ θ₀
        (fun j ↦ miniBatchGrad G (miniBatchLocalPt γ η₀ θ₀ G BUpd BEval x₀ j) (BUpd j))
        (fun j ↦ miniBatchGrad G (miniBatchLocalPt γ η₀ θ₀ G BUpd BEval x₀ j) (BEval j)) x₀ k :=
  (miniBatchLocal_eq_deltaLocal_all γ η₀ θ₀ G BUpd BEval x₀ k).2.2

end MiniBatchLocalLoop

/-! ### Conditional mini-batch moments and end-to-end Algorithm 1 convergence -/

section MiniBatchConditional

private lemma measurableSet_batch_singleton {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {b : ℕ} (β : Fin b → Z) :
    MeasurableSet ({β} : Set (Fin b → Z)) := by
  rw [show ({β} : Set (Fin b → Z)) = Set.univ.pi fun j ↦ {β j} by
    ext γ; simp [funext_iff]]
  exact MeasurableSet.univ_pi fun j ↦ measurableSet_singleton (β j)

private lemma aestronglyMeasurable_sub_finsetSum {α Ω F : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace Ω] {μ : Measure Ω} [AddCommMonoid F] [TopologicalSpace F]
    [ContinuousAdd F] (s : Finset α) {f : α → Ω → F}
    (hf : ∀ a ∈ s, AEStronglyMeasurable[m] (f a) μ) :
    AEStronglyMeasurable[m] (fun ω ↦ ∑ a ∈ s, f a ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp_rw [Finset.sum_empty]; exact aestronglyMeasurable_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).fun_add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma integral_comp_measurePreserving_of_finite {Z Ω F : Type*} [Finite Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure Ω} {ν : Measure Z}
    {Y : Ω → Z} (hmp : MeasurePreserving Y μ ν) (φ : Z → F) :
    ∫ ω, φ (Y ω) ∂μ = ∫ z, φ z ∂ν := by
  have : Countable Z := Finite.to_countable
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable AEStronglyMeasurable.of_discrete]

private lemma measurable_ind_oneAux {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {B : α → β} {s : Set β} (hB : Measurable B) (hs : MeasurableSet s) :
    Measurable ((B ⁻¹' s).indicator fun _ ↦ (1 : ℝ)) :=
  measurable_const.indicator (hB hs)

private lemma measurable_stepAux {α : Type*} [MeasurableSpace α] (γ : ℝ)
    {η' θ' ndx' ndg' : α → ℝ} (hηm : Measurable η') (hθm : Measurable θ')
    (hdxm : Measurable ndx') (hdgm : Measurable ndg') :
    Measurable (fun ω ↦ if ndg' ω = 0 then Real.sqrt (1 + θ' ω) * η' ω
      else min (γ * ndx' ω / (2 * ndg' ω)) (Real.sqrt (1 + θ' ω) * η' ω)) := by
  have hgrow : Measurable (fun ω ↦ Real.sqrt (1 + θ' ω) * η' ω) :=
    ((measurable_const.add hθm).sqrt).mul hηm
  have hrat : Measurable (fun ω ↦ min (γ * ndx' ω / (2 * ndg' ω))
      (Real.sqrt (1 + θ' ω) * η' ω)) :=
    ((measurable_const.mul hdxm).div (measurable_const.mul hdgm)).min hgrow
  exact Measurable.ite (hdgm (measurableSet_singleton 0)) hgrow hrat

private lemma measurable_ratioAux {α : Type*} [MeasurableSpace α] {ηPrev ηNext : α → ℝ}
    (h1 : Measurable ηPrev) (h2 : Measurable ηNext) :
    Measurable (fun ω ↦ if ηPrev ω = 0 then (0 : ℝ) else ηNext ω / ηPrev ω) :=
  Measurable.ite (h1 (measurableSet_singleton 0)) measurable_const (h2.div h1)

private lemma aestronglyMeasurable_miniBatchGrad_of_measurable {E Z Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Finite Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {m : MeasurableSpace Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {b : ℕ} {G : E → Z → E} (hG_cont : ∀ z : Z, Continuous (fun x ↦ G x z)) {X : Ω → E}
    {B : Ω → Fin b → Z} (hX : AEStronglyMeasurable[m] X μ) (hB : Measurable[m] B) :
    AEStronglyMeasurable[m] (fun ω ↦ miniBatchGrad G (X ω) (B ω)) μ := by
  classical
  cases nonempty_fintype Z
  have hdecomp : (fun ω ↦ miniBatchGrad G (X ω) (B ω)) = fun ω ↦
      ∑ β : Fin b → Z, ((B ⁻¹' {β}).indicator (fun _ ↦ (1 : ℝ)) ω) • miniBatchGrad G (X ω) β := by
    ext ω
    rw [Finset.sum_eq_single (B ω)]
    · simp
    · intro β _ hβ; simp [Set.indicator_of_notMem, Ne.symm hβ]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdecomp]
  refine aestronglyMeasurable_sub_finsetSum Finset.univ fun β _ ↦ ?_
  have hind : AEStronglyMeasurable[m] (fun ω ↦ (B ⁻¹' {β}).indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
    have hm : Measurable[m] ((B ⁻¹' {β}).indicator fun _ ↦ (1 : ℝ)) :=
      @measurable_ind_oneAux Ω (Fin b → Z) m _ B {β} hB (measurableSet_batch_singleton β)
    exact hm.stronglyMeasurable.aestronglyMeasurable
  have hcont_β : Continuous (fun x ↦ miniBatchGrad G x β) := by
    rw [show (fun x ↦ miniBatchGrad G x β) = fun x ↦ (b : ℝ)⁻¹ • ∑ j : Fin b, G x (β j) by
      ext x; simp [miniBatchGrad_apply]]
    exact (continuous_finsetSum Finset.univ fun j _ ↦ hG_cont (β j)).const_smul _
  exact hind.smul (hcont_β.comp_aestronglyMeasurable hX)

/-- Conditional unbiasedness of `miniBatchGrad`: when `X` is `𝒢`-measurable, `B` is independent of
`𝒢`, and each sample draw `B · j` has expectation `g x` at every `x : E`, the conditional
expectation of `miniBatchGrad G (X ·) (B ·)` given `𝒢` equals `g (X ·)` almost everywhere. -/
theorem condExp_miniBatchGrad_eq_of_indep {E Z Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Finite Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {𝒢 : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h𝒢 : 𝒢 ≤ m0) {b : ℕ} (hb : 0 < b) {G : E → Z → E} {g : E → E}
    (hG_cont : ∀ z : Z, Continuous (fun x ↦ G x z)) {X : Ω → E} {B : Ω → Fin b → Z}
    (hX_meas : AEStronglyMeasurable[𝒢] X μ) (hB_meas : Measurable B)
    (hIndep : Indep (MeasurableSpace.comap B inferInstance) 𝒢 μ)
    (hG_int : ∀ z : Z, Integrable (fun ω ↦ G (X ω) z) μ)
    (hmean : ∀ x : E, ∀ j : Fin b, ∫ ω, G x (B ω j) ∂μ = g x) :
    μ[fun ω ↦ miniBatchGrad G (X ω) (B ω) | 𝒢] =ᵐ[μ] fun ω ↦ g (X ω) := by
  classical
  cases nonempty_fintype Z
  let ind : (Fin b → Z) → Ω → ℝ := fun β ↦ (B ⁻¹' {β}).indicator fun _ ↦ (1 : ℝ)
  let u : (Fin b → Z) → Ω → E := fun β ω ↦ miniBatchGrad G (X ω) β
  have hdecomp : (fun ω ↦ miniBatchGrad G (X ω) (B ω)) =
      ∑ β : Fin b → Z, fun ω ↦ ind β ω • u β ω := by
    ext ω; rw [Finset.sum_apply, Finset.sum_eq_single (B ω)]
    · simp [ind, u]
    · intro β _ hβ; simp [ind, Set.indicator_of_notMem, Ne.symm hβ]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hu_int : ∀ β : Fin b → Z, Integrable (u β) μ := fun β ↦ by
    change Integrable (fun ω ↦ miniBatchGrad G (X ω) β) μ
    simp_rw [miniBatchGrad_apply]
    exact (integrable_finsetSum Finset.univ fun j _ ↦ hG_int (β j)).smul _
  have hterm_int : ∀ β : Fin b → Z, Integrable (fun ω ↦ ind β ω • u β ω) μ := fun β ↦ by
    have heq : (fun ω ↦ ind β ω • u β ω) = (B ⁻¹' {β}).indicator (u β) := by
      ext ω; by_cases hω : ω ∈ B ⁻¹' {β} <;> simp [ind, hω]
    rw [heq]; exact (hu_int β).indicator (hB_meas (measurableSet_batch_singleton β))
  have hterm_ce : ∀ β : Fin b → Z, μ[fun ω ↦ ind β ω • u β ω | 𝒢] =ᵐ[μ]
      fun ω ↦ (∫ ω', ind β ω' ∂μ) • u β ω := fun β ↦ by
    have hcont_β : Continuous (fun x ↦ miniBatchGrad G x β) := by
      rw [show (fun x ↦ miniBatchGrad G x β) = fun x ↦ (b : ℝ)⁻¹ • ∑ j : Fin b, G x (β j) by
        ext x; simp [miniBatchGrad_apply]]
      exact (continuous_finsetSum Finset.univ fun j _ ↦ hG_cont (β j)).const_smul _
    have hu_meas : AEStronglyMeasurable[𝒢] (u β) μ := hcont_β.comp_aestronglyMeasurable hX_meas
    let L : E →L[ℝ] ℝ →L[ℝ] E := (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip
    have hind_int : Integrable (ind β) μ :=
      (integrable_const (1 : ℝ)).indicator (hB_meas (measurableSet_batch_singleton β))
    have hpull := condExp_bilin_of_aestronglyMeasurable_left (m := 𝒢) L hu_meas
      (by simpa [L] using hterm_int β) hind_int
    have hind_sm : StronglyMeasurable[MeasurableSpace.comap B inferInstance] (ind β) := by
      have hm : Measurable[MeasurableSpace.comap B inferInstance] (ind β) := by
        change Measurable[MeasurableSpace.comap B inferInstance]
          ((({β} : Set (Fin b → Z)).indicator fun _ ↦ (1 : ℝ)) ∘ B)
        exact (measurable_const.indicator (measurableSet_batch_singleton β)).comp
          (Measurable.of_comap_le le_rfl)
      exact hm.stronglyMeasurable
    have hce_ind := condExp_indep_eq hB_meas.comap_le h𝒢 hind_sm hIndep
    filter_upwards [hpull, hce_ind] with ω h1 h2
    simpa [L, h2] using h1
  have hsum_ce := condExp_finsetSum (s := (Finset.univ : Finset (Fin b → Z)))
    (fun β _ ↦ hterm_int β) 𝒢
  have hpt : ∀ x : E, (∑ β : Fin b → Z, (∫ ω', ind β ω' ∂μ) • miniBatchGrad G x β) = g x := by
    intro x
    have hind_int : ∀ β : Fin b → Z,
        Integrable (fun ω' ↦ ind β ω' • miniBatchGrad G x β) μ := fun β ↦
      ((integrable_const (1 : ℝ)).indicator
        (hB_meas (measurableSet_batch_singleton β))).smul_const _
    have h1 : (∑ β : Fin b → Z, (∫ ω', ind β ω' ∂μ) • miniBatchGrad G x β) =
        ∫ ω', miniBatchGrad G x (B ω') ∂μ := by
      simp_rw [← integral_smul_const]
      rw [← integral_finsetSum Finset.univ fun β _ ↦ hind_int β]
      refine integral_congr_ae (Eventually.of_forall fun ω' ↦ ?_)
      dsimp only
      rw [Finset.sum_eq_single (B ω')]
      · simp [ind]
      · intro β _ hβ; simp [ind, Set.indicator_of_notMem, Ne.symm hβ]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsample_int : ∀ j : Fin b, Integrable (fun ω' ↦ G x (B ω' j)) μ := fun j ↦ by
      have heq : (fun ω' ↦ G x (B ω' j)) =
          fun ω' ↦ ∑ z : Z, (((fun ω'' ↦ B ω'' j) ⁻¹' {z}).indicator (fun _ ↦ G x z) ω') := by
        ext ω'; rw [Finset.sum_eq_single (B ω' j)]
        · simp
        · intro z _ hz; simp [Set.indicator_of_notMem, Ne.symm hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [heq]
      exact integrable_finsetSum Finset.univ fun z _ ↦ (integrable_const _).indicator
        (((measurable_pi_apply j).comp hB_meas) (measurableSet_singleton z))
    rw [h1, integral_miniBatchGrad_eq hb hsample_int (hmean x)]
  rw [hdecomp]
  refine hsum_ce.trans ?_
  have hall : ∀ᵐ ω ∂μ, ∀ β ∈ (Finset.univ : Finset (Fin b → Z)),
      μ[fun ω' ↦ ind β ω' • u β ω' | 𝒢] ω = (∫ ω', ind β ω' ∂μ) • u β ω :=
    eventually_all.mpr fun β ↦ (hterm_ce β).mono fun _ hω _ ↦ hω
  filter_upwards [hall] with ω hω
  rw [Finset.sum_apply]
  exact (Finset.sum_congr rfl fun β hβ ↦ hω β hβ).trans (hpt (X ω))

/-- Conditional variance reduction for `miniBatchGrad`: when `X` is `𝒢`-measurable and `B` is an
independent mini-batch of `b > 0` i.i.d. draws with per-sample mean `g x` and variance at most
`σ ^ 2`, `(b : ℝ) * ∫ ω, ‖miniBatchGrad G (X ω) (B ω) - g (X ω)‖ ^ 2 ∂μ ≤ σ ^ 2`. -/
theorem mul_integral_norm_sq_miniBatchGrad_le_of_indep {E Z Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [Finite Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {𝒢 : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (h𝒢 : 𝒢 ≤ m0) {b : ℕ}
    (hb : 0 < b) {G : E → Z → E} {g : E → E} {σ : ℝ} (hG_cont : ∀ z : Z, Continuous (fun x ↦ G x z))
    (hg_cont : Continuous g) {X : Ω → E} {B : Ω → Fin b → Z}
    (hX_meas : AEStronglyMeasurable[𝒢] X μ) (hB_meas : Measurable B)
    (hIndep : Indep (MeasurableSpace.comap B inferInstance) 𝒢 μ)
    (hiid : iIndepFun (fun j ω ↦ B ω j) μ)
    (hG_sq_int : ∀ z : Z, Integrable (fun ω ↦ ‖G (X ω) z‖ ^ 2) μ)
    (hg_sq_int : Integrable (fun ω ↦ ‖g (X ω)‖ ^ 2) μ)
    (hmean : ∀ x : E, ∀ j : Fin b, ∫ ω, G x (B ω j) ∂μ = g x)
    (hvar : ∀ x : E, ∀ j : Fin b, ∫ ω, ‖G x (B ω j) - g x‖ ^ 2 ∂μ ≤ σ ^ 2) :
    (b : ℝ) * ∫ ω, ‖miniBatchGrad G (X ω) (B ω) - g (X ω)‖ ^ 2 ∂μ ≤ σ ^ 2 := by
  classical
  cases nonempty_fintype Z
  have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  let ind : (Fin b → Z) → Ω → ℝ := fun β ↦ (B ⁻¹' {β}).indicator fun _ ↦ (1 : ℝ)
  let v : (Fin b → Z) → Ω → ℝ := fun β ω ↦ ‖miniBatchGrad G (X ω) β - g (X ω)‖ ^ 2
  have hdecomp : (fun ω ↦ ‖miniBatchGrad G (X ω) (B ω) - g (X ω)‖ ^ 2) =
      fun ω ↦ ∑ β : Fin b → Z, ind β ω * v β ω := by
    ext ω; rw [Finset.sum_eq_single (B ω)]
    · simp [ind, v]
    · intro β _ hβ; simp [ind, Set.indicator_of_notMem, Ne.symm hβ]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hv_meas : ∀ β : Fin b → Z, AEStronglyMeasurable[𝒢] (v β) μ := fun β ↦ by
    have hcont : Continuous (fun x ↦ ‖miniBatchGrad G x β - g x‖ ^ 2) := by
      have hm : Continuous (fun x ↦ miniBatchGrad G x β) := by
        rw [show (fun x ↦ miniBatchGrad G x β) = fun x ↦ (b : ℝ)⁻¹ • ∑ j : Fin b, G x (β j) by
          ext x; simp [miniBatchGrad_apply]]
        exact (continuous_finsetSum Finset.univ fun j _ ↦ hG_cont (β j)).const_smul _
      exact ((hm.sub hg_cont).norm).pow 2
    exact hcont.comp_aestronglyMeasurable hX_meas
  have hv_int : ∀ β : Fin b → Z, Integrable (v β) μ := fun β ↦ by
    have hmb_sq : Integrable (fun ω ↦ ‖miniBatchGrad G (X ω) β‖ ^ 2) μ := by
      have hdom : Integrable (fun ω ↦ (b : ℝ)⁻¹ * ∑ j : Fin b, ‖G (X ω) (β j)‖ ^ 2) μ :=
        (integrable_finsetSum Finset.univ fun j _ ↦ hG_sq_int (β j)).const_mul _
      have hm : Continuous (fun x ↦ ‖miniBatchGrad G x β‖ ^ 2) := by
        have h1 : Continuous (fun x ↦ miniBatchGrad G x β) := by
          rw [show (fun x ↦ miniBatchGrad G x β) = fun x ↦ (b : ℝ)⁻¹ • ∑ j : Fin b, G x (β j) by
            ext x; simp [miniBatchGrad_apply]]
          exact (continuous_finsetSum Finset.univ fun j _ ↦ hG_cont (β j)).const_smul _
        exact h1.norm.pow 2
      refine hdom.mono' (hm.comp_aestronglyMeasurable (hX_meas.mono h𝒢))
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), miniBatchGrad_apply]
      simpa [Finset.card_fin] using norm_avg_sq_le_avg_norm_sq Finset.univ fun j ↦ G (X ω) (β j)
    refine ((hmb_sq.const_mul 2).add (hg_sq_int.const_mul 2)).mono' ((hv_meas β).mono h𝒢)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := norm_sum_sq_le_card_mul_sum_sq (Finset.univ : Finset (Fin 2))
      ![miniBatchGrad G (X ω) β, -g (X ω)]
    rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two] at h
    simpa [sub_eq_add_neg, mul_add] using h
  have hprod_int : ∀ β : Fin b → Z, Integrable (fun ω ↦ ind β ω * v β ω) μ := fun β ↦ by
    have heq : (fun ω ↦ ind β ω * v β ω) = (B ⁻¹' {β}).indicator (v β) := by
      ext ω; by_cases hω : ω ∈ B ⁻¹' {β} <;> simp [ind, hω]
    rw [heq]; exact (hv_int β).indicator (hB_meas (measurableSet_batch_singleton β))
  have hterm_eq : ∀ β : Fin b → Z,
      ∫ ω, ind β ω * v β ω ∂μ = ∫ ω, (∫ ω', ind β ω' ∂μ) * v β ω ∂μ := fun β ↦ by
    have hind_int : Integrable (ind β) μ :=
      (integrable_const (1 : ℝ)).indicator (hB_meas (measurableSet_batch_singleton β))
    have hpull := condExp_mul_of_aestronglyMeasurable_right (m := 𝒢) (hv_meas β) (hprod_int β)
      hind_int
    have hind_sm : StronglyMeasurable[MeasurableSpace.comap B inferInstance] (ind β) := by
      have hm : Measurable[MeasurableSpace.comap B inferInstance] (ind β) := by
        change Measurable[MeasurableSpace.comap B inferInstance]
          ((({β} : Set (Fin b → Z)).indicator fun _ ↦ (1 : ℝ)) ∘ B)
        exact (measurable_const.indicator (measurableSet_batch_singleton β)).comp
          (Measurable.of_comap_le le_rfl)
      exact hm.stronglyMeasurable
    have hce_ind := condExp_indep_eq hB_meas.comap_le h𝒢 hind_sm hIndep
    rw [show (fun ω ↦ ind β ω * v β ω) = ind β * v β from rfl, ← integral_condExp h𝒢]
    refine integral_congr_ae ?_
    filter_upwards [hpull, hce_ind] with ω h1 h2
    simp only [Pi.mul_apply] at h1 ⊢
    rw [h1, h2]
  have hpt : ∀ x : E,
      (∑ β : Fin b → Z, (∫ ω', ind β ω' ∂μ) * ‖miniBatchGrad G x β - g x‖ ^ 2) ≤
        σ ^ 2 / (b : ℝ) := fun x ↦ by
    have hind_int : ∀ β : Fin b → Z,
        Integrable (fun ω' ↦ ind β ω' * ‖miniBatchGrad G x β - g x‖ ^ 2) μ := fun β ↦
      ((integrable_const (1 : ℝ)).indicator (hB_meas (measurableSet_batch_singleton β))).mul_const _
    have h1 : (∑ β : Fin b → Z, (∫ ω', ind β ω' ∂μ) * ‖miniBatchGrad G x β - g x‖ ^ 2) =
        ∫ ω', ‖miniBatchGrad G x (B ω') - g x‖ ^ 2 ∂μ := by
      simp_rw [← integral_mul_const]
      rw [← integral_finsetSum Finset.univ fun β _ ↦ hind_int β]
      refine integral_congr_ae (Eventually.of_forall fun ω' ↦ ?_)
      dsimp only
      rw [Finset.sum_eq_single (B ω')]
      · simp [ind]
      · intro β _ hβ; simp [ind, Set.indicator_of_notMem, Ne.symm hβ]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1]
    have hfin_int : ∀ (φ : Z → E) (j : Fin b),
        Integrable (fun ω' ↦ φ (B ω' j)) μ := fun φ j ↦ by
      have heq : (fun ω' ↦ φ (B ω' j)) =
          fun ω' ↦ ∑ z : Z, (((fun ω'' ↦ B ω'' j) ⁻¹' {z}).indicator (fun _ ↦ φ z) ω') := by
        ext ω'; rw [Finset.sum_eq_single (B ω' j)]
        · simp
        · intro z _ hz; simp [Set.indicator_of_notMem, Ne.symm hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [heq]
      exact integrable_finsetSum Finset.univ fun z _ ↦ (integrable_const _).indicator
        (((measurable_pi_apply j).comp hB_meas) (measurableSet_singleton z))
    have hfin_pair : ∀ (j k : Fin b),
        Integrable (fun ω' ↦ ⟪G x (B ω' j) - g x, G x (B ω' k) - g x⟫) μ := fun j k ↦ by
      have heq : (fun ω' ↦ ⟪G x (B ω' j) - g x, G x (B ω' k) - g x⟫) = fun ω' ↦ ∑ p : Z × Z,
          (((fun ω'' ↦ (B ω'' j, B ω'' k)) ⁻¹' {p}).indicator
            (fun _ ↦ ⟪G x p.1 - g x, G x p.2 - g x⟫) ω') := by
        ext ω'; rw [Finset.sum_eq_single (B ω' j, B ω' k)]
        · simp
        · intro p _ hp; simp [Set.indicator_of_notMem, Ne.symm hp]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [heq]
      refine integrable_finsetSum Finset.univ fun p _ ↦ (integrable_const _).indicator ?_
      have hmp : Measurable (fun ω'' ↦ (B ω'' j, B ω'' k)) :=
        ((measurable_pi_apply j).comp hB_meas).prodMk ((measurable_pi_apply k).comp hB_meas)
      exact hmp (measurableSet_singleton p)
    have hIndepG : iIndepFun (fun j ω' ↦ G x (B ω' j)) μ :=
      hiid.comp (fun _ ↦ G x) (fun _ _ _ ↦ (Set.toFinite _).measurableSet)
    exact integral_norm_sq_miniBatchGrad_sub_le hb hIndepG
      (fun j ↦ hfin_int (fun z ↦ G x z - g x) j) hfin_pair
      (fun j ↦ by
        rw [show (∫ ω', G x (B ω' j) - g x ∂μ) =
            (∫ ω', G x (B ω' j) ∂μ) - ∫ _ : Ω, g x ∂μ from
          integral_sub (hfin_int (G x) j) (integrable_const _), hmean x j]; simp)
      (hvar x)
  refine (le_div_iff₀' hbpos).mp ?_
  rw [hdecomp, integral_finsetSum Finset.univ fun β _ ↦ hprod_int β]
  simp_rw [hterm_eq]
  rw [← integral_finsetSum Finset.univ fun β _ ↦ (hv_int β).const_mul _]
  exact (integral_mono (integrable_finsetSum Finset.univ fun β _ ↦ (hv_int β).const_mul _)
    (integrable_const _) fun ω ↦ hpt (X ω)).trans_eq (by simp)

/-- End-to-end stochastic convergence theorem for distributed locality-adaptive SGD on expected
client objectives `stochClientObj (D i) (F i)` driven by `miniBatchLocalPt` and `miniBatchGrad`,
connecting per-sample unbiasedness (`integral_miniBatchGrad_eq`) and per-sample variance `≤ σ ^ 2`
(`integral_norm_sq_miniBatchGrad_sub_le`) directly to the adaptive-step rate bound
`nonconvex_convergence_stochastic_deltaLocal`. -/
theorem nonconvex_convergence_stochastic_miniBatch {ι E Z Ω : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [Finite Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (𝒢 : ℕ → ι → ℕ → MeasurableSpace Ω) (ℋ : ℕ → MeasurableSpace Ω)
    {D : ι → Measure Z} {F : ι → E → Z → ℝ} {G_sample : ι → E → Z → E} {g : ι → E → E}
    {Ltilde G ρ fStar σ c₀ c₁ θ₀ : ℝ} {b s T K : ℕ}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad Ltilde (stochClientObj (D i) (F i)) (g i))
    (hbdd : HasBoundedGrad G g) (hhet : HasBoundedHeterogeneity ρ g) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hlow : ∀ y, fStar ≤ avgObj (fun i ↦ stochClientObj (D i) (F i)) y)
    (hG_cont : ∀ i z, Continuous (fun x ↦ G_sample i x z))
    (hsample_mean : ∀ i x, ∫ z, G_sample i x z ∂(D i) = g i x)
    (hsample_var : ∀ i x, ∫ z, ‖G_sample i x z - g i x‖ ^ 2 ∂(D i) ≤ σ ^ 2)
    (hb : 0 < b) (hs0 : 0 < s) (hsc : s ≤ Fintype.card ι) (hT : 0 < T) (hK : 0 < K)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hθ₀ : 0 ≤ θ₀)
    {x : ℕ → Ω → E} {act : ℕ → Ω → Finset ι} {BUpd BEval : ℕ → Ω → ι → ℕ → Fin b → Z} {x₀ : E}
    (hx₀ : x 0 = fun _ ↦ x₀)
    (hx_step : ∀ t < T, ∀ ω, x (t + 1) ω = ((act t ω).card : ℝ)⁻¹ • ∑ i ∈ act t ω,
      miniBatchLocalPt (c₀ / ((K : ℝ) * Real.sqrt T)) (c₁ * (c₀ / ((K : ℝ) * Real.sqrt T))) θ₀
        (G_sample i) (BUpd t ω i) (BEval t ω i) (x t ω) K)
    (hact_mem : ∀ t < T, ∀ ω, act t ω ∈ (Finset.univ : Finset ι).powersetCard s)
    (hact_meas : ∀ t < T, ∀ U : Finset ι, MeasurableSet (act t ⁻¹' {U}))
    (hact_unif : ∀ t < T, ∀ U ∈ (Finset.univ : Finset ι).powersetCard s,
      μ.real (act t ⁻¹' {U}) = (((Finset.univ : Finset ι).powersetCard s).card : ℝ)⁻¹)
    (hℱ𝒢 : ∀ t < T, ∀ i, ∀ k < K, ℱ t ≤ 𝒢 t i k)
    (h𝒢_mono : ∀ t < T, ∀ i, ∀ k, k + 1 < K → 𝒢 t i k ≤ 𝒢 t i (k + 1))
    (h𝒢ℋ : ∀ t < T, ∀ i, ∀ k < K, 𝒢 t i k ≤ ℋ t) (hℋ : ∀ t < T, ℋ t ≤ m0)
    (hind : ∀ t < T,
      Indep (MeasurableSpace.comap (act t) (⊤ : MeasurableSpace (Finset ι))) (ℋ t) μ)
    (hx_meas : ∀ t ≤ T, AEStronglyMeasurable[ℱ t] (x t) μ)
    (hBUpd_step_meas : ∀ t < T, ∀ i, ∀ k, k + 1 < K →
      Measurable[𝒢 t i (k + 1)] (fun ω ↦ BUpd t ω i k))
    (hBEval_meas : ∀ t < T, ∀ i, ∀ k < K, Measurable[𝒢 t i k] (fun ω ↦ BEval t ω i k))
    (hBUpd_ℋ_meas : ∀ t < T, ∀ i, ∀ k < K, Measurable[ℋ t] (fun ω ↦ BUpd t ω i k))
    (hBUpd_indep : ∀ t < T, ∀ i, ∀ k < K,
      Indep (MeasurableSpace.comap (fun ω ↦ BUpd t ω i k) inferInstance) (𝒢 t i k) μ)
    (hBUpd_iid : ∀ t < T, ∀ i, ∀ k < K, iIndepFun (fun j ω ↦ BUpd t ω i k j) μ)
    (hBUpd_mp : ∀ t < T, ∀ i, ∀ k < K, ∀ j : Fin b,
      MeasurePreserving (fun ω ↦ BUpd t ω i k j) μ (D i))
    (hx_int : ∀ t ≤ T, Integrable (fun ω ↦ avgObj (fun i ↦ stochClientObj (D i) (F i)) (x t ω)) μ)
    (hG_sq_int : ∀ t < T, ∀ i, ∀ k < K, ∀ z : Z, Integrable (fun ω ↦
      ‖G_sample i (miniBatchLocalPt (c₀ / ((K : ℝ) * Real.sqrt T))
        (c₁ * (c₀ / ((K : ℝ) * Real.sqrt T))) θ₀ (G_sample i) (BUpd t ω i) (BEval t ω i)
        (x t ω) k) z‖ ^ 2) μ)
    (hT_large : 8 * Ltilde * (1 + ρ) * ((max θ₀ 2) ^ K * c₁) ^ 2 * c₀ ≤
      (c₁ / (K : ℝ)) * (1 - Real.sqrt ρ) * Real.sqrt T) :
    let c₂ := c₁ / (K : ℝ); let c₃ := (max θ₀ 2) ^ K * c₁
    let f := fun i ↦ stochClientObj (D i) (F i)
    let Ψ₁ := max (σ ^ 2 / (b : ℝ)) (avgObj f x₀ - fStar); let Ψ₂ := σ ^ 2 / (b : ℝ) + G ^ 2
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖avgGrad g (x t ω)‖ ^ 2 ∂μ ≤
      (4 / (1 - Real.sqrt ρ) * ((c₂ * c₀)⁻¹ + 2 * Ltilde * c₃ ^ 2 * c₀ / c₂)) *
          (Ψ₁ / Real.sqrt T) +
        (4 * c₃ ^ 3 * c₀ ^ 2 / (c₂ * (1 - Real.sqrt ρ) ^ 2)) * (Ltilde ^ 2 * Ψ₂ / T) +
        (16 * c₃ ^ 4 * c₀ ^ 3 / (c₂ * (1 - Real.sqrt ρ))) *
          (Ltilde ^ 3 * Ψ₂ / Real.sqrt ((T : ℝ) ^ 3)) := by
  classical
  cases nonempty_fintype Z
  let γ := c₀ / ((K : ℝ) * Real.sqrt T); let η₀ := c₁ * γ
  let xLoc : ℕ → Ω → ι → ℕ → E := fun t ω i k ↦
    miniBatchLocalPt γ η₀ θ₀ (G_sample i) (BUpd t ω i) (BEval t ω i) (x t ω) k
  let gUpd : ℕ → Ω → ι → ℕ → E := fun t ω i j ↦ miniBatchGrad (G_sample i) (xLoc t ω i j)
    (BUpd t ω i j)
  let gEval : ℕ → Ω → ι → ℕ → E := fun t ω i j ↦ miniBatchGrad (G_sample i) (xLoc t ω i j)
    (BEval t ω i j)
  have hxLoc_eq : ∀ t ω i k, xLoc t ω i k = deltaLocalPt γ η₀ θ₀ (gUpd t ω i) (gEval t ω i)
      (x t ω) k := fun t ω i k ↦ miniBatchLocalPt_eq_deltaLocalPt γ η₀ θ₀ (G_sample i)
    (BUpd t ω i) (BEval t ω i) (x t ω) k
  have hxLoc_meas : ∀ t < T, ∀ i, ∀ k < K, AEStronglyMeasurable[𝒢 t i k] (fun ω ↦ xLoc t ω i k) μ ∧
      AEStronglyMeasurable[𝒢 t i k]
        (fun ω ↦ miniBatchLocalStepSize γ η₀ θ₀ (G_sample i) (BUpd t ω i) (BEval t ω i)
          (x t ω) k) μ ∧
      AEStronglyMeasurable[𝒢 t i k]
        (fun ω ↦ miniBatchLocalRatio γ η₀ θ₀ (G_sample i) (BUpd t ω i) (BEval t ω i)
          (x t ω) k) μ := by
    intro t ht i k
    induction k with
    | zero =>
      intro hk
      simp only [xLoc, miniBatchLocalPt_zero, miniBatchLocalStepSize_zero, miniBatchLocalRatio_zero]
      exact ⟨(hx_meas t ht.le).mono (hℱ𝒢 t ht i 0 hk), aestronglyMeasurable_const,
        aestronglyMeasurable_const⟩
    | succ k ih =>
      intro hk1
      have hk : k < K := Nat.lt_of_succ_lt hk1
      have hle := h𝒢_mono t ht i k hk1
      obtain ⟨hxk, hηk, hθk⟩ := ih hk
      have hxk' := hxk.mono hle; have hηk' := hηk.mono hle; have hθk' := hθk.mono hle
      have hgu : AEStronglyMeasurable[𝒢 t i (k + 1)] (fun ω ↦ gUpd t ω i k) μ :=
        aestronglyMeasurable_miniBatchGrad_of_measurable (hG_cont i) hxk'
          (hBUpd_step_meas t ht i k hk1)
      have hxk1 : AEStronglyMeasurable[𝒢 t i (k + 1)] (fun ω ↦ xLoc t ω i (k + 1)) μ := by
        simp_rw [xLoc, miniBatchLocalPt_succ]; exact hxk'.sub (hηk'.smul hgu)
      have hge_k : AEStronglyMeasurable[𝒢 t i (k + 1)] (fun ω ↦ gEval t ω i k) μ :=
        (aestronglyMeasurable_miniBatchGrad_of_measurable (hG_cont i) hxk
          (hBEval_meas t ht i k hk)).mono hle
      have hge_k1 : AEStronglyMeasurable[𝒢 t i (k + 1)] (fun ω ↦ gEval t ω i (k + 1)) μ :=
        aestronglyMeasurable_miniBatchGrad_of_measurable (hG_cont i) hxk1
          (hBEval_meas t ht i (k + 1) hk1)
      have hηk1 : AEStronglyMeasurable[𝒢 t i (k + 1)]
          (fun ω ↦ miniBatchLocalStepSize γ η₀ θ₀ (G_sample i) (BUpd t ω i) (BEval t ω i)
            (x t ω) (k + 1)) μ := by
        simp_rw [miniBatchLocalStepSize_succ]
        have hdxn := continuous_norm.comp_aestronglyMeasurable (hxk1.sub hxk')
        have hdgn := continuous_norm.comp_aestronglyMeasurable (hge_k1.sub hge_k)
        have hm : Measurable[𝒢 t i (k + 1)] (fun ω ↦ if hdgn.mk _ ω = 0 then
            Real.sqrt (1 + hθk'.mk _ ω) * hηk'.mk _ ω
            else min (γ * hdxn.mk _ ω / (2 * hdgn.mk _ ω))
              (Real.sqrt (1 + hθk'.mk _ ω) * hηk'.mk _ ω)) :=
          @measurable_stepAux Ω (𝒢 t i (k + 1)) γ (hηk'.mk _) (hθk'.mk _) (hdxn.mk _)
            (hdgn.mk _) hηk'.stronglyMeasurable_mk.measurable hθk'.stronglyMeasurable_mk.measurable
            hdxn.stronglyMeasurable_mk.measurable hdgn.stronglyMeasurable_mk.measurable
        refine hm.stronglyMeasurable.aestronglyMeasurable.congr ?_
        filter_upwards [hηk'.ae_eq_mk, hθk'.ae_eq_mk, hdxn.ae_eq_mk, hdgn.ae_eq_mk] with
          ω h1 h2 h3 h4
        simp only [deltaAdaptiveStep_def, ← h1, ← h2, ← h3, ← h4]; rfl
      have hθk1 : AEStronglyMeasurable[𝒢 t i (k + 1)]
          (fun ω ↦ miniBatchLocalRatio γ η₀ θ₀ (G_sample i) (BUpd t ω i) (BEval t ω i)
            (x t ω) (k + 1)) μ := by
        simp_rw [miniBatchLocalRatio_succ]
        have hm : Measurable[𝒢 t i (k + 1)] (fun ω ↦
            if hηk'.mk _ ω = 0 then (0 : ℝ) else hηk1.mk _ ω / hηk'.mk _ ω) :=
          @measurable_ratioAux Ω (𝒢 t i (k + 1)) (hηk'.mk _) (hηk1.mk _)
            hηk'.stronglyMeasurable_mk.measurable hηk1.stronglyMeasurable_mk.measurable
        refine hm.stronglyMeasurable.aestronglyMeasurable.congr ?_
        filter_upwards [hηk'.ae_eq_mk, hηk1.ae_eq_mk] with ω h1 h2
        simp only [← h1, ← h2]
      exact ⟨hxk1, hηk1, hθk1⟩
  have hBUpd_m0 : ∀ t < T, ∀ i, ∀ k < K, Measurable (fun ω ↦ BUpd t ω i k) :=
    fun t ht i k hk ↦ measurable_pi_iff.mpr fun j ↦ (hBUpd_mp t ht i k hk j).measurable
  have hG_int : ∀ t < T, ∀ i, ∀ k < K, ∀ z : Z,
      Integrable (fun ω ↦ G_sample i (xLoc t ω i k) z) μ := fun t ht i k hk z ↦ by
    have hsm := ((hG_cont i z).comp_aestronglyMeasurable
      ((hxLoc_meas t ht i k hk).1.mono ((h𝒢ℋ t ht i k hk).trans (hℋ t ht))))
    refine ((integrable_const (1 : ℝ)).add (hG_sq_int t ht i k hk z)).mono' hsm
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply, xLoc, γ, η₀]
    nlinarith [sq_nonneg (‖G_sample i (miniBatchLocalPt (c₀ / ((K : ℝ) * Real.sqrt T))
      (c₁ * (c₀ / ((K : ℝ) * Real.sqrt T))) θ₀ (G_sample i) (BUpd t ω i)
      (BEval t ω i) (x t ω) k) z‖ - 1)]
  have hg_sq_int : ∀ t < T, ∀ i, ∀ k < K, Integrable (fun ω ↦ ‖g i (xLoc t ω i k)‖ ^ 2) μ :=
    fun t ht i k hk ↦ by
      have hsm := ((((hsmooth i).continuous_grad).norm).pow 2).comp_aestronglyMeasurable
        ((hxLoc_meas t ht i k hk).1.mono ((h𝒢ℋ t ht i k hk).trans (hℋ t ht)))
      refine (integrable_const (G ^ 2)).mono' hsm (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hasBoundedGrad_iff G g).mp hbdd i _) 2
  have hgUpd_sq_int : ∀ t < T, ∀ i, ∀ k < K, Integrable (fun ω ↦ ‖gUpd t ω i k‖ ^ 2) μ :=
    fun t ht i k hk ↦ by
      have hdom : Integrable (fun ω ↦ ∑ z : Z, ‖G_sample i (xLoc t ω i k) z‖ ^ 2) μ :=
        integrable_finsetSum Finset.univ fun z _ ↦ hG_sq_int t ht i k hk z
      have hsm := ((continuous_norm.pow 2).comp_aestronglyMeasurable
        ((aestronglyMeasurable_miniBatchGrad_of_measurable (hG_cont i)
          ((hxLoc_meas t ht i k hk).1.mono (h𝒢ℋ t ht i k hk))
          (hBUpd_ℋ_meas t ht i k hk)).mono (hℋ t ht)))
      refine hdom.mono' hsm (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have havg : ‖gUpd t ω i k‖ ^ 2 ≤
          (b : ℝ)⁻¹ * ∑ j : Fin b, ‖G_sample i (xLoc t ω i k) (BUpd t ω i k j)‖ ^ 2 := by
        simpa [gUpd, miniBatchGrad_apply, Finset.card_fin] using
          norm_avg_sq_le_avg_norm_sq Finset.univ fun j ↦
            G_sample i (xLoc t ω i k) (BUpd t ω i k j)
      have hle_sum : ∀ j : Fin b, ‖G_sample i (xLoc t ω i k) (BUpd t ω i k j)‖ ^ 2 ≤
          ∑ z : Z, ‖G_sample i (xLoc t ω i k) z‖ ^ 2 := fun j ↦
        Finset.single_le_sum (f := fun z ↦ ‖G_sample i (xLoc t ω i k) z‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (BUpd t ω i k j))
      have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
      exact havg.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hle_sum j)
        (by positivity)).trans_eq (by simp [Finset.sum_const, hb0]))
  have hD_fin : ∀ i : ι, IsFiniteMeasure (D i) := fun i ↦ ⟨by
    have hmp := hBUpd_mp 0 hT i 0 hK ⟨0, hb⟩
    rw [← hmp.map_eq, Measure.map_apply hmp.measurable MeasurableSet.univ]
    exact measure_lt_top μ _⟩
  exact nonconvex_convergence_stochastic_deltaLocal ℱ 𝒢 ℋ hsmooth hbdd hhet hρ0 hρ1 hlow hb hs0 hsc
    hT hK hc₀ hc₁ hθ₀ (gUpd := gUpd) (gEval := gEval) hx₀
    (fun t ht ω ↦ by rw [hx_step t ht ω]; refine congr_arg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
                     exact hxLoc_eq t ω i K)
    hact_mem hact_meas hact_unif hℱ𝒢 h𝒢_mono h𝒢ℋ hℋ hind hx_meas
    (fun t ht i k hk1 ↦ aestronglyMeasurable_miniBatchGrad_of_measurable (hG_cont i)
      ((hxLoc_meas t ht i k (Nat.lt_of_succ_lt hk1)).1.mono (h𝒢_mono t ht i k hk1))
      (hBUpd_step_meas t ht i k hk1))
    (fun t ht i k hk ↦ aestronglyMeasurable_miniBatchGrad_of_measurable (hG_cont i)
      (hxLoc_meas t ht i k hk).1 (hBEval_meas t ht i k hk))
    (fun t ht i k hk ↦ aestronglyMeasurable_miniBatchGrad_of_measurable (hG_cont i)
      ((hxLoc_meas t ht i k hk).1.mono (h𝒢ℋ t ht i k hk)) (hBUpd_ℋ_meas t ht i k hk))
    (fun t ht i k hk ↦ (condExp_miniBatchGrad_eq_of_indep ((h𝒢ℋ t ht i k hk).trans (hℋ t ht)) hb
      (hG_cont i) (hxLoc_meas t ht i k hk).1 (hBUpd_m0 t ht i k hk) (hBUpd_indep t ht i k hk)
      (hG_int t ht i k hk) fun y j ↦ by
        have := hD_fin i
        rw [integral_comp_measurePreserving_of_finite (hBUpd_mp t ht i k hk j) (G_sample i y),
          hsample_mean i y]
          ).trans (Eventually.of_forall fun ω ↦ congr_arg (g i) (hxLoc_eq t ω i k)))
    (fun t ht i k hk ↦ by
      have := hD_fin i
      have hgoal := mul_integral_norm_sq_miniBatchGrad_le_of_indep
        ((h𝒢ℋ t ht i k hk).trans (hℋ t ht)) hb (hG_cont i) (hsmooth i).continuous_grad
        (hxLoc_meas t ht i k hk).1 (hBUpd_m0 t ht i k hk) (hBUpd_indep t ht i k hk)
        (hBUpd_iid t ht i k hk) (hG_sq_int t ht i k hk) (hg_sq_int t ht i k hk)
        (fun y j ↦ by
          rw [integral_comp_measurePreserving_of_finite (hBUpd_mp t ht i k hk j) (G_sample i y),
            hsample_mean i y])
        (fun y j ↦ by
          rw [integral_comp_measurePreserving_of_finite (hBUpd_mp t ht i k hk j)
            (fun z ↦ ‖G_sample i y z - g i y‖ ^ 2)]
          exact hsample_var i y)
      refine le_trans (mul_le_mul_of_nonneg_left (le_of_eq (integral_congr_ae
        (Eventually.of_forall fun ω ↦ ?_))) (Nat.cast_nonneg b)) hgoal
      change ‖gUpd t ω i k - g i (deltaLocalPt γ η₀ θ₀ (gUpd t ω i) (gEval t ω i) (x t ω) k)‖ ^ 2 =
        ‖miniBatchGrad (G_sample i) (xLoc t ω i k) (BUpd t ω i k) - g i (xLoc t ω i k)‖ ^ 2
      rw [← hxLoc_eq])
    hx_int hgUpd_sq_int hT_large

end MiniBatchConditional

/-! ### Concrete non-degenerate joint non-vacuity witness -/

section NonvacuityWitness

private def witnessCoeff : Fin 2 → ℝ | 0 => 3 | 1 => 5
private def witnessF (i : Fin 2) (x : ℝ) : ℝ := witnessCoeff i * (Real.sqrt (1 + x ^ 2) - 1)
private def witnessG (i : Fin 2) (x : ℝ) : ℝ := witnessCoeff i * (x / Real.sqrt (1 + x ^ 2))
private def witnessSign (z : Bool) : ℝ := if z then 1 else -1
private def witnessSampleF (i : Fin 2) (x : ℝ) (z : Bool) : ℝ := witnessF i x + witnessSign z * x
private def witnessSampleG (i : Fin 2) (x : ℝ) (z : Bool) : ℝ := witnessG i x + witnessSign z

private def coinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private instance instIsProbabilityMeasureCoin : IsProbabilityMeasure coinMeasure :=
  ⟨by simp [coinMeasure, ENNReal.inv_two_add_inv_two]⟩

private lemma integral_coinMeasure (φ : Bool → ℝ) :
    ∫ z, φ z ∂coinMeasure = (1 / 2 : ℝ) * φ false + (1 / 2 : ℝ) * φ true := by
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  rw [coinMeasure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [smul_eq_mul]

private lemma witness_stochClientObj_eq (i : Fin 2) (x : ℝ) :
    stochClientObj coinMeasure (witnessSampleF i) x = witnessF i x := by
  rw [stochClientObj_def, integral_coinMeasure]
  simp only [witnessSampleF, witnessSign]; norm_num; ring

private lemma witness_sample_mean (i : Fin 2) (x : ℝ) :
    ∫ z, witnessSampleG i x z ∂coinMeasure = witnessG i x := by
  rw [integral_coinMeasure]; simp only [witnessSampleG, witnessSign]; norm_num; ring

private lemma witness_sample_var (i : Fin 2) (x : ℝ) :
    ∫ z, ‖witnessSampleG i x z - witnessG i x‖ ^ 2 ∂coinMeasure ≤ (1 : ℝ) ^ 2 := by
  rw [integral_coinMeasure]; simp only [witnessSampleG, witnessSign, add_sub_cancel_left]
  norm_num

private lemma witness_sqrt_hasDerivAt (u : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + y ^ 2)) (u / Real.sqrt (1 + u ^ 2)) u := by
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have hspos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr hpos
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * u) u :=
    ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_pow 2 u)).congr_deriv (by norm_num)
  exact (h1.sqrt hpos.ne').congr_deriv (by field_simp [hspos.ne'])

private lemma witness_hasBoundedGrad : HasBoundedGrad 5 witnessG := by
  rw [hasBoundedGrad_iff]; intro i x
  have hfrac : ‖x / Real.sqrt (1 + x ^ 2)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    exact (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr
      ((Real.sqrt_sq_eq_abs x).symm ▸ Real.sqrt_le_sqrt (by linarith))
  have hc_le : |witnessCoeff i| ≤ 5 := by fin_cases i <;> norm_num [witnessCoeff]
  rw [witnessG, norm_mul, Real.norm_eq_abs]
  exact (mul_le_mul hc_le hfrac (norm_nonneg _) (by norm_num)).trans_eq (mul_one 5)

private lemma witness_hasBoundedHeterogeneity : HasBoundedHeterogeneity (1 / 4) witnessG := by
  rw [hasBoundedHeterogeneity_iff]; intro i x
  rw [show avgGrad witnessG x = 4 * (x / Real.sqrt (1 + x ^ 2)) by
    rw [avgGrad_apply, Fin.sum_univ_two, Fintype.card_fin]
    simp [witnessG, witnessCoeff, smul_eq_mul]; ring]
  fin_cases i <;> simp only [witnessG, witnessCoeff, Real.norm_eq_abs, sq_abs] <;> nlinarith

private lemma witness_hasLipschitzGrad (i : Fin 2) :
    TauCeti.HasLipschitzGrad 5 (witnessF i) (witnessG i) := by
  rw [TauCeti.hasLipschitzGrad_iff]; refine ⟨by norm_num, ?_, ?_⟩
  · intro x
    have hd : HasDerivAt (witnessF i) (witnessG i x) x :=
      (((witness_sqrt_hasDerivAt x).sub (hasDerivAt_const x (1 : ℝ))).const_mul
        (witnessCoeff i)).congr_deriv (by simp [witnessG])
    have heq : ContinuousLinearMap.toSpanSingleton ℝ (witnessG i x) =
        innerSL ℝ (witnessG i x) := ContinuousLinearMap.ext fun v ↦ by
      rw [ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, real_inner_eq_re_inner,
        RCLike.inner_apply, conj_trivial, RCLike.re_to_real, smul_eq_mul, mul_comm]
    simpa [heq] using hd.hasFDerivAt
  · have hunit_lip : ∀ a b : ℝ, a ≤ b →
        |b / Real.sqrt (1 + b ^ 2) - a / Real.sqrt (1 + a ^ 2)| ≤ b - a := fun a b hab ↦ by
      simpa [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment'
        (f := fun y : ℝ ↦ y / Real.sqrt (1 + y ^ 2))
        (f' := fun u : ℝ ↦ 1 / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2)))
        (fun u _ ↦ by
          have hpos : 0 < 1 + u ^ 2 := by positivity
          have hspos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr hpos
          exact (((hasDerivAt_id' u).div (witness_sqrt_hasDerivAt u) hspos.ne').congr_deriv (by
            have hsq := Real.sq_sqrt hpos.le; field_simp [hspos.ne']; nlinarith [hsq])
            ).hasDerivWithinAt)
        (C := 1) (fun u _ ↦ by
          have h1 : 1 ≤ 1 + u ^ 2 := by linarith [sq_nonneg u]
          rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
          exact (div_le_one (by positivity)).mpr
            (one_le_mul_of_one_le_of_one_le h1 (Real.one_le_sqrt.mpr h1)))
        b (Set.right_mem_Icc.mpr hab)
    intro x y
    have hc_le : |witnessCoeff i| ≤ 5 := by fin_cases i <;> norm_num [witnessCoeff]
    rw [witnessG, witnessG, ← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs]
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, abs_sub_comm]
      exact mul_le_mul hc_le (hunit_lip x y hxy) (abs_nonneg _) (by norm_num)
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact mul_le_mul hc_le (hunit_lip y x hyx) (abs_nonneg _) (by norm_num)

private abbrev WitnessCoin : Type :=
  Fin 16 ⊕ (Fin 16 × Fin 2 × Fin 2 × Fin 2) ⊕ (Fin 16 × Fin 2 × Fin 3 × Fin 2)

private abbrev WitnessSpace : Type := WitnessCoin → Bool

private def witnessMeasure : Measure WitnessSpace :=
  Measure.pi fun _ : WitnessCoin ↦ coinMeasure

private instance instIsProbabilityMeasureWitness : IsProbabilityMeasure witnessMeasure := by
  dsimp [witnessMeasure]; infer_instance

private instance instMeasurableSingletonWitness : MeasurableSingletonClass WitnessSpace :=
  ⟨fun ω ↦ by
    rw [show ({ω} : Set WitnessSpace) = Set.univ.pi fun c ↦ {ω c} by ext ω'; simp [funext_iff]]
    exact MeasurableSet.univ_pi fun c ↦ measurableSet_singleton (ω c)⟩

@[instance_reducible]
private def mCoord (c : WitnessCoin) : MeasurableSpace WitnessSpace :=
  MeasurableSpace.comap (fun ω : WitnessSpace ↦ ω c) inferInstance

@[instance_reducible]
private def mSet (S : Set WitnessCoin) : MeasurableSpace WitnessSpace :=
  ⨆ c ∈ S, mCoord c

private lemma mSet_le (S : Set WitnessCoin) :
    mSet S ≤ (inferInstance : MeasurableSpace WitnessSpace) :=
  iSup₂_le fun c _ ↦ (measurable_pi_apply c).comap_le

private lemma iIndep_mCoord : iIndep mCoord witnessMeasure :=
  ProbabilityTheory.iIndepFun_pi (μ := fun _ : WitnessCoin ↦ coinMeasure) (X := fun _ ↦ id)
    fun _ ↦ measurable_id.aemeasurable

private lemma indep_mSet_of_disjoint {S₁ S₂ : Set WitnessCoin} (hdisj : Disjoint S₁ S₂) :
    Indep (mSet S₁) (mSet S₂) witnessMeasure :=
  ProbabilityTheory.indep_iSup_of_disjoint (fun c ↦ (measurable_pi_apply c).comap_le)
    iIndep_mCoord hdisj

private lemma measurable_pi_of_coord {α : Type*} [MeasurableSpace α] {g : α → WitnessSpace}
    (h : ∀ c : WitnessCoin, Measurable fun x ↦ g x c) : Measurable g :=
  measurable_pi_iff.mpr h

private lemma measurable_of_depends_on {α : Type*} [MeasurableSpace α] (S : Set WitnessCoin)
    {Y : WitnessSpace → α}
    (hdep : ∀ ω₁ ω₂ : WitnessSpace, (∀ c ∈ S, ω₁ c = ω₂ c) → Y ω₁ = Y ω₂) :
    Measurable[mSet S] Y := by
  classical
  let proj : WitnessSpace → WitnessSpace := fun ω c ↦ if c ∈ S then ω c else false
  have hproj : @Measurable WitnessSpace WitnessSpace (mSet S) inferInstance proj :=
    @measurable_pi_of_coord WitnessSpace (mSet S) proj fun c ↦ by
      by_cases hc : c ∈ S
      · simp only [proj, hc, ↓reduceIte]
        exact @Measurable.of_comap_le WitnessSpace Bool (mSet S) inferInstance (fun ω ↦ ω c)
          (le_biSup mCoord hc)
      · simp only [proj, hc, ↓reduceIte]
        exact @measurable_const Bool WitnessSpace _ (mSet S) false
  have hY : Measurable Y := fun _ _ ↦ (Set.toFinite _).measurableSet
  have heq : Y = Y ∘ proj := funext fun ω ↦ hdep ω (proj ω) fun c hc ↦ by simp [proj, hc]
  rw [heq]; exact hY.comp hproj

private def coinRound : WitnessCoin → ℕ
  | Sum.inl t => t.val
  | Sum.inr (Sum.inl (t, _, _, _)) => t.val
  | Sum.inr (Sum.inr (t, _, _, _)) => t.val

private def setℱ (t : ℕ) : Set WitnessCoin := {c | coinRound c < t}

private def set𝒢 (t : ℕ) (_i : Fin 2) (k : ℕ) : Set WitnessCoin :=
  setℱ t ∪ {c | ∃ (t' : Fin 16) (i' : Fin 2) (k' : Fin 2) (j : Fin 2),
      c = Sum.inr (Sum.inl (t', i', k', j)) ∧ t'.val = t ∧ k'.val < k} ∪
    {c | ∃ (t' : Fin 16) (i' : Fin 2) (k' : Fin 3) (j : Fin 2),
      c = Sum.inr (Sum.inr (t', i', k', j)) ∧ t'.val = t ∧ k'.val ≤ k}

private def setℋ (t : ℕ) : Set WitnessCoin :=
  setℱ t ∪ {c | ∃ (t' : Fin 16) (i' : Fin 2) (k' : Fin 2) (j : Fin 2),
      c = Sum.inr (Sum.inl (t', i', k', j)) ∧ t'.val = t} ∪
    {c | ∃ (t' : Fin 16) (i' : Fin 2) (k' : Fin 3) (j : Fin 2),
      c = Sum.inr (Sum.inr (t', i', k', j)) ∧ t'.val = t}

private def witnessAct (t : ℕ) (ω : WitnessSpace) : Finset (Fin 2) :=
  if h : t < 16 then if ω (Sum.inl ⟨t, h⟩) then {1} else {0} else {0}

private def witnessBUpd (t : ℕ) (ω : WitnessSpace) (i : Fin 2) (k : ℕ) (j : Fin 2) : Bool :=
  if ht : t < 16 then if hk : k < 2 then ω (Sum.inr (Sum.inl (⟨t, ht⟩, i, ⟨k, hk⟩, j)))
  else false else false

private def witnessBEval (t : ℕ) (ω : WitnessSpace) (i : Fin 2) (k : ℕ) (j : Fin 2) : Bool :=
  if ht : t < 16 then if hk : k < 3 then ω (Sum.inr (Sum.inr (⟨t, ht⟩, i, ⟨k, hk⟩, j)))
  else false else false

private def witnessStochSeq (γ η₀ θ₀ : ℝ) : ℕ → WitnessSpace → ℝ
  | 0, _ => 1
  | t + 1, ω => ((witnessAct t ω).card : ℝ)⁻¹ • ∑ i ∈ witnessAct t ω,
      miniBatchLocalPt γ η₀ θ₀ (witnessSampleG i) (witnessBUpd t ω i) (witnessBEval t ω i)
        (witnessStochSeq γ η₀ θ₀ t ω) 2

/-- Concrete non-degenerate joint non-vacuity witness on `ℝ` with `m = 2` heterogeneous
pseudo-Huber client objectives: simultaneously inhabits (1) the deterministic local-smoothness
convergence theorem with `K = 2` adaptive inner steps and explicit uniform smoothness `Ltilde = 5`
across all `T > 0`, and (2) the end-to-end mini-batch stochastic convergence theorem on a genuine
finite product probability space `(Ω, μ)` with `T = 16` rounds, partial client participation
`s = 1 < m = 2`, `K = 2` adaptive inner steps, batch size `b = 2`, and strictly positive mini-batch
gradient variance (`∫ ω, ‖gUpd 0 ω 0 0 - g 0 (x 0 ω)‖ ^ 2 ∂μ = 1 / 2 > 0`). -/
theorem nonconvex_repaired_nonvacuity_witness :
    ∃ (D : Fin 2 → Measure Bool) (F : Fin 2 → ℝ → Bool → ℝ)
      (G_sample : Fin 2 → ℝ → Bool → ℝ) (g : Fin 2 → ℝ → ℝ),
      let f : Fin 2 → ℝ → ℝ := fun i ↦ stochClientObj (D i) (F i)
      HasBoundedGrad 5 g ∧ HasBoundedHeterogeneity (1 / 4) g ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad 5 (f i) (g i)) ∧
      (∀ y : ℝ, (0 : ℝ) ≤ avgObj f y) ∧ avgGrad g 1 ≠ 0 ∧ g 0 1 ≠ g 1 1 ∧
      (∀ T : ℕ, 0 < T →
        let γ := (1 : ℝ) / ((2 : ℝ) * Real.sqrt T)
        let c_u : ℝ := (max 1 2) ^ 2 * 1; let c_min : ℝ := min 1 (1 / (2 * 5))
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
            ‖avgGrad g (detDeltaRoundSeq γ γ 1 g 1 2 t)‖ ^ 2 ≤
          (4 / (c_min * 1 * (1 - Real.sqrt (1 / 4)))) * ((avgObj f 1 - 0) / Real.sqrt T) +
            max (4 * c_u ^ 3 * 1 ^ 2 / (c_min * (1 - Real.sqrt (1 / 4)) ^ 2))
                ((8 * (1 + 1 / 4) * c_u ^ 2 * 1 / (c_min * (1 - Real.sqrt (1 / 4)))) ^ 2) *
              (5 ^ 2 * 5 ^ 2 / T) +
            (16 * c_u ^ 4 * 1 ^ 3 / (c_min * (1 - Real.sqrt (1 / 4)))) *
              (5 ^ 3 * 5 ^ 2 / Real.sqrt ((T : ℝ) ^ 3))) ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
          (x : ℕ → Ω → ℝ) (BUpd BEval : ℕ → Ω → Fin 2 → ℕ → Fin 2 → Bool)
          (act : ℕ → Ω → Finset (Fin 2)),
        let c₀ : ℝ := 1 / 10000; let γ : ℝ := c₀ / ((2 : ℝ) * Real.sqrt (16 : ℕ))
        let c₂ : ℝ := 1 / (2 : ℕ); let c₃ : ℝ := (max (1 : ℝ) 2) ^ 2 * 1
        let Ψ₁ : ℝ := max ((1 : ℝ) ^ 2 / (2 : ℕ)) (avgObj f 1 - 0)
        let Ψ₂ : ℝ := (1 : ℝ) ^ 2 / (2 : ℕ) + (5 : ℝ) ^ 2
        (∀ t < 16, ∀ ω, (act t ω).card = 1) ∧
        (∀ t < 16, ∀ ω, x (t + 1) ω = ((act t ω).card : ℝ)⁻¹ • ∑ i ∈ act t ω,
          miniBatchLocalPt γ γ 1 (G_sample i) (BUpd t ω i) (BEval t ω i) (x t ω) 2) ∧
        0 < ∫ ω, ‖miniBatchGrad (G_sample 0) (x 0 ω) (BUpd 0 ω 0 0) - g 0 (x 0 ω)‖ ^ 2 ∂μ ∧
        ((16 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range 16, ∫ ω, ‖avgGrad g (x t ω)‖ ^ 2 ∂μ ≤
          (4 / (1 - Real.sqrt (1 / 4)) * ((c₂ * c₀)⁻¹ + 2 * 5 * c₃ ^ 2 * c₀ / c₂)) *
              (Ψ₁ / Real.sqrt (16 : ℕ)) +
            (4 * c₃ ^ 3 * c₀ ^ 2 / (c₂ * (1 - Real.sqrt (1 / 4)) ^ 2)) *
              (5 ^ 2 * Ψ₂ / (16 : ℕ)) +
            (16 * c₃ ^ 4 * c₀ ^ 3 / (c₂ * (1 - Real.sqrt (1 / 4)))) *
              (5 ^ 3 * Ψ₂ / Real.sqrt (((16 : ℕ) : ℝ) ^ 3))) := by
  let D : Fin 2 → Measure Bool := fun _ ↦ coinMeasure
  have hf_eq : (fun i ↦ stochClientObj (D i) (witnessSampleF i)) = witnessF := by
    ext i x; exact witness_stochClientObj_eq i x
  have hsmooth : ∀ i : Fin 2,
      TauCeti.HasLipschitzGrad 5 (stochClientObj (D i) (witnessSampleF i)) (witnessG i) :=
    fun i ↦ by rw [show stochClientObj (D i) (witnessSampleF i) = witnessF i from
      funext (witness_stochClientObj_eq i)]; exact witness_hasLipschitzGrad i
  have hlow : ∀ y : ℝ, (0 : ℝ) ≤ avgObj (fun i ↦ stochClientObj (D i) (witnessSampleF i)) y := by
    rw [hf_eq]; intro y; rw [avgObj_apply, Fin.sum_univ_two, Fintype.card_fin]
    have hs := Real.one_le_sqrt.mpr (by linarith [sq_nonneg y] : 1 ≤ 1 + y ^ 2)
    simp only [witnessF, witnessCoeff]; linarith
  have hs1 : Real.sqrt (1 + (1 : ℝ) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨D, witnessSampleF, witnessSampleG, witnessG, witness_hasBoundedGrad,
    witness_hasBoundedHeterogeneity, hsmooth, hlow, ?_, ?_, ?_, ?_⟩
  · rw [avgGrad_apply, Fin.sum_univ_two, Fintype.card_fin]
    simp only [witnessG, witnessCoeff, smul_eq_mul]; intro h0; field_simp [hs1] at h0; linarith
  · simp only [witnessG, witnessCoeff]; intro h0; field_simp [hs1] at h0; linarith
  · intro T hT
    have hdet := (nonconvex_convergence_deterministic (f := fun i ↦ stochClientObj (D i)
      (witnessSampleF i)) (g := witnessG) (G := 5) (ρ := 1 / 4) (fStar := 0) (c₀ := 1) (c₁ := 1)
      (θ₀ := 1) (T := T) (K := 2)
      (fun i ↦ (LipschitzWith.of_dist_le_mul (K := 5) fun x y ↦ by
        simpa [dist_eq_norm] using (hsmooth i).lipschitz x y).locallyLipschitz)
      (fun i y ↦ (hsmooth i).hasFDerivAt y) witness_hasBoundedGrad witness_hasBoundedHeterogeneity
      (by norm_num) (by norm_num) hlow hT (by decide) (by norm_num) (by norm_num) (by norm_num)
      (1 : ℝ)).2 (by norm_num : (0 : ℝ) < 5) (fun i ↦
        (PaperLib.Optimization.isLipschitzGradOn_univ_iff_hasLipschitzGrad.mpr
          (hsmooth i)).subset (Set.subset_univ _))
    simpa [one_mul] using hdet
  · let c₀ : ℝ := 1 / 10000
    let γ : ℝ := c₀ / ((2 : ℕ) * Real.sqrt (16 : ℕ))
    let x := witnessStochSeq γ (1 * γ) 1
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace WitnessSpace) :=
      { seq := fun t ↦ mSet (setℱ t)
        mono' := fun _ _ hle ↦ biSup_mono fun _ hc ↦ lt_of_lt_of_le hc hle
        le' := fun t ↦ mSet_le (setℱ t) }
    let 𝒢 : ℕ → Fin 2 → ℕ → MeasurableSpace WitnessSpace := fun t i k ↦ mSet (set𝒢 t i k)
    let ℋ : ℕ → MeasurableSpace WitnessSpace := fun t ↦ mSet (setℋ t)
    refine ⟨WitnessSpace, inferInstance, witnessMeasure, inferInstance, x, witnessBUpd,
      witnessBEval, witnessAct, ?_⟩
    have hcard : ∀ t < 16, ∀ ω, (witnessAct t ω).card = 1 := fun t ht ω ↦ by
      simp only [witnessAct, ht, ↓reduceDIte]; split_ifs <;> rfl
    have hx_step' : ∀ t < 16, ∀ ω, x (t + 1) ω = ((witnessAct t ω).card : ℝ)⁻¹ •
        ∑ i ∈ witnessAct t ω, miniBatchLocalPt γ γ 1 (witnessSampleG i) (witnessBUpd t ω i)
          (witnessBEval t ω i) (x t ω) 2 := fun t _ ω ↦ by
      simp only [x, witnessStochSeq, one_mul]
    have hvar_pos : 0 < ∫ ω,
        ‖miniBatchGrad (witnessSampleG 0) (x 0 ω) (witnessBUpd 0 ω 0 0) -
          witnessG 0 (x 0 ω)‖ ^ 2 ∂witnessMeasure := by
      let c0 : WitnessCoin := Sum.inr (Sum.inl (0, 0, 0, 0))
      let c1 : WitnessCoin := Sum.inr (Sum.inl (0, 0, 0, 1))
      have hc01 : c0 ≠ c1 := by decide
      have hpt : ∀ ω : WitnessSpace,
          ‖miniBatchGrad (witnessSampleG 0) (x 0 ω) (witnessBUpd 0 ω 0 0) -
            witnessG 0 (x 0 ω)‖ ^ 2 =
            (1 / 2 : ℝ) + (1 / 2 : ℝ) * (witnessSign (ω c0) * witnessSign (ω c1)) := fun ω ↦ by
        have hb0 : witnessBUpd 0 ω 0 0 0 = ω c0 := rfl
        have hb1 : witnessBUpd 0 ω 0 0 1 = ω c1 := rfl
        have h1 : miniBatchGrad (witnessSampleG 0) (x 0 ω) (witnessBUpd 0 ω 0 0) -
            witnessG 0 (x 0 ω) = (1 / 2 : ℝ) * (witnessSign (ω c0) + witnessSign (ω c1)) := by
          rw [miniBatchGrad_apply, Fin.sum_univ_two, hb0, hb1]
          simp only [x, witnessStochSeq, witnessSampleG, smul_eq_mul]
          ring
        have hs0 : witnessSign (ω c0) ^ 2 = 1 := by cases ω c0 <;> norm_num [witnessSign]
        have hs1' : witnessSign (ω c1) ^ 2 = 1 := by cases ω c1 <;> norm_num [witnessSign]
        rw [h1, Real.norm_eq_abs, sq_abs]; nlinarith [hs0, hs1']
      simp_rw [hpt]
      rw [integral_add (integrable_const _) Integrable.of_finite, integral_const_mul,
        integral_const]
      have hiid0 : iIndepFun (fun c (ω : WitnessSpace) ↦ ω c) witnessMeasure := iIndep_mCoord
      have hind_sign : IndepFun (witnessSign ∘ fun ω : WitnessSpace ↦ ω c0)
          (witnessSign ∘ fun ω : WitnessSpace ↦ ω c1) witnessMeasure :=
        (hiid0.indepFun hc01).comp (fun _ _ ↦ (Set.toFinite _).measurableSet)
          (fun _ _ ↦ (Set.toFinite _).measurableSet)
      have hm0 : ∫ ω : WitnessSpace, witnessSign (ω c0) ∂witnessMeasure = 0 := by
        have hmp0 : MeasurePreserving (fun ω : WitnessSpace ↦ ω c0) witnessMeasure coinMeasure :=
          measurePreserving_eval (fun _ : WitnessCoin ↦ coinMeasure) c0
        rw [integral_comp_measurePreserving_of_finite hmp0 witnessSign, integral_coinMeasure]
        norm_num [witnessSign]
      have hmul0 : ∫ a : WitnessSpace, witnessSign (a c0) * witnessSign (a c1) ∂witnessMeasure =
          0 := by
        simpa [Function.comp_apply, hm0] using
          hind_sign.integral_mul_eq_mul_integral Integrable.of_finite.aestronglyMeasurable
            Integrable.of_finite.aestronglyMeasurable
      rw [hmul0]; simp [witnessMeasure]
    have hx_dep : ∀ t, ∀ ω₁ ω₂ : WitnessSpace, (∀ c ∈ setℱ t, ω₁ c = ω₂ c) →
        x t ω₁ = x t ω₂ := by
      intro t; induction t with
      | zero => intro _ _ _; rfl
      | succ t ih =>
        intro ω₁ ω₂ hω
        have ht_prev : ∀ c ∈ setℱ t, ω₁ c = ω₂ c :=
          fun c hc ↦ hω c (Nat.lt_succ_of_lt hc)
        have hx_eq := ih ω₁ ω₂ ht_prev
        have hact_eq : witnessAct t ω₁ = witnessAct t ω₂ := by
          by_cases ht : t < 16
          · simp only [witnessAct, ht, ↓reduceDIte]
            rw [hω (Sum.inl ⟨t, ht⟩) (by simp [setℱ, coinRound])]
          · simp [witnessAct, ht]
        have hBU_eq : witnessBUpd t ω₁ = witnessBUpd t ω₂ := by
          ext i k j; by_cases ht : t < 16
          · by_cases hk : k < 2
            · simp only [witnessBUpd, ht, hk, ↓reduceDIte]
              exact hω _ (by simp [setℱ, coinRound])
            · simp [witnessBUpd, ht, hk]
          · simp [witnessBUpd, ht]
        have hBE_eq : witnessBEval t ω₁ = witnessBEval t ω₂ := by
          ext i k j; by_cases ht : t < 16
          · by_cases hk : k < 3
            · simp only [witnessBEval, ht, hk, ↓reduceDIte]
              exact hω _ (by simp [setℱ, coinRound])
            · simp [witnessBEval, ht, hk]
          · simp [witnessBEval, ht]
        simp only [x, witnessStochSeq, hact_eq, hBU_eq, hBE_eq, hx_eq]
    have hbound := nonconvex_convergence_stochastic_miniBatch (μ := witnessMeasure) ℱ 𝒢 ℋ
      (D := D) (F := witnessSampleF) (G_sample := witnessSampleG) (g := witnessG)
      (Ltilde := 5) (G := 5) (ρ := 1 / 4) (fStar := 0) (σ := 1) (c₀ := c₀) (c₁ := 1) (θ₀ := 1)
      (b := 2) (s := 1) (T := 16) (K := 2) (x := x) (act := witnessAct) (BUpd := witnessBUpd)
      (BEval := witnessBEval) (x₀ := 1) hsmooth witness_hasBoundedGrad
      witness_hasBoundedHeterogeneity (by norm_num) (by norm_num) hlow
      (fun i z ↦ ((hsmooth i).continuous_grad).add continuous_const) witness_sample_mean
      witness_sample_var (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
      (by norm_num) (by norm_num) (by ext _; rfl)
      (fun t _ ω ↦ by dsimp only [x, witnessStochSeq, γ])
      (fun t ht ω ↦ by
        simp only [witnessAct, ht, ↓reduceDIte]; split_ifs <;> decide)
      (fun _ _ _ ↦ (Set.toFinite _).measurableSet)
      (fun t ht U hU ↦ by
        have hP : ((Finset.univ : Finset (Fin 2)).powersetCard 1).card = 2 := by decide
        have hmp := measurePreserving_eval (fun _ : WitnessCoin ↦ coinMeasure) (Sum.inl ⟨t, ht⟩)
        rcases Finset.mem_powersetCard.mp hU with ⟨_, hcardU⟩
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcardU
        rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
        · have hpre : witnessAct t ⁻¹' {{0}} =
              (fun ω : WitnessSpace ↦ ω (Sum.inl ⟨t, ht⟩)) ⁻¹' {false} := by
            ext ω; simp only [witnessAct, ht, ↓reduceDIte, Set.mem_preimage, Set.mem_singleton_iff]
            cases ω (Sum.inl ⟨t, ht⟩) <;> decide
          rw [hpre, witnessMeasure, Measure.real,
            hmp.measure_preimage (measurableSet_singleton false).nullMeasurableSet]
          simp [hP, coinMeasure]
        · have hpre : witnessAct t ⁻¹' {{1}} =
              (fun ω : WitnessSpace ↦ ω (Sum.inl ⟨t, ht⟩)) ⁻¹' {true} := by
            ext ω; simp only [witnessAct, ht, ↓reduceDIte, Set.mem_preimage, Set.mem_singleton_iff]
            cases ω (Sum.inl ⟨t, ht⟩) <;> decide
          rw [hpre, witnessMeasure, Measure.real,
            hmp.measure_preimage (measurableSet_singleton true).nullMeasurableSet]
          simp [hP, coinMeasure])
      (fun t _ i k _ ↦ biSup_mono (Set.subset_union_of_subset_left (Set.subset_union_left) _))
      (fun t _ i k _ ↦ biSup_mono fun c hc ↦ by
        rcases hc with (hc | ⟨t', i', k', j, rfl, rfl, hlt⟩) | ⟨t', i', k', j, rfl, rfl, hle⟩
        · exact Or.inl (Or.inl hc)
        · exact Or.inl (Or.inr ⟨t', i', k', j, rfl, rfl, Nat.lt_succ_of_lt hlt⟩)
        · exact Or.inr ⟨t', i', k', j, rfl, rfl, Nat.le_succ_of_le hle⟩)
      (fun t _ i k _ ↦ biSup_mono fun c hc ↦ by
        rcases hc with (hc | ⟨t', i', k', j, rfl, rfl, _⟩) | ⟨t', i', k', j, rfl, rfl, _⟩
        · exact Or.inl (Or.inl hc)
        · exact Or.inl (Or.inr ⟨t', i', k', j, rfl, rfl⟩)
        · exact Or.inr ⟨t', i', k', j, rfl, rfl⟩)
      (fun t _ ↦ mSet_le (setℋ t))
      (fun t ht ↦ by
        have hdisj : Disjoint ({Sum.inl ⟨t, ht⟩} : Set WitnessCoin) (setℋ t) := by
          rw [Set.disjoint_singleton_left]
          rintro ((hc | ⟨_, _, _, _, h, _⟩) | ⟨_, _, _, _, h, _⟩)
          · simp [setℱ, coinRound] at hc
          · cases h
          · cases h
        have hind0 := indep_mSet_of_disjoint hdisj
        have hle : MeasurableSpace.comap (witnessAct t) (⊤ : MeasurableSpace (Finset (Fin 2))) ≤
            mSet {Sum.inl ⟨t, ht⟩} :=
          (@measurable_of_depends_on (Finset (Fin 2)) ⊤ {Sum.inl ⟨t, ht⟩} (witnessAct t)
            fun ω₁ ω₂ hω ↦ by
              simp only [witnessAct, ht, ↓reduceDIte, hω _ (Set.mem_singleton _)]).comap_le
        rw [Indep_iff] at hind0 ⊢
        exact fun s₁ s₂ h₁ h₂ ↦ hind0 s₁ s₂ (hle s₁ h₁) h₂)
      (fun t _ ↦
        (measurable_of_depends_on (setℱ t) (hx_dep t)).stronglyMeasurable.aestronglyMeasurable)
      (fun t ht i k hk1 ↦ measurable_of_depends_on (set𝒢 t i (k + 1)) fun ω₁ ω₂ hω ↦ by
        ext j; have hk : k < 2 := Nat.lt_of_succ_lt hk1
        simp only [witnessBUpd, ht, hk, ↓reduceDIte]
        exact hω _ (Or.inl (Or.inr ⟨⟨t, ht⟩, i, ⟨k, hk⟩, j, rfl, rfl, Nat.lt_succ_self k⟩)))
      (fun t ht i k hk ↦ measurable_of_depends_on (set𝒢 t i k) fun ω₁ ω₂ hω ↦ by
        ext j; have hk3 : k < 3 := by omega
        simp only [witnessBEval, ht, hk3, ↓reduceDIte]
        exact hω _ (Or.inr ⟨⟨t, ht⟩, i, ⟨k, hk3⟩, j, rfl, rfl, le_rfl⟩))
      (fun t ht i k hk ↦ measurable_of_depends_on (setℋ t) fun ω₁ ω₂ hω ↦ by
        ext j; simp only [witnessBUpd, ht, hk, ↓reduceDIte]
        exact hω _ (Or.inl (Or.inr ⟨⟨t, ht⟩, i, ⟨k, hk⟩, j, rfl, rfl⟩)))
      (fun t ht i k hk ↦ by
        let S_upd : Set WitnessCoin :=
          Set.range fun j : Fin 2 ↦ (Sum.inr (Sum.inl (⟨t, ht⟩, i, ⟨k, hk⟩, j)) : WitnessCoin)
        have hdisj : Disjoint S_upd (set𝒢 t i k) := by
          rw [Set.disjoint_left]
          rintro _ ⟨j, rfl⟩ (((hc | ⟨t', i', k', j', h, _, hlt⟩) | ⟨_, _, _, _, h, _⟩))
          · simp [setℱ, coinRound] at hc
          · injection h with h; injection h with h
            rcases Prod.mk.inj h with ⟨_, hrest⟩
            rcases Prod.mk.inj hrest with ⟨_, hrest2⟩
            rcases Prod.mk.inj hrest2 with ⟨hk_eq, _⟩
            have hval : k'.val = k := congr_arg Fin.val hk_eq.symm
            omega
          · cases h
        have hind0 := indep_mSet_of_disjoint hdisj
        have hle : MeasurableSpace.comap (fun ω ↦ witnessBUpd t ω i k) inferInstance ≤
            mSet S_upd := (measurable_of_depends_on S_upd fun ω₁ ω₂ hω ↦ by
              ext j; simp only [witnessBUpd, ht, hk, ↓reduceDIte]
              exact hω _ ⟨j, rfl⟩).comap_le
        rw [Indep_iff] at hind0 ⊢
        exact fun s₁ s₂ h₁ h₂ ↦ hind0 s₁ s₂ (hle s₁ h₁) h₂)
      (fun t ht i k hk ↦ by
        let g : Fin 2 → WitnessCoin := fun j ↦ Sum.inr (Sum.inl (⟨t, ht⟩, i, ⟨k, hk⟩, j))
        have hinj : Function.Injective g := fun j₁ j₂ h ↦ by
          injection h with h; injection h with h
          exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
        have hiid0 : iIndepFun (fun c (ω : WitnessSpace) ↦ ω c) witnessMeasure := iIndep_mCoord
        have hpre := hiid0.precomp hinj
        simpa [g, witnessBUpd, ht, hk] using hpre)
      (fun t ht i k hk j ↦ by
        rw [witnessMeasure]
        simpa [witnessBUpd, ht, hk, D] using
          measurePreserving_eval (fun _ : WitnessCoin ↦ coinMeasure)
            (Sum.inr (Sum.inl (⟨t, ht⟩, i, ⟨k, hk⟩, j))))
      (fun _ _ ↦ Integrable.of_finite) (fun _ _ _ _ _ _ ↦ Integrable.of_finite)
      (by
        rw [show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
            rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          show Real.sqrt ((16 : ℕ) : ℝ) = 4 by
            rw [show ((16 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        norm_num [c₀])
    exact ⟨hcard, hx_step', hvar_pos, hbound⟩

end NonvacuityWitness

end Papers.arxiv_2306_11201
