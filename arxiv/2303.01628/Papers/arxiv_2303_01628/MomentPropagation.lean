module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqiao Han, Ashkan Jasour, Brian Williams,
   "Non-Gaussian Uncertainty Minimization Based Control of Stochastic Nonlinear Robotic
   Systems", arXiv:2303.01628 (v1), https://arxiv.org/abs/2303.01628. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.TrigCharFun
public import Papers.arxiv_2303_01628.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

/-!
# Exact Characteristic-Function Moment Propagation and Deterministic Optimization Equivalence

This module formalizes Sections 5 and 6 of Weiqiao Han, Ashkan Jasour, and Brian Williams,
*Non-Gaussian Uncertainty Minimization Based Control of Stochastic Nonlinear Robotic Systems*
(`arXiv:2303.01628v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_01628.trigMonomialCharFunEval`,
  `Papers.arxiv_2303_01628.mixedTrigTermCharFunEval`,
  `Papers.arxiv_2303_01628.mixedTrigPolyCharFunEval`,
  `Papers.arxiv_2303_01628.trigPolyCharFunEval`,
  `Papers.arxiv_2303_01628.mvTrigMonomialCharFunEval`: deterministic characteristic-function
  derivative formulas implementing the Section 5 Algorithm Sketch (`\eqref{CF}`).
- `Papers.arxiv_2303_01628.cauchy_additive_step_not_integrable`: non-applicability of moment
  propagation to Cauchy disturbances (`cauchyMeasure 0 1`) even under additive linear dynamics.
- `Papers.arxiv_2303_01628.realSinc`, `Papers.arxiv_2303_01628.uniformHypercubeMeasure`,
  `Papers.arxiv_2303_01628.charFun_uniformHypercubeMeasure`: uniform probability distribution
  on `hypercubeTube xStar ε` (`0 < ε`) and its exact product-sinc characteristic function.
- `Papers.arxiv_2303_01628.CoupledTrigPolyTerm`, `Papers.arxiv_2303_01628.CoupledTrigPoly`,
  `Papers.arxiv_2303_01628.CoupledTrigPolySystem`, `Papers.arxiv_2303_01628.detMomentProp`,
  `Papers.arxiv_2303_01628.rawMoment_closedLoop_eq_detMomentProp`: closed-form coupled
  state-disturbance mixed trigonometric-polynomial closed-loop dynamics under linear feedback
  `u = G (x - x*) + u*`, closure under products and multi-index powers, and exact nonlinear
  moment propagation (`\eqref{mom_prop}`).
- `Papers.arxiv_2303_01628.detCovMatrix`, `Papers.arxiv_2303_01628.detObjective`,
  `Papers.arxiv_2303_01628.probStateUncertaintyObj`,
  `Papers.arxiv_2303_01628.stateCovMatrix_closedLoop_eq_detCovMatrix`,
  `Papers.arxiv_2303_01628.stateUncertaintyObj_eq_detObjective`,
  `Papers.arxiv_2303_01628.isMinOn_P1_iff_isMinOn_P2`,
  `Papers.arxiv_2303_01628.exists_optimal_gain_P2`: exact equivalence between the stochastic
  controller design problem (`\eqref{P1}`) and the deterministic optimization problem
  (`\eqref{P2}`), together with compact-box existence of optimal feedback gains.

## Source correspondence

- `\label{CF}`, Algorithm Sketch (`section/5momprop.tex:9-24`): `trigMonomialCharFunEval`,
  `mixedTrigTermCharFunEval`, `mixedTrigPolyCharFunEval`, `trigPolyCharFunEval`,
  `mvTrigMonomialCharFunEval`, `algorithmSketch_1D`, `integral_mixedTrigTerm_eq_charFun`,
  `integral_mixedTrigPoly_eq_charFun`, `integral_trigPoly_eq_charFun`, `algorithmSketch_mv`.
- Cauchy moment non-existence (`main.tex:191`): `cauchy_additive_step_not_integrable`.
- `\label{mom_prop}` (`section/5momprop.tex:27-33`): `uniformHypercubeMeasure`,
  `charFun_uniformHypercubeMeasure`, `CoupledTrigPolyTerm`, `CoupledTrigPoly`,
  `CoupledTrigPolySystem`, `detMomentProp`, `rawMoment_closedLoop_eq_detMomentProp_of_memLp`,
  `rawMoment_closedLoop_eq_detMomentProp`.
- `\label{P2}` (`main.tex:341-353`): `detCovMatrix`, `detObjective`,
  `stateCovMatrix_closedLoop_eq_detCovMatrix`, `stateUncertaintyObj_eq_detObjective`,
  `isMinOn_P1_iff_isMinOn_P2`, `exists_optimal_gain_P2`, `exists_optimal_gain_P1`.

## Formalization Notes

None in Sections 5–6 (see `README.md#formalization-notes` for Section 7.1).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_01628

open Complex Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix MeasureTheory ProbabilityTheory RealInnerProductSpace

private lemma integral_finset_sum_univ {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} (f : ι → α → ℝ) (hf : ∀ i, Integrable (f i) μ) :
    ∫ a, (∑ i, f i a) ∂μ = ∑ i, ∫ a, f i a ∂μ := by
  classical
  have hgen : ∀ s : Finset ι,
      Integrable (fun a ↦ ∑ i ∈ s, f i a) μ ∧
        ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      simp_rw [Finset.sum_insert hx]
      exact ⟨(hf x).add ih.1, by rw [integral_add (hf x) ih.1, ih.2]⟩
  exact (hgen Finset.univ).2

/-! ### Section 5.1: Characteristic-Function Evaluation and Algorithm Sketch -/

/-- Deterministic characteristic-function derivative formula evaluating the expectation of a
one-dimensional mixed trigonometric-polynomial monomial `x ^ a * ∏ cos(...)^β * ∏ sin(...)^γ`
via the Algorithm Sketch (`\eqref{CF}`). -/
def trigMonomialCharFunEval (Φ : ℝ → ℂ) (a : ℕ) {p q : ℕ}
    (c : Fin p → ℝ) (δ : Fin p → ℝ) (β : Fin p → ℕ)
    (s : Fin q → ℝ) (η : Fin q → ℝ) (γ : Fin q → ℕ) : ℝ :=
  (∑ m : ProbabilityTheory.TrigProdIdx β γ,
    ProbabilityTheory.trigProdCoeff δ β η γ m * (-Complex.I) ^ a *
      iteratedDeriv a Φ (ProbabilityTheory.trigProdFreqReal c s β γ m)).re

lemma trigMonomialCharFunEval_def (Φ : ℝ → ℂ) (a : ℕ) {p q : ℕ}
    (c : Fin p → ℝ) (δ : Fin p → ℝ) (β : Fin p → ℕ)
    (s : Fin q → ℝ) (η : Fin q → ℝ) (γ : Fin q → ℕ) :
    trigMonomialCharFunEval Φ a c δ β s η γ =
      (∑ m : ProbabilityTheory.TrigProdIdx β γ,
        ProbabilityTheory.trigProdCoeff δ β η γ m * (-Complex.I) ^ a *
          iteratedDeriv a Φ (ProbabilityTheory.trigProdFreqReal c s β γ m)).re := by
  rfl

/-- One-dimensional Algorithm Sketch theorem (`\eqref{CF}`): the expectation of any 1D mixed
trigonometric-polynomial term equals `trigMonomialCharFunEval` applied to `charFun (P.map X)`. -/
theorem algorithmSketch_1D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {a : ℕ} (hX : MemLp X a P) {p q : ℕ}
    (c : Fin p → ℝ) (δ : Fin p → ℝ) (β : Fin p → ℕ)
    (s : Fin q → ℝ) (η : Fin q → ℝ) (γ : Fin q → ℕ) :
    ∫ ω, X ω ^ a * ((∏ j, Real.cos (c j * X ω + δ j) ^ β j) *
        (∏ r, Real.sin (s r * X ω + η r) ^ γ r)) ∂P =
      trigMonomialCharFunEval (charFun (P.map X)) a c δ β s η γ :=
  ProbabilityTheory.integral_pow_mul_prod_trig_eq_iteratedDeriv_charFun hX c δ β s η γ

/-- Deterministic characteristic-function formula for a single `MixedTrigTerm` (`\eqref{CF}`). -/
def mixedTrigTermCharFunEval (Φ : ℝ → ℂ) (t : MixedTrigTerm) : ℝ :=
  t.coeff * trigMonomialCharFunEval Φ t.polyExp ![1] ![0] ![t.cosExp] ![1] ![0] ![t.sinExp]

lemma mixedTrigTermCharFunEval_def (Φ : ℝ → ℂ) (t : MixedTrigTerm) :
    mixedTrigTermCharFunEval Φ t =
      t.coeff *
        trigMonomialCharFunEval Φ t.polyExp ![1] ![0] ![t.cosExp] ![1] ![0] ![t.sinExp] := by
  rfl

/-- Exact expectation of `MixedTrigTerm.eval` via `charFun (P.map X)` (`\eqref{CF}`). -/
theorem integral_mixedTrigTerm_eq_charFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (t : MixedTrigTerm)
    (hX : MemLp X t.polyExp P) :
    ∫ ω, t.eval (X ω) ∂P = mixedTrigTermCharFunEval (charFun (P.map X)) t := by
  have h0 := algorithmSketch_1D hX ![1] ![0] ![t.cosExp] ![1] ![0] ![t.sinExp]
  simp only [Fin.prod_univ_one, Fin.isValue, Matrix.cons_val_zero, one_mul, add_zero] at h0
  simp only [MixedTrigTerm.eval_apply, mixedTrigTermCharFunEval_def, mul_assoc]
  rw [integral_const_mul, h0]

/-- Deterministic characteristic-function formula for `MixedTrigPoly` (`\eqref{CF}`). -/
def mixedTrigPolyCharFunEval (Φ : ℝ → ℂ) {n : ℕ} (Q : MixedTrigPoly n) : ℝ :=
  ∑ k : Fin (n + 1), mixedTrigTermCharFunEval Φ (Q.terms k)

lemma mixedTrigPolyCharFunEval_def (Φ : ℝ → ℂ) {n : ℕ} (Q : MixedTrigPoly n) :
    mixedTrigPolyCharFunEval Φ Q =
      ∑ k : Fin (n + 1), mixedTrigTermCharFunEval Φ (Q.terms k) := by
  rfl

/-- Exact expectation of `MixedTrigPoly.eval` via `charFun (P.map X)` (`\eqref{CF}`). -/
theorem integral_mixedTrigPoly_eq_charFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {n : ℕ} (Q : MixedTrigPoly n)
    (hX : ∀ k : Fin (n + 1), MemLp X (Q.terms k).polyExp P) :
    ∫ ω, Q.eval (X ω) ∂P = mixedTrigPolyCharFunEval (charFun (P.map X)) Q := by
  have hint : ∀ k : Fin (n + 1), Integrable (fun ω ↦ (Q.terms k).eval (X ω)) P := by
    intro k
    have h0 := ProbabilityTheory.integrable_pow_mul_prod_trig
      (hX k) ![1] ![0] ![(Q.terms k).cosExp] ![1] ![0] ![(Q.terms k).sinExp]
    simp only [Fin.prod_univ_one, Fin.isValue, Matrix.cons_val_zero, one_mul, add_zero] at h0
    simpa only [MixedTrigTerm.eval_apply, mul_assoc] using h0.const_mul (Q.terms k).coeff
  simp_rw [MixedTrigPoly.eval_apply]
  rw [integral_finset_sum_univ _ hint, mixedTrigPolyCharFunEval_def]
  exact Finset.sum_congr rfl fun k _ ↦ integral_mixedTrigTerm_eq_charFun (Q.terms k) (hX k)

/-- Deterministic characteristic-function formula for `TrigPoly` (`\eqref{CF}`). -/
def trigPolyCharFunEval (Φ : ℝ → ℂ) {n : ℕ} (Q : TrigPoly n) : ℝ :=
  ∑ k : Fin (n + 1),
    (Q.cosCoeff k *
        trigMonomialCharFunEval Φ 0 ![(k : ℝ)] ![0] ![1] Fin.elim0 Fin.elim0 Fin.elim0 +
      Q.sinCoeff k *
        trigMonomialCharFunEval Φ 0 Fin.elim0 Fin.elim0 Fin.elim0 ![(k : ℝ)] ![0] ![1])

lemma trigPolyCharFunEval_def (Φ : ℝ → ℂ) {n : ℕ} (Q : TrigPoly n) :
    trigPolyCharFunEval Φ Q =
      ∑ k : Fin (n + 1),
        (Q.cosCoeff k *
            trigMonomialCharFunEval Φ 0 ![(k : ℝ)] ![0] ![1] Fin.elim0 Fin.elim0 Fin.elim0 +
          Q.sinCoeff k *
            trigMonomialCharFunEval Φ 0 Fin.elim0 Fin.elim0 Fin.elim0 ![(k : ℝ)] ![0] ![1]) := by
  rfl

/-- Exact expectation of `TrigPoly.eval` via `charFun (P.map X)` (`\eqref{CF}`). -/
theorem integral_trigPoly_eq_charFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (hXm : AEMeasurable X P)
    {n : ℕ} (Q : TrigPoly n) :
    ∫ ω, Q.eval (X ω) ∂P = trigPolyCharFunEval (charFun (P.map X)) Q := by
  have hX0 : MemLp X (0 : ℕ) P := by
    rw [Nat.cast_zero]
    exact memLp_zero_iff_aestronglyMeasurable.mpr hXm.aestronglyMeasurable
  have hint_c : ∀ k : Fin (n + 1),
      Integrable (fun ω ↦ Q.cosCoeff k * Real.cos ((k : ℕ) * X ω)) P := by
    intro k
    have h0 := ProbabilityTheory.integrable_pow_mul_prod_trig
      hX0 ![(k : ℝ)] ![0] ![1] Fin.elim0 Fin.elim0 Fin.elim0
    simp only [pow_zero, one_mul, Fin.prod_univ_one, Fin.isValue, Matrix.cons_val_zero,
      add_zero, pow_one, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h0
    exact h0.const_mul (Q.cosCoeff k)
  have hint_s : ∀ k : Fin (n + 1),
      Integrable (fun ω ↦ Q.sinCoeff k * Real.sin ((k : ℕ) * X ω)) P := by
    intro k
    have h0 := ProbabilityTheory.integrable_pow_mul_prod_trig
      hX0 Fin.elim0 Fin.elim0 Fin.elim0 ![(k : ℝ)] ![0] ![1]
    simp only [pow_zero, one_mul, Finset.univ_eq_empty, Finset.prod_empty,
      Fin.prod_univ_one, Fin.isValue, Matrix.cons_val_zero, add_zero, pow_one] at h0
    exact h0.const_mul (Q.sinCoeff k)
  simp_rw [TrigPoly.eval_apply]
  rw [integral_finset_sum_univ
      (fun k ω ↦ Q.cosCoeff k * Real.cos ((k : ℕ) * X ω) +
        Q.sinCoeff k * Real.sin ((k : ℕ) * X ω))
      (fun k ↦ (hint_c k).add (hint_s k)),
    trigPolyCharFunEval_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_add (hint_c k) (hint_s k), integral_const_mul, integral_const_mul]
  have hc := algorithmSketch_1D hX0 ![(k : ℝ)] ![0] ![1] Fin.elim0 Fin.elim0 Fin.elim0
  simp only [pow_zero, one_mul, Fin.prod_univ_one, Fin.isValue, Matrix.cons_val_zero,
    add_zero, pow_one, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hc
  have hs := algorithmSketch_1D hX0 Fin.elim0 Fin.elim0 Fin.elim0 ![(k : ℝ)] ![0] ![1]
  simp only [pow_zero, one_mul, Finset.univ_eq_empty, Finset.prod_empty,
    Fin.prod_univ_one, Fin.isValue, Matrix.cons_val_zero, add_zero, pow_one] at hs
  rw [hc, hs]

/-- Multivariate deterministic characteristic-function Fréchet-derivative formula for a mixed
trigonometric-polynomial term on `EuclideanSpace ℝ (Fin n)` (`\eqref{CF}`). -/
def mvTrigMonomialCharFunEval {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (α : Fin n →₀ ℕ) {p q : ℕ}
    (c : Fin p → EuclideanSpace ℝ (Fin n)) (δ : Fin p → ℝ) (β : Fin p → ℕ)
    (s : Fin q → EuclideanSpace ℝ (Fin n)) (η : Fin q → ℝ) (γ : Fin q → ℕ) : ℝ :=
  (∑ m : ProbabilityTheory.TrigProdIdx β γ,
    ProbabilityTheory.trigProdCoeff δ β η γ m * (-Complex.I) ^ α.degree *
      iteratedFDeriv ℝ α.degree Φ (ProbabilityTheory.trigProdFreq c s β γ m)
        (ProbabilityTheory.monomialDir α)).re

lemma mvTrigMonomialCharFunEval_def {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (α : Fin n →₀ ℕ) {p q : ℕ}
    (c : Fin p → EuclideanSpace ℝ (Fin n)) (δ : Fin p → ℝ) (β : Fin p → ℕ)
    (s : Fin q → EuclideanSpace ℝ (Fin n)) (η : Fin q → ℝ) (γ : Fin q → ℕ) :
    mvTrigMonomialCharFunEval Φ α c δ β s η γ =
      (∑ m : ProbabilityTheory.TrigProdIdx β γ,
        ProbabilityTheory.trigProdCoeff δ β η γ m * (-Complex.I) ^ α.degree *
          iteratedFDeriv ℝ α.degree Φ (ProbabilityTheory.trigProdFreq c s β γ m)
            (ProbabilityTheory.monomialDir α)).re := by
  rfl

/-- Multivariate Algorithm Sketch theorem (`\eqref{CF}`): the expectation of any multivariate
mixed trigonometric-polynomial term equals `mvTrigMonomialCharFunEval` applied to
`charFun (P.map X)`. -/
theorem algorithmSketch_mv {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ (Fin n)}
    (α : Fin n →₀ ℕ) (hX : MemLp X α.degree P) {p q : ℕ}
    (c : Fin p → EuclideanSpace ℝ (Fin n)) (δ : Fin p → ℝ) (β : Fin p → ℕ)
    (s : Fin q → EuclideanSpace ℝ (Fin n)) (η : Fin q → ℝ) (γ : Fin q → ℕ) :
    ∫ ω, (∏ i, X ω i ^ α i) * ((∏ j, Real.cos (⟪c j, X ω⟫ + δ j) ^ β j) *
        (∏ r, Real.sin (⟪s r, X ω⟫ + η r) ^ γ r)) ∂P =
      mvTrigMonomialCharFunEval (charFun (P.map X)) α c δ β s η γ :=
  ProbabilityTheory.integral_prod_pow_mul_prod_trig_eq_iteratedFDeriv_charFun α hX c δ β s η γ

/-- Non-applicability of moment propagation to Cauchy noise: under the standard Cauchy law
`cauchyMeasure 0 1`, even the scalar additive step `x(k+1) = x₀ + w(k)` fails first-moment
integrability. -/
theorem cauchy_additive_step_not_integrable (x₀ : ℝ) :
    ¬ Integrable (fun w : ℝ ↦ x₀ + w) (cauchyMeasure 0 1) := by
  intro h
  have hsub : Integrable ((fun w : ℝ ↦ x₀ + w) - fun _ : ℝ ↦ x₀) (cauchyMeasure 0 1) :=
    h.sub (integrable_const x₀)
  have heq : ((fun w : ℝ ↦ x₀ + w) - fun _ : ℝ ↦ x₀) = fun w : ℝ ↦ w := by
    ext w
    simp
  rw [heq] at hsub
  exact ProbabilityTheory.witness_cauchyMeasure_not_integrable_id hsub

/-! ### Section 5.2: Uniform Distribution on Hypercube Tubes and Characteristic Function -/

/-- Unnormalized cardinal sine function `sinc(z) = sin(z) / z` with `sinc(0) = 1`. -/
def realSinc (z : ℝ) : ℝ :=
  if z = 0 then 1 else Real.sin z / z

@[simp]
lemma realSinc_zero : realSinc 0 = 1 := by
  simp [realSinc]

lemma realSinc_of_ne_zero {z : ℝ} (hz : z ≠ 0) : realSinc z = Real.sin z / z := by
  simp [realSinc, hz]

/-- Uniform probability distribution on the hypercube tube
`hypercubeTube xStar ε = {x | ∀ i, |x i - xStar i| ≤ ε}` (`\eqref{mom_prop}`). -/
def uniformHypercubeMeasure {nx : ℕ} (xStar : EuclideanSpace ℝ (Fin nx)) (ε : ℝ) :
    Measure (EuclideanSpace ℝ (Fin nx)) :=
  (Measure.pi fun i : Fin nx ↦
    TauCeti.Probability.uniformMeasure (xStar i - ε) (xStar i + ε)).map (WithLp.toLp 2)

lemma uniformHypercubeMeasure_def {nx : ℕ} (xStar : EuclideanSpace ℝ (Fin nx)) (ε : ℝ) :
    uniformHypercubeMeasure xStar ε =
      (Measure.pi fun i : Fin nx ↦
        TauCeti.Probability.uniformMeasure (xStar i - ε) (xStar i + ε)).map (WithLp.toLp 2) := by
  rfl

/-- For `0 < ε`, `uniformHypercubeMeasure xStar ε` is a probability measure on
`EuclideanSpace ℝ (Fin nx)`. -/
theorem isProbabilityMeasure_uniformHypercubeMeasure {nx : ℕ}
    (xStar : EuclideanSpace ℝ (Fin nx)) {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (uniformHypercubeMeasure xStar ε) := by
  have hfac : ∀ i : Fin nx,
      IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (xStar i - ε) (xStar i + ε)) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  rw [uniformHypercubeMeasure_def]
  exact ⟨by
    rw [Measure.map_apply (PiLp.continuous_toLp 2 _).measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Almost every sample under `uniformHypercubeMeasure xStar ε` lies in
`hypercubeTube xStar ε`. -/
theorem ae_mem_hypercubeTube_uniformHypercubeMeasure {nx : ℕ}
    (xStar : EuclideanSpace ℝ (Fin nx)) (ε : ℝ) :
    ∀ᵐ x ∂uniformHypercubeMeasure xStar ε, x ∈ hypercubeTube xStar ε := by
  have hmeas : MeasurableSet (hypercubeTube xStar ε) := by
    have heq : hypercubeTube xStar ε =
        ⋂ i : Fin nx, {x : EuclideanSpace ℝ (Fin nx) | |x i - xStar i| ≤ ε} := by
      ext x
      simp [mem_hypercubeTube_iff]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ (isClosed_le ?_ continuous_const).measurableSet
    exact ((PiLp.continuous_apply 2 (fun _ : Fin nx ↦ ℝ) i).sub continuous_const).abs
  rw [uniformHypercubeMeasure_def,
    ae_map_iff (PiLp.continuous_toLp 2 _).aemeasurable hmeas
      (p := fun x ↦ x ∈ hypercubeTube xStar ε)]
  simp only [mem_hypercubeTube_iff, ae_all_iff]
  intro i
  have hi := TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := xStar i - ε) (b := xStar i + ε)
  filter_upwards [Measure.tendsto_eval_ae_ae (i := i) hi] with y hy
  exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- Every finite moment order `d : ℕ` of the identity map is integrable (`MemLp id d`) under
`uniformHypercubeMeasure xStar ε` (`0 < ε`). -/
theorem memLp_id_uniformHypercubeMeasure {nx : ℕ}
    (xStar : EuclideanSpace ℝ (Fin nx)) {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    MemLp (id : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx)) d
      (uniformHypercubeMeasure xStar ε) := by
  have : IsProbabilityMeasure (uniformHypercubeMeasure xStar ε) :=
    isProbabilityMeasure_uniformHypercubeMeasure xStar hε
  let C : ℝ := Real.sqrt (∑ i : Fin nx, (|xStar i| + ε) ^ 2)
  refine MemLp.of_bound aestronglyMeasurable_id C ?_
  filter_upwards [ae_mem_hypercubeTube_uniformHypercubeMeasure xStar ε] with x hx
  rw [id_eq, PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
  rw [← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hi : |x i| ≤ |xStar i| + ε := by
    have h1 : |x i - xStar i| ≤ ε := (mem_hypercubeTube_iff.mp hx) i
    have h2 : |x i| - |xStar i| ≤ |x i - xStar i| := abs_sub_abs_le_abs_sub (x i) (xStar i)
    linarith
  rw [Real.rpow_two]
  exact pow_le_pow_left₀ (abs_nonneg (x i)) hi 2

/-- Any random vector `X` distributed as `uniformHypercubeMeasure xStar ε` (`0 < ε`) belongs to
`MemLp X d P` for every moment order `d : ℕ`. -/
theorem memLp_of_map_eq_uniformHypercubeMeasure {Ω : Type*} [MeasurableSpace Ω] {nx : ℕ}
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin nx)} (hXm : AEMeasurable X P)
    {xStar : EuclideanSpace ℝ (Fin nx)} {ε : ℝ} (hε : 0 < ε)
    (hmap : P.map X = uniformHypercubeMeasure xStar ε) (d : ℕ) :
    MemLp X d P := by
  refine (memLp_map_measure_iff aestronglyMeasurable_id hXm).mp ?_
  rw [hmap]
  exact memLp_id_uniformHypercubeMeasure xStar hε d

private lemma charFun_uniformMeasure_symm_center (c ε t : ℝ) (hε : 0 < ε) :
    charFun (TauCeti.Probability.uniformMeasure (c - ε) (c + ε)) t =
      Complex.exp (((c * t : ℝ) : ℂ) * Complex.I) * (realSinc (ε * t) : ℂ) := by
  by_cases ht : t = 0
  · subst ht
    rw [TauCeti.Probability.charFun_uniformMeasure_zero (by linarith)]
    simp [realSinc_zero]
  · rw [TauCeti.Probability.charFun_uniformMeasure (by linarith) ht, realSinc_of_ne_zero
      (mul_ne_zero hε.ne' ht)]
    have hdiff :
        Complex.exp (((ε * t : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-(ε * t) : ℝ) : ℂ) * Complex.I) =
          2 * Complex.I * (Real.sin (ε * t) : ℂ) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        Complex.ofReal_neg]
      ring
    have hnum :
        Complex.exp (Complex.I * ↑(c + ε) * ↑t) - Complex.exp (Complex.I * ↑(c - ε) * ↑t) =
          Complex.exp (((c * t : ℝ) : ℂ) * Complex.I) *
            (2 * Complex.I * (Real.sin (ε * t) : ℂ)) := by
      have he1 : Complex.I * ↑(c + ε) * ↑t =
          ((c * t : ℝ) : ℂ) * Complex.I + ((ε * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have he2 : Complex.I * ↑(c - ε) * ↑t =
          ((c * t : ℝ) : ℂ) * Complex.I + ((-(ε * t) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [he1, he2, Complex.exp_add, Complex.exp_add, ← mul_sub, hdiff]
    have hden :
        Complex.I * ↑(c + ε - (c - ε)) * ↑t =
          (2 * Complex.I) * ((ε * t : ℝ) : ℂ) := by
      push_cast; ring
    rw [hnum, hden]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hεt : ((ε * t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hε.ne' ht)
    rw [Complex.ofReal_div]
    field_simp [h2I, hεt]

/-- Closed-form characteristic function of `uniformHypercubeMeasure xStar ε` (`0 < ε`):
`Φ_x(t) = exp(i ⟨x*, t⟩) * ∏ j, sinc(ε * t_j)` (`\eqref{mom_prop}`). -/
theorem charFun_uniformHypercubeMeasure {nx : ℕ}
    (xStar : EuclideanSpace ℝ (Fin nx)) {ε : ℝ} (hε : 0 < ε)
    (t : EuclideanSpace ℝ (Fin nx)) :
    charFun (uniformHypercubeMeasure xStar ε) t =
      Complex.exp ((⟪xStar, t⟫ : ℂ) * Complex.I) *
        ∏ i : Fin nx, (realSinc (ε * t i) : ℂ) := by
  have : ∀ i : Fin nx,
      IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (xStar i - ε) (xStar i + ε)) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  rw [uniformHypercubeMeasure_def, MeasureTheory.charFun_pi]
  simp_rw [charFun_uniformMeasure_symm_center _ ε _ hε, Finset.prod_mul_distrib,
    ← Complex.exp_sum]
  congr 2
  rw [PiLp.inner_apply, Complex.ofReal_sum]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm (t _),
    Complex.ofReal_mul, Finset.sum_mul]

/-! ### Section 5.3: Coupled Mixed Trigonometric-Polynomial Closed-Loop Dynamics -/

/-- Substitution of the affine state-feedback law `u = G(x - x*) + u*` into an affine argument
`⟨a_x, x⟩ + ⟨a_u, u⟩ + δ₀`, showing how the gain matrix `G` enters the state frequency vector
`a_x + Gᵀ a_u` and phase shift `δ₀ + ⟨a_u, u*⟩ - ⟨Gᵀ a_u, x*⟩` (`\eqref{Con1}`,
`\eqref{mom_prop}`). -/
theorem inner_linearFeedback_add {nx nu : ℕ}
    (a_x : EuclideanSpace ℝ (Fin nx)) (a_u : EuclideanSpace ℝ (Fin nu)) (δ₀ : ℝ)
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (x : EuclideanSpace ℝ (Fin nx)) :
    ⟪a_x, x⟫ + ⟪a_u, linearFeedback G xStar uStar x⟫ + δ₀ =
      ⟪a_x + Gᵀ.toEuclideanLin a_u, x⟫ +
        (δ₀ + ⟪a_u, uStar⟫ - ⟪Gᵀ.toEuclideanLin a_u, xStar⟫) := by
  have hadj : ∀ v : EuclideanSpace ℝ (Fin nx),
      ⟪a_u, G.toEuclideanLin v⟫ = ⟪Gᵀ.toEuclideanLin a_u, v⟫ := by
    intro v
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hfb : linearFeedback G xStar uStar x = G.toEuclideanLin (x - xStar) + uStar := by
    ext i
    simp [linearFeedback_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct]
  rw [hfb, inner_add_right, hadj (x - xStar), inner_sub_right, inner_add_left]
  ring

/-- A single coupled state-disturbance mixed trigonometric-polynomial term parameterized by the
feedback gain matrix `G` and nominal trajectory `(x*, u*)` (`\eqref{mom_prop}`). -/
structure CoupledTrigPolyTerm (nx nu nw : ℕ) where
  /-- Gain- and nominal-dependent scalar coefficient. -/
  coeff : Matrix (Fin nu) (Fin nx) ℝ → EuclideanSpace ℝ (Fin nx) →
    EuclideanSpace ℝ (Fin nu) → ℝ
  /-- State monomial multi-index `α_x`. -/
  stateExp : Fin nx →₀ ℕ
  /-- Number of state cosine factors `p_x`. -/
  stateCosCount : ℕ
  /-- Gain-dependent state cosine frequency vectors `c_j(G)`. -/
  stateCosFreq : Matrix (Fin nu) (Fin nx) ℝ → Fin stateCosCount → EuclideanSpace ℝ (Fin nx)
  /-- Gain- and nominal-dependent state cosine phase shifts `δ_j(G, x*, u*)`. -/
  stateCosPhase : Matrix (Fin nu) (Fin nx) ℝ → EuclideanSpace ℝ (Fin nx) →
    EuclideanSpace ℝ (Fin nu) → Fin stateCosCount → ℝ
  /-- State cosine exponents `β_j`. -/
  stateCosExp : Fin stateCosCount → ℕ
  /-- Number of state sine factors `q_x`. -/
  stateSinCount : ℕ
  /-- Gain-dependent state sine frequency vectors `s_r(G)`. -/
  stateSinFreq : Matrix (Fin nu) (Fin nx) ℝ → Fin stateSinCount → EuclideanSpace ℝ (Fin nx)
  /-- Gain- and nominal-dependent state sine phase shifts `η_r(G, x*, u*)`. -/
  stateSinPhase : Matrix (Fin nu) (Fin nx) ℝ → EuclideanSpace ℝ (Fin nx) →
    EuclideanSpace ℝ (Fin nu) → Fin stateSinCount → ℝ
  /-- State sine exponents `γ_r`. -/
  stateSinExp : Fin stateSinCount → ℕ
  /-- Disturbance monomial multi-index `α_w`. -/
  noiseExp : Fin nw →₀ ℕ
  /-- Number of disturbance cosine factors `p_w`. -/
  noiseCosCount : ℕ
  /-- Disturbance cosine frequency vectors `c'_{j'}`. -/
  noiseCosFreq : Fin noiseCosCount → EuclideanSpace ℝ (Fin nw)
  /-- Disturbance cosine phase shifts `δ'_{j'}`. -/
  noiseCosPhase : Fin noiseCosCount → ℝ
  /-- Disturbance cosine exponents `β'_{j'}`. -/
  noiseCosExp : Fin noiseCosCount → ℕ
  /-- Number of disturbance sine factors `q_w`. -/
  noiseSinCount : ℕ
  /-- Disturbance sine frequency vectors `s'_{r'}`. -/
  noiseSinFreq : Fin noiseSinCount → EuclideanSpace ℝ (Fin nw)
  /-- Disturbance sine phase shifts `η'_{r'}`. -/
  noiseSinPhase : Fin noiseSinCount → ℝ
  /-- Disturbance sine exponents `γ'_{r'}`. -/
  noiseSinExp : Fin noiseSinCount → ℕ

/-- State factor of a `CoupledTrigPolyTerm` evaluated at `(G, x*, u*, x)`. -/
def CoupledTrigPolyTerm.stateEval {nx nu nw : ℕ} (t : CoupledTrigPolyTerm nx nu nw)
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (x : EuclideanSpace ℝ (Fin nx)) : ℝ :=
  (∏ a : Fin nx, x a ^ t.stateExp a) *
    ((∏ j : Fin t.stateCosCount,
        Real.cos (⟪t.stateCosFreq G j, x⟫ + t.stateCosPhase G xStar uStar j) ^ t.stateCosExp j) *
      (∏ r : Fin t.stateSinCount,
        Real.sin (⟪t.stateSinFreq G r, x⟫ + t.stateSinPhase G xStar uStar r) ^ t.stateSinExp r))

@[simp]
lemma CoupledTrigPolyTerm.stateEval_apply {nx nu nw : ℕ} (t : CoupledTrigPolyTerm nx nu nw)
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (x : EuclideanSpace ℝ (Fin nx)) :
    t.stateEval G xStar uStar x =
      (∏ a : Fin nx, x a ^ t.stateExp a) *
        ((∏ j : Fin t.stateCosCount,
            Real.cos (⟪t.stateCosFreq G j, x⟫ + t.stateCosPhase G xStar uStar j) ^
              t.stateCosExp j) *
          (∏ r : Fin t.stateSinCount,
            Real.sin (⟪t.stateSinFreq G r, x⟫ + t.stateSinPhase G xStar uStar r) ^
              t.stateSinExp r)) := by
  rfl

/-- Disturbance factor of a `CoupledTrigPolyTerm` evaluated at `w`. -/
def CoupledTrigPolyTerm.noiseEval {nx nu nw : ℕ} (t : CoupledTrigPolyTerm nx nu nw)
    (w : EuclideanSpace ℝ (Fin nw)) : ℝ :=
  (∏ b : Fin nw, w b ^ t.noiseExp b) *
    ((∏ j : Fin t.noiseCosCount,
        Real.cos (⟪t.noiseCosFreq j, w⟫ + t.noiseCosPhase j) ^ t.noiseCosExp j) *
      (∏ r : Fin t.noiseSinCount,
        Real.sin (⟪t.noiseSinFreq r, w⟫ + t.noiseSinPhase r) ^ t.noiseSinExp r))

@[simp]
lemma CoupledTrigPolyTerm.noiseEval_apply {nx nu nw : ℕ} (t : CoupledTrigPolyTerm nx nu nw)
    (w : EuclideanSpace ℝ (Fin nw)) :
    t.noiseEval w =
      (∏ b : Fin nw, w b ^ t.noiseExp b) *
        ((∏ j : Fin t.noiseCosCount,
            Real.cos (⟪t.noiseCosFreq j, w⟫ + t.noiseCosPhase j) ^ t.noiseCosExp j) *
          (∏ r : Fin t.noiseSinCount,
            Real.sin (⟪t.noiseSinFreq r, w⟫ + t.noiseSinPhase r) ^ t.noiseSinExp r)) := by
  rfl

/-- Pointwise evaluation of a `CoupledTrigPolyTerm` at `(G, x*, u*, x, w)`. -/
def CoupledTrigPolyTerm.eval {nx nu nw : ℕ} (t : CoupledTrigPolyTerm nx nu nw)
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (x : EuclideanSpace ℝ (Fin nx)) (w : EuclideanSpace ℝ (Fin nw)) : ℝ :=
  t.coeff G xStar uStar * (t.stateEval G xStar uStar x * t.noiseEval w)

@[simp]
lemma CoupledTrigPolyTerm.eval_apply {nx nu nw : ℕ} (t : CoupledTrigPolyTerm nx nu nw)
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (x : EuclideanSpace ℝ (Fin nx)) (w : EuclideanSpace ℝ (Fin nw)) :
    t.eval G xStar uStar x w =
      t.coeff G xStar uStar * (t.stateEval G xStar uStar x * t.noiseEval w) := by
  rfl

private lemma continuous_stateEval {nx nu nw : ℕ} (t : CoupledTrigPolyTerm nx nu nw)
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu)) :
    Continuous (t.stateEval G xStar uStar) := by
  change Continuous fun x ↦ t.stateEval G xStar uStar x
  simp_rw [CoupledTrigPolyTerm.stateEval_apply]
  fun_prop

private lemma continuous_noiseEval {nx nu nw : ℕ} (t : CoupledTrigPolyTerm nx nu nw) :
    Continuous t.noiseEval := by
  change Continuous fun w ↦ t.noiseEval w
  simp_rw [CoupledTrigPolyTerm.noiseEval_apply]
  fun_prop

/-- Multiplicative unit term evaluating identically to `1`. -/
def CoupledTrigPolyTerm.one {nx nu nw : ℕ} : CoupledTrigPolyTerm nx nu nw where
  coeff := fun _ _ _ ↦ 1
  stateExp := 0
  stateCosCount := 0
  stateCosFreq := fun _ ↦ Fin.elim0
  stateCosPhase := fun _ _ _ ↦ Fin.elim0
  stateCosExp := Fin.elim0
  stateSinCount := 0
  stateSinFreq := fun _ ↦ Fin.elim0
  stateSinPhase := fun _ _ _ ↦ Fin.elim0
  stateSinExp := Fin.elim0
  noiseExp := 0
  noiseCosCount := 0
  noiseCosFreq := Fin.elim0
  noiseCosPhase := Fin.elim0
  noiseCosExp := Fin.elim0
  noiseSinCount := 0
  noiseSinFreq := Fin.elim0
  noiseSinPhase := Fin.elim0
  noiseSinExp := Fin.elim0

lemma CoupledTrigPolyTerm.eval_one {nx nu nw : ℕ}
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (x : EuclideanSpace ℝ (Fin nx)) (w : EuclideanSpace ℝ (Fin nw)) :
    (CoupledTrigPolyTerm.one (nx := nx) (nu := nu) (nw := nw)).eval G xStar uStar x w = 1 := by
  change (1 : ℝ) * ((∏ a : Fin nx, x a ^ (0 : Fin nx →₀ ℕ) a) *
      ((∏ j : Fin 0, Real.cos (⟪Fin.elim0 j, x⟫ + Fin.elim0 j) ^ Fin.elim0 j) *
        (∏ r : Fin 0, Real.sin (⟪Fin.elim0 r, x⟫ + Fin.elim0 r) ^ Fin.elim0 r)) *
      ((∏ b : Fin nw, w b ^ (0 : Fin nw →₀ ℕ) b) *
        ((∏ j : Fin 0, Real.cos (⟪Fin.elim0 j, w⟫ + Fin.elim0 j) ^ Fin.elim0 j) *
          (∏ r : Fin 0, Real.sin (⟪Fin.elim0 r, w⟫ + Fin.elim0 r) ^ Fin.elim0 r)))) = 1
  simp

/-- Product of two coupled mixed trigonometric-polynomial terms, realized by adding monomial
exponents and concatenating trigonometric factor lists. -/
def CoupledTrigPolyTerm.mul {nx nu nw : ℕ}
    (t₁ t₂ : CoupledTrigPolyTerm nx nu nw) : CoupledTrigPolyTerm nx nu nw where
  coeff := fun G xStar uStar ↦ t₁.coeff G xStar uStar * t₂.coeff G xStar uStar
  stateExp := t₁.stateExp + t₂.stateExp
  stateCosCount := t₁.stateCosCount + t₂.stateCosCount
  stateCosFreq := fun G ↦ Fin.append (t₁.stateCosFreq G) (t₂.stateCosFreq G)
  stateCosPhase := fun G xStar uStar ↦
    Fin.append (t₁.stateCosPhase G xStar uStar) (t₂.stateCosPhase G xStar uStar)
  stateCosExp := Fin.append t₁.stateCosExp t₂.stateCosExp
  stateSinCount := t₁.stateSinCount + t₂.stateSinCount
  stateSinFreq := fun G ↦ Fin.append (t₁.stateSinFreq G) (t₂.stateSinFreq G)
  stateSinPhase := fun G xStar uStar ↦
    Fin.append (t₁.stateSinPhase G xStar uStar) (t₂.stateSinPhase G xStar uStar)
  stateSinExp := Fin.append t₁.stateSinExp t₂.stateSinExp
  noiseExp := t₁.noiseExp + t₂.noiseExp
  noiseCosCount := t₁.noiseCosCount + t₂.noiseCosCount
  noiseCosFreq := Fin.append t₁.noiseCosFreq t₂.noiseCosFreq
  noiseCosPhase := Fin.append t₁.noiseCosPhase t₂.noiseCosPhase
  noiseCosExp := Fin.append t₁.noiseCosExp t₂.noiseCosExp
  noiseSinCount := t₁.noiseSinCount + t₂.noiseSinCount
  noiseSinFreq := Fin.append t₁.noiseSinFreq t₂.noiseSinFreq
  noiseSinPhase := Fin.append t₁.noiseSinPhase t₂.noiseSinPhase
  noiseSinExp := Fin.append t₁.noiseSinExp t₂.noiseSinExp

private lemma prod_fin_append_trig {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (trig : ℝ → ℝ) {p₁ p₂ : ℕ}
    (c₁ : Fin p₁ → E) (c₂ : Fin p₂ → E) (δ₁ : Fin p₁ → ℝ) (δ₂ : Fin p₂ → ℝ)
    (β₁ : Fin p₁ → ℕ) (β₂ : Fin p₂ → ℕ) (x : E) :
    (∏ i : Fin (p₁ + p₂),
        trig (⟪Fin.append c₁ c₂ i, x⟫ + Fin.append δ₁ δ₂ i) ^ Fin.append β₁ β₂ i) =
      (∏ j : Fin p₁, trig (⟪c₁ j, x⟫ + δ₁ j) ^ β₁ j) *
        (∏ k : Fin p₂, trig (⟪c₂ k, x⟫ + δ₂ k) ^ β₂ k) := by
  rw [Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

lemma CoupledTrigPolyTerm.eval_mul {nx nu nw : ℕ}
    (t₁ t₂ : CoupledTrigPolyTerm nx nu nw)
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (x : EuclideanSpace ℝ (Fin nx)) (w : EuclideanSpace ℝ (Fin nw)) :
    (t₁.mul t₂).eval G xStar uStar x w =
      t₁.eval G xStar uStar x w * t₂.eval G xStar uStar x w := by
  have hsm : (∏ a : Fin nx, x a ^ (t₁.stateExp + t₂.stateExp) a) =
      (∏ a : Fin nx, x a ^ t₁.stateExp a) * (∏ a : Fin nx, x a ^ t₂.stateExp a) := by
    simp_rw [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
  have hnm : (∏ b : Fin nw, w b ^ (t₁.noiseExp + t₂.noiseExp) b) =
      (∏ b : Fin nw, w b ^ t₁.noiseExp b) * (∏ b : Fin nw, w b ^ t₂.noiseExp b) := by
    simp_rw [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
  rw [CoupledTrigPolyTerm.eval, CoupledTrigPolyTerm.stateEval, CoupledTrigPolyTerm.noiseEval,
    CoupledTrigPolyTerm.mul, CoupledTrigPolyTerm.eval, CoupledTrigPolyTerm.stateEval,
    CoupledTrigPolyTerm.noiseEval, CoupledTrigPolyTerm.eval, CoupledTrigPolyTerm.stateEval,
    CoupledTrigPolyTerm.noiseEval]
  dsimp only
  rw [hsm, hnm,
    prod_fin_append_trig Real.cos (t₁.stateCosFreq G) (t₂.stateCosFreq G)
      (t₁.stateCosPhase G xStar uStar) (t₂.stateCosPhase G xStar uStar)
      t₁.stateCosExp t₂.stateCosExp x,
    prod_fin_append_trig Real.sin (t₁.stateSinFreq G) (t₂.stateSinFreq G)
      (t₁.stateSinPhase G xStar uStar) (t₂.stateSinPhase G xStar uStar)
      t₁.stateSinExp t₂.stateSinExp x,
    prod_fin_append_trig Real.cos t₁.noiseCosFreq t₂.noiseCosFreq
      t₁.noiseCosPhase t₂.noiseCosPhase t₁.noiseCosExp t₂.noiseCosExp w,
    prod_fin_append_trig Real.sin t₁.noiseSinFreq t₂.noiseSinFreq
      t₁.noiseSinPhase t₂.noiseSinPhase t₁.noiseSinExp t₂.noiseSinExp w]
  ring

/-- Finite sum of coupled state-disturbance mixed trigonometric-polynomial terms. -/
structure CoupledTrigPoly (nx nu nw : ℕ) where
  /-- Underlying list of coupled mixed trigonometric-polynomial terms. -/
  terms : List (CoupledTrigPolyTerm nx nu nw)

/-- Pointwise evaluation of a `CoupledTrigPoly`. -/
def CoupledTrigPoly.eval {nx nu nw : ℕ} (Q : CoupledTrigPoly nx nu nw)
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (x : EuclideanSpace ℝ (Fin nx)) (w : EuclideanSpace ℝ (Fin nw)) : ℝ :=
  (Q.terms.map fun t ↦ t.eval G xStar uStar x w).sum

lemma CoupledTrigPoly.eval_apply {nx nu nw : ℕ} (Q : CoupledTrigPoly nx nu nw)
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (x : EuclideanSpace ℝ (Fin nx)) (w : EuclideanSpace ℝ (Fin nw)) :
    Q.eval G xStar uStar x w = (Q.terms.map fun t ↦ t.eval G xStar uStar x w).sum := by
  rfl

@[simp]
lemma CoupledTrigPoly.eval_mk_nil {nx nu nw : ℕ}
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (x : EuclideanSpace ℝ (Fin nx)) (w : EuclideanSpace ℝ (Fin nw)) :
    (CoupledTrigPoly.mk ([] : List (CoupledTrigPolyTerm nx nu nw))).eval
      G xStar uStar x w = 0 := by
  rfl

@[simp]
lemma CoupledTrigPoly.eval_mk_cons {nx nu nw : ℕ}
    (t : CoupledTrigPolyTerm nx nu nw) (ts : List (CoupledTrigPolyTerm nx nu nw))
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (x : EuclideanSpace ℝ (Fin nx)) (w : EuclideanSpace ℝ (Fin nw)) :
    (CoupledTrigPoly.mk (t :: ts)).eval G xStar uStar x w =
      t.eval G xStar uStar x w + (CoupledTrigPoly.mk ts).eval G xStar uStar x w := by
  rfl

@[simp]
lemma CoupledTrigPoly.eval_mk_append {nx nu nw : ℕ}
    (ts₁ ts₂ : List (CoupledTrigPolyTerm nx nu nw))
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (x : EuclideanSpace ℝ (Fin nx)) (w : EuclideanSpace ℝ (Fin nw)) :
    (CoupledTrigPoly.mk (ts₁ ++ ts₂)).eval G xStar uStar x w =
      (CoupledTrigPoly.mk ts₁).eval G xStar uStar x w +
        (CoupledTrigPoly.mk ts₂).eval G xStar uStar x w := by
  simp [CoupledTrigPoly.eval]

/-- Multiplicative unit `CoupledTrigPoly`. -/
def CoupledTrigPoly.one {nx nu nw : ℕ} : CoupledTrigPoly nx nu nw :=
  ⟨[CoupledTrigPolyTerm.one]⟩

@[simp]
lemma CoupledTrigPoly.eval_one {nx nu nw : ℕ}
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (x : EuclideanSpace ℝ (Fin nx)) (w : EuclideanSpace ℝ (Fin nw)) :
    (CoupledTrigPoly.one (nx := nx) (nu := nu) (nw := nw)).eval G xStar uStar x w = 1 := by
  rw [CoupledTrigPoly.one, CoupledTrigPoly.eval_mk_cons, CoupledTrigPoly.eval_mk_nil,
    CoupledTrigPolyTerm.eval_one, add_zero]

/-- Product of two `CoupledTrigPoly` sums, witnessing closure under multiplication. -/
def CoupledTrigPoly.mul {nx nu nw : ℕ}
    (Q₁ Q₂ : CoupledTrigPoly nx nu nw) : CoupledTrigPoly nx nu nw :=
  ⟨Q₁.terms.flatMap fun t₁ ↦ Q₂.terms.map fun t₂ ↦ t₁.mul t₂⟩

private lemma eval_mk_map_mul_term {nx nu nw : ℕ}
    (t₁ : CoupledTrigPolyTerm nx nu nw) (ts₂ : List (CoupledTrigPolyTerm nx nu nw))
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (x : EuclideanSpace ℝ (Fin nx)) (w : EuclideanSpace ℝ (Fin nw)) :
    (CoupledTrigPoly.mk (ts₂.map fun t₂ ↦ t₁.mul t₂)).eval G xStar uStar x w =
      t₁.eval G xStar uStar x w * (CoupledTrigPoly.mk ts₂).eval G xStar uStar x w := by
  induction ts₂ with
  | nil => simp
  | cons t₂ ts₂ ih =>
    simp only [List.map_cons, CoupledTrigPoly.eval_mk_cons, CoupledTrigPolyTerm.eval_mul,
      mul_add, ih]

private lemma eval_mk_flatMap_mul {nx nu nw : ℕ}
    (ts₁ ts₂ : List (CoupledTrigPolyTerm nx nu nw))
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (x : EuclideanSpace ℝ (Fin nx)) (w : EuclideanSpace ℝ (Fin nw)) :
    (CoupledTrigPoly.mk (ts₁.flatMap fun t₁ ↦ ts₂.map fun t₂ ↦ t₁.mul t₂)).eval
        G xStar uStar x w =
      (CoupledTrigPoly.mk ts₁).eval G xStar uStar x w *
        (CoupledTrigPoly.mk ts₂).eval G xStar uStar x w := by
  induction ts₁ with
  | nil => simp
  | cons t₁ ts₁ ih =>
    simp only [List.flatMap_cons, CoupledTrigPoly.eval_mk_append, CoupledTrigPoly.eval_mk_cons,
      add_mul, eval_mk_map_mul_term, ih]

@[simp]
lemma CoupledTrigPoly.eval_mul {nx nu nw : ℕ}
    (Q₁ Q₂ : CoupledTrigPoly nx nu nw)
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (x : EuclideanSpace ℝ (Fin nx)) (w : EuclideanSpace ℝ (Fin nw)) :
    (Q₁.mul Q₂).eval G xStar uStar x w =
      Q₁.eval G xStar uStar x w * Q₂.eval G xStar uStar x w :=
  eval_mk_flatMap_mul Q₁.terms Q₂.terms G xStar uStar x w

/-- Natural-number power of a `CoupledTrigPoly`. -/
def CoupledTrigPoly.pow {nx nu nw : ℕ} (Q : CoupledTrigPoly nx nu nw) :
    ℕ → CoupledTrigPoly nx nu nw
  | 0 => CoupledTrigPoly.one
  | k + 1 => (Q.pow k).mul Q

@[simp]
lemma CoupledTrigPoly.eval_pow {nx nu nw : ℕ} (Q : CoupledTrigPoly nx nu nw) (k : ℕ)
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (x : EuclideanSpace ℝ (Fin nx)) (w : EuclideanSpace ℝ (Fin nw)) :
    (Q.pow k).eval G xStar uStar x w = (Q.eval G xStar uStar x w) ^ k := by
  induction k with
  | zero => simp [CoupledTrigPoly.pow]
  | succ k ih => simp [CoupledTrigPoly.pow, ih, pow_succ]

/-- Coordinatewise coupled mixed trigonometric-polynomial representation of a closed-loop
system in dimension `nx`. -/
abbrev CoupledTrigPolySystem (nx nu nw : ℕ) : Type :=
  Fin nx → CoupledTrigPoly nx nu nw

lemma CoupledTrigPolySystem_def (nx nu nw : ℕ) :
    CoupledTrigPolySystem nx nu nw = (Fin nx → CoupledTrigPoly nx nu nw) := by
  rfl

/-- Expansion of the next-state monomial `∏ i, f_i(x, u, w) ^ α_i` as a `CoupledTrigPoly`
(`\eqref{mom_prop}`). -/
def CoupledTrigPolySystem.momentPoly {nx nu nw : ℕ}
    (sys : CoupledTrigPolySystem nx nu nw) (α : Fin nx →₀ ℕ) : CoupledTrigPoly nx nu nw :=
  (Finset.univ.toList).foldl
    (fun acc i ↦ acc.mul ((sys i).pow (α i)))
    CoupledTrigPoly.one

private lemma eval_foldl_mul_pow {nx nu nw : ℕ}
    (sys : CoupledTrigPolySystem nx nu nw) (α : Fin nx →₀ ℕ)
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (x : EuclideanSpace ℝ (Fin nx)) (w : EuclideanSpace ℝ (Fin nw))
    (l : List (Fin nx)) (init : CoupledTrigPoly nx nu nw) :
    (l.foldl (fun acc i ↦ acc.mul ((sys i).pow (α i))) init).eval G xStar uStar x w =
      init.eval G xStar uStar x w *
        (l.map fun i ↦ ((sys i).eval G xStar uStar x w) ^ α i).prod := by
  induction l generalizing init with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldl_cons, ih, CoupledTrigPoly.eval_mul, CoupledTrigPoly.eval_pow,
      List.map_cons, List.prod_cons, mul_assoc]

/-- Pointwise evaluation of `sys.momentPoly α` equals `∏ i, (sys i).eval ^ α i`. -/
theorem CoupledTrigPolySystem.eval_momentPoly {nx nu nw : ℕ}
    (sys : CoupledTrigPolySystem nx nu nw) (α : Fin nx →₀ ℕ)
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (x : EuclideanSpace ℝ (Fin nx)) (w : EuclideanSpace ℝ (Fin nw)) :
    (sys.momentPoly α).eval G xStar uStar x w =
      ∏ i : Fin nx, ((sys i).eval G xStar uStar x w) ^ α i := by
  rw [CoupledTrigPolySystem.momentPoly, eval_foldl_mul_pow, CoupledTrigPoly.eval_one, one_mul,
    Finset.prod_map_toList]

/-- Predicate asserting that `closedLoopStep f xStar uStar` is realized coordinatewise by
`sys : CoupledTrigPolySystem nx nu nw`. -/
def IsCoupledTrigPolyClosedLoop {nx nu nw : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx))
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (sys : CoupledTrigPolySystem nx nu nw) : Prop :=
  ∀ (G : Matrix (Fin nu) (Fin nx) ℝ)
    (x : EuclideanSpace ℝ (Fin nx)) (w : EuclideanSpace ℝ (Fin nw)) (i : Fin nx),
    closedLoopStep f xStar uStar G x w i = (sys i).eval G xStar uStar x w

@[simp]
lemma isCoupledTrigPolyClosedLoop_iff {nx nu nw : ℕ}
    {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx)}
    {xStar : EuclideanSpace ℝ (Fin nx)} {uStar : EuclideanSpace ℝ (Fin nu)}
    {sys : CoupledTrigPolySystem nx nu nw} :
    IsCoupledTrigPolyClosedLoop f xStar uStar sys ↔
      ∀ (G : Matrix (Fin nu) (Fin nx) ℝ)
        (x : EuclideanSpace ℝ (Fin nx)) (w : EuclideanSpace ℝ (Fin nw)) (i : Fin nx),
        closedLoopStep f xStar uStar G x w i = (sys i).eval G xStar uStar x w := by
  rfl

/-- Maximum state polynomial degree occurring in `Q : CoupledTrigPoly nx nu nw`. -/
def CoupledTrigPoly.maxStateOrder {nx nu nw : ℕ} (Q : CoupledTrigPoly nx nu nw) : ℕ :=
  Q.terms.foldr (fun t acc ↦ max t.stateExp.degree acc) 0

/-- Maximum disturbance polynomial degree occurring in `Q : CoupledTrigPoly nx nu nw`. -/
def CoupledTrigPoly.maxNoiseOrder {nx nu nw : ℕ} (Q : CoupledTrigPoly nx nu nw) : ℕ :=
  Q.terms.foldr (fun t acc ↦ max t.noiseExp.degree acc) 0

private lemma stateExp_degree_le_foldr {nx nu nw : ℕ}
    {ts : List (CoupledTrigPolyTerm nx nu nw)} {t : CoupledTrigPolyTerm nx nu nw} (ht : t ∈ ts) :
    t.stateExp.degree ≤ ts.foldr (fun s acc ↦ max s.stateExp.degree acc) 0 := by
  induction ts with
  | nil => cases ht
  | cons s ts ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ht with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

private lemma noiseExp_degree_le_foldr {nx nu nw : ℕ}
    {ts : List (CoupledTrigPolyTerm nx nu nw)} {t : CoupledTrigPolyTerm nx nu nw} (ht : t ∈ ts) :
    t.noiseExp.degree ≤ ts.foldr (fun s acc ↦ max s.noiseExp.degree acc) 0 := by
  induction ts with
  | nil => cases ht
  | cons s ts ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ht with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

/-- Deterministic expectation formula for a single `CoupledTrigPolyTerm` in terms of the
characteristic functions `Φ_x` and `Φ_ω` and feedback gain matrix `G` (`\eqref{mom_prop}`). -/
def CoupledTrigPolyTerm.detMoment {nx nu nw : ℕ}
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (t : CoupledTrigPolyTerm nx nu nw)
    (Φ_x : EuclideanSpace ℝ (Fin nx) → ℂ)
    (Φ_ω : EuclideanSpace ℝ (Fin nw) → ℂ)
    (G : Matrix (Fin nu) (Fin nx) ℝ) : ℝ :=
  t.coeff G xStar uStar *
    (mvTrigMonomialCharFunEval Φ_x t.stateExp
        (t.stateCosFreq G) (t.stateCosPhase G xStar uStar) t.stateCosExp
        (t.stateSinFreq G) (t.stateSinPhase G xStar uStar) t.stateSinExp *
      mvTrigMonomialCharFunEval Φ_ω t.noiseExp
        t.noiseCosFreq t.noiseCosPhase t.noiseCosExp
        t.noiseSinFreq t.noiseSinPhase t.noiseSinExp)

lemma CoupledTrigPolyTerm.detMoment_def {nx nu nw : ℕ}
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (t : CoupledTrigPolyTerm nx nu nw)
    (Φ_x : EuclideanSpace ℝ (Fin nx) → ℂ)
    (Φ_ω : EuclideanSpace ℝ (Fin nw) → ℂ)
    (G : Matrix (Fin nu) (Fin nx) ℝ) :
    t.detMoment xStar uStar Φ_x Φ_ω G =
      t.coeff G xStar uStar *
        (mvTrigMonomialCharFunEval Φ_x t.stateExp
            (t.stateCosFreq G) (t.stateCosPhase G xStar uStar) t.stateCosExp
            (t.stateSinFreq G) (t.stateSinPhase G xStar uStar) t.stateSinExp *
          mvTrigMonomialCharFunEval Φ_ω t.noiseExp
            t.noiseCosFreq t.noiseCosPhase t.noiseCosExp
            t.noiseSinFreq t.noiseSinPhase t.noiseSinExp) := by
  rfl

/-- Deterministic moment-propagation functional `F_α(Φ_x, Φ_ω, G)` computing the order-`α`
raw moment of `x(k+1)` from the characteristic functions `Φ_x`, `Φ_ω` and gain matrix `G`
(`\eqref{mom_prop}`). -/
def detMomentProp {nx nu nw : ℕ}
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (sys : CoupledTrigPolySystem nx nu nw) (α : Fin nx →₀ ℕ)
    (Φ_x : EuclideanSpace ℝ (Fin nx) → ℂ)
    (Φ_ω : EuclideanSpace ℝ (Fin nw) → ℂ)
    (G : Matrix (Fin nu) (Fin nx) ℝ) : ℝ :=
  ((sys.momentPoly α).terms.map fun t ↦ t.detMoment xStar uStar Φ_x Φ_ω G).sum

lemma detMomentProp_def {nx nu nw : ℕ}
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (sys : CoupledTrigPolySystem nx nu nw) (α : Fin nx →₀ ℕ)
    (Φ_x : EuclideanSpace ℝ (Fin nx) → ℂ)
    (Φ_ω : EuclideanSpace ℝ (Fin nw) → ℂ)
    (G : Matrix (Fin nu) (Fin nx) ℝ) :
    detMomentProp xStar uStar sys α Φ_x Φ_ω G =
      ((sys.momentPoly α).terms.map fun t ↦ t.detMoment xStar uStar Φ_x Φ_ω G).sum := by
  rfl

private lemma integrable_coupledTrigPolyTerm {Ω : Type*} [MeasurableSpace Ω] {nx nu nw : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin nx)} {W : Ω → EuclideanSpace ℝ (Fin nw)}
    (hXW : X ⟂ᵢ[P] W) (t : CoupledTrigPolyTerm nx nu nw)
    (hX : MemLp X t.stateExp.degree P) (hW : MemLp W t.noiseExp.degree P)
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu)) :
    Integrable (fun ω ↦ t.eval G xStar uStar (X ω) (W ω)) P := by
  have h1 : Integrable (fun ω ↦ t.stateEval G xStar uStar (X ω)) P :=
    ProbabilityTheory.integrable_prod_pow_mul_prod_trig t.stateExp hX
      (t.stateCosFreq G) (t.stateCosPhase G xStar uStar) t.stateCosExp
      (t.stateSinFreq G) (t.stateSinPhase G xStar uStar) t.stateSinExp
  have h2 : Integrable (fun ω ↦ t.noiseEval (W ω)) P :=
    ProbabilityTheory.integrable_prod_pow_mul_prod_trig t.noiseExp hW
      t.noiseCosFreq t.noiseCosPhase t.noiseCosExp
      t.noiseSinFreq t.noiseSinPhase t.noiseSinExp
  have hind : (t.stateEval G xStar uStar ∘ X) ⟂ᵢ[P] (t.noiseEval ∘ W) :=
    hXW.comp (continuous_stateEval t G xStar uStar).measurable (continuous_noiseEval t).measurable
  have hprod : Integrable (fun ω ↦ t.stateEval G xStar uStar (X ω) * t.noiseEval (W ω)) P :=
    hind.integrable_mul h1 h2
  simpa only [CoupledTrigPolyTerm.eval_apply] using hprod.const_mul (t.coeff G xStar uStar)

/-- Exact expectation of a single `CoupledTrigPolyTerm` under independent `X ⟂ᵢ[P] W`. -/
theorem integral_coupledTrigPolyTerm_eq_detMoment {Ω : Type*} [MeasurableSpace Ω] {nx nu nw : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin nx)} {W : Ω → EuclideanSpace ℝ (Fin nw)}
    (hXW : X ⟂ᵢ[P] W) (t : CoupledTrigPolyTerm nx nu nw)
    (hX : MemLp X t.stateExp.degree P) (hW : MemLp W t.noiseExp.degree P)
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu)) :
    ∫ ω, t.eval G xStar uStar (X ω) (W ω) ∂P =
      t.detMoment xStar uStar (charFun (P.map X)) (charFun (P.map W)) G := by
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hWm : AEMeasurable W P := hW.aestronglyMeasurable.aemeasurable
  simp only [CoupledTrigPolyTerm.eval_apply, CoupledTrigPolyTerm.detMoment_def]
  rw [integral_const_mul,
    hXW.integral_fun_comp_mul_comp hXm hWm
      (continuous_stateEval t G xStar uStar).aestronglyMeasurable
      (continuous_noiseEval t).aestronglyMeasurable]
  have hs : ∫ ω, t.stateEval G xStar uStar (X ω) ∂P =
      mvTrigMonomialCharFunEval (charFun (P.map X)) t.stateExp
        (t.stateCosFreq G) (t.stateCosPhase G xStar uStar) t.stateCosExp
        (t.stateSinFreq G) (t.stateSinPhase G xStar uStar) t.stateSinExp := by
    simp only [CoupledTrigPolyTerm.stateEval_apply]
    exact algorithmSketch_mv t.stateExp hX
      (t.stateCosFreq G) (t.stateCosPhase G xStar uStar) t.stateCosExp
      (t.stateSinFreq G) (t.stateSinPhase G xStar uStar) t.stateSinExp
  have hn : ∫ ω, t.noiseEval (W ω) ∂P =
      mvTrigMonomialCharFunEval (charFun (P.map W)) t.noiseExp
        t.noiseCosFreq t.noiseCosPhase t.noiseCosExp
        t.noiseSinFreq t.noiseSinPhase t.noiseSinExp := by
    simp only [CoupledTrigPolyTerm.noiseEval_apply]
    exact algorithmSketch_mv t.noiseExp hW
      t.noiseCosFreq t.noiseCosPhase t.noiseCosExp
      t.noiseSinFreq t.noiseSinPhase t.noiseSinExp
  rw [hs, hn]

private lemma integrable_coupledTrigPoly_list {Ω : Type*} [MeasurableSpace Ω] {nx nu nw : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin nx)} {W : Ω → EuclideanSpace ℝ (Fin nw)}
    (hXW : X ⟂ᵢ[P] W) (ts : List (CoupledTrigPolyTerm nx nu nw))
    (hX : MemLp X ((ts.foldr (fun s acc ↦ max s.stateExp.degree acc) 0 : ℕ) : ℝ≥0∞) P)
    (hW : MemLp W ((ts.foldr (fun s acc ↦ max s.noiseExp.degree acc) 0 : ℕ) : ℝ≥0∞) P)
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu)) :
    Integrable (fun ω ↦ (CoupledTrigPoly.mk ts).eval G xStar uStar (X ω) (W ω)) P := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have hXt : MemLp X t.stateExp.degree P :=
      hX.mono_exponent (Nat.cast_le.mpr (stateExp_degree_le_foldr (List.mem_cons_self ..)))
    have hWt : MemLp W t.noiseExp.degree P :=
      hW.mono_exponent (Nat.cast_le.mpr (noiseExp_degree_le_foldr (List.mem_cons_self ..)))
    have hXts : MemLp X ((ts.foldr (fun s acc ↦ max s.stateExp.degree acc) 0 : ℕ) : ℝ≥0∞) P :=
      hX.mono_exponent (Nat.cast_le.mpr (by simp))
    have hWts : MemLp W ((ts.foldr (fun s acc ↦ max s.noiseExp.degree acc) 0 : ℕ) : ℝ≥0∞) P :=
      hW.mono_exponent (Nat.cast_le.mpr (by simp))
    simp_rw [CoupledTrigPoly.eval_mk_cons]
    exact (integrable_coupledTrigPolyTerm hXW t hXt hWt G xStar uStar).add (ih hXts hWts)

private lemma integrable_coupledTrigPoly {Ω : Type*} [MeasurableSpace Ω] {nx nu nw : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin nx)} {W : Ω → EuclideanSpace ℝ (Fin nw)}
    (hXW : X ⟂ᵢ[P] W) (Q : CoupledTrigPoly nx nu nw)
    (hX : MemLp X Q.maxStateOrder P) (hW : MemLp W Q.maxNoiseOrder P)
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu)) :
    Integrable (fun ω ↦ Q.eval G xStar uStar (X ω) (W ω)) P :=
  integrable_coupledTrigPoly_list hXW Q.terms hX hW G xStar uStar

private lemma integral_coupledTrigPoly_list {Ω : Type*} [MeasurableSpace Ω]
    {nx nu nw : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin nx)} {W : Ω → EuclideanSpace ℝ (Fin nw)}
    (hXW : X ⟂ᵢ[P] W) (ts : List (CoupledTrigPolyTerm nx nu nw))
    (hX : MemLp X ((ts.foldr (fun s acc ↦ max s.stateExp.degree acc) 0 : ℕ) : ℝ≥0∞) P)
    (hW : MemLp W ((ts.foldr (fun s acc ↦ max s.noiseExp.degree acc) 0 : ℕ) : ℝ≥0∞) P)
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu)) :
    ∫ ω, (CoupledTrigPoly.mk ts).eval G xStar uStar (X ω) (W ω) ∂P =
      (ts.map fun t ↦ t.detMoment xStar uStar (charFun (P.map X)) (charFun (P.map W)) G).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have hXt : MemLp X t.stateExp.degree P :=
      hX.mono_exponent (Nat.cast_le.mpr (stateExp_degree_le_foldr (List.mem_cons_self ..)))
    have hWt : MemLp W t.noiseExp.degree P :=
      hW.mono_exponent (Nat.cast_le.mpr (noiseExp_degree_le_foldr (List.mem_cons_self ..)))
    have hXts : MemLp X ((ts.foldr (fun s acc ↦ max s.stateExp.degree acc) 0 : ℕ) : ℝ≥0∞) P :=
      hX.mono_exponent (Nat.cast_le.mpr (by simp))
    have hWts : MemLp W ((ts.foldr (fun s acc ↦ max s.noiseExp.degree acc) 0 : ℕ) : ℝ≥0∞) P :=
      hW.mono_exponent (Nat.cast_le.mpr (by simp))
    simp_rw [CoupledTrigPoly.eval_mk_cons]
    rw [integral_add
      (integrable_coupledTrigPolyTerm hXW t hXt hWt G xStar uStar)
      (integrable_coupledTrigPoly_list hXW ts hXts hWts G xStar uStar),
      integral_coupledTrigPolyTerm_eq_detMoment hXW t hXt hWt G xStar uStar,
      ih hXts hWts, List.map_cons, List.sum_cons]

/-- Exact nonlinear uncertainty propagation theorem (`\eqref{mom_prop}`) for general tube
distributions with finite moments: when `X ⟂ᵢ[P] W` and `closedLoopStep f xStar uStar` is
represented by `sys`, the order-`α` moment of `x(k+1)` equals
`detMomentProp xStar uStar sys α (charFun (P.map X)) (charFun (P.map W)) G`. -/
theorem rawMoment_closedLoop_eq_detMomentProp_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    {nx nu nw : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx)}
    {xStar : EuclideanSpace ℝ (Fin nx)} {uStar : EuclideanSpace ℝ (Fin nu)}
    {sys : CoupledTrigPolySystem nx nu nw}
    (hsys : IsCoupledTrigPolyClosedLoop f xStar uStar sys)
    {X : Ω → EuclideanSpace ℝ (Fin nx)} {W : Ω → EuclideanSpace ℝ (Fin nw)}
    (hXW : X ⟂ᵢ[P] W) (α : Fin nx →₀ ℕ)
    (hX : MemLp X (sys.momentPoly α).maxStateOrder P)
    (hW : MemLp W (sys.momentPoly α).maxNoiseOrder P)
    (G : Matrix (Fin nu) (Fin nx) ℝ) :
    rawMoment P (fun ω ↦ closedLoopStep f xStar uStar G (X ω) (W ω)) α =
      detMomentProp xStar uStar sys α (charFun (P.map X)) (charFun (P.map W)) G := by
  have hpt : ∀ ω : Ω,
      (∏ i : Fin nx, closedLoopStep f xStar uStar G (X ω) (W ω) i ^ α i) =
        (CoupledTrigPoly.mk (sys.momentPoly α).terms).eval G xStar uStar (X ω) (W ω) := by
    intro ω
    simp_rw [hsys G (X ω) (W ω)]
    exact (sys.eval_momentPoly α G xStar uStar (X ω) (W ω)).symm
  rw [rawMoment_apply, detMomentProp_def]
  simp_rw [hpt]
  exact integral_coupledTrigPoly_list hXW (sys.momentPoly α).terms hX hW G xStar uStar

/-- Exact nonlinear uncertainty propagation theorem (`\eqref{mom_prop}`) for the uniform
hypercube tube distribution `P.map X = uniformHypercubeMeasure xStar ε` (`0 < ε`). -/
theorem rawMoment_closedLoop_eq_detMomentProp {Ω : Type*} [MeasurableSpace Ω]
    {nx nu nw : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx)}
    {xStar : EuclideanSpace ℝ (Fin nx)} {uStar : EuclideanSpace ℝ (Fin nu)}
    {sys : CoupledTrigPolySystem nx nu nw}
    (hsys : IsCoupledTrigPolyClosedLoop f xStar uStar sys)
    {X : Ω → EuclideanSpace ℝ (Fin nx)} {W : Ω → EuclideanSpace ℝ (Fin nw)}
    (hXm : AEMeasurable X P) (hXW : X ⟂ᵢ[P] W)
    {ε : ℝ} (hε : 0 < ε) (hXlaw : P.map X = uniformHypercubeMeasure xStar ε)
    (α : Fin nx →₀ ℕ) (hW : MemLp W (sys.momentPoly α).maxNoiseOrder P)
    (G : Matrix (Fin nu) (Fin nx) ℝ) :
    rawMoment P (fun ω ↦ closedLoopStep f xStar uStar G (X ω) (W ω)) α =
      detMomentProp xStar uStar sys α (charFun (P.map X)) (charFun (P.map W)) G :=
  rawMoment_closedLoop_eq_detMomentProp_of_memLp hsys hXW α
    (memLp_of_map_eq_uniformHypercubeMeasure hXm hε hXlaw _) hW G

/-! ### Section 6: Deterministic Optimization `(P2)` and Equivalence with `(P1)` -/

/-- Sufficient disturbance moment order covering all first- and second-order next-state moments
for `sys : CoupledTrigPolySystem nx nu nw`. -/
def covNoiseOrder {nx nu nw : ℕ} (sys : CoupledTrigPolySystem nx nu nw) : ℕ :=
  max
    (Finset.univ.sup fun i : Fin nx ↦ (sys.momentPoly (Finsupp.single i 1)).maxNoiseOrder)
    (Finset.univ.sup fun p : Fin nx × Fin nx ↦
      (sys.momentPoly (Finsupp.single p.1 1 + Finsupp.single p.2 1)).maxNoiseOrder)

private lemma le_covNoiseOrder_single {nx nu nw : ℕ}
    (sys : CoupledTrigPolySystem nx nu nw) (i : Fin nx) :
    (sys.momentPoly (Finsupp.single i 1)).maxNoiseOrder ≤ covNoiseOrder sys :=
  le_trans
    (Finset.le_sup (f := fun k : Fin nx ↦ (sys.momentPoly (Finsupp.single k 1)).maxNoiseOrder)
      (Finset.mem_univ i))
    (le_max_left _ _)

private lemma le_covNoiseOrder_pair {nx nu nw : ℕ}
    (sys : CoupledTrigPolySystem nx nu nw) (i j : Fin nx) :
    (sys.momentPoly (Finsupp.single i 1 + Finsupp.single j 1)).maxNoiseOrder ≤
      covNoiseOrder sys :=
  le_trans
    (Finset.le_sup (f := fun p : Fin nx × Fin nx ↦
      (sys.momentPoly (Finsupp.single p.1 1 + Finsupp.single p.2 1)).maxNoiseOrder)
      (Finset.mem_univ (i, j)))
    (le_max_right _ _)

/-- Deterministic next-state covariance matrix built from the order-`1` and order-`2`
characteristic-function moment functionals `F_{e_i + e_j} - F_{e_i} * F_{e_j}` (`\eqref{P2}`). -/
def detCovMatrix {nx nu nw : ℕ}
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (sys : CoupledTrigPolySystem nx nu nw)
    (Φ_x : EuclideanSpace ℝ (Fin nx) → ℂ)
    (Φ_ω : EuclideanSpace ℝ (Fin nw) → ℂ)
    (G : Matrix (Fin nu) (Fin nx) ℝ) : Matrix (Fin nx) (Fin nx) ℝ :=
  Matrix.of fun i j ↦
    detMomentProp xStar uStar sys (Finsupp.single i 1 + Finsupp.single j 1) Φ_x Φ_ω G -
      detMomentProp xStar uStar sys (Finsupp.single i 1) Φ_x Φ_ω G *
        detMomentProp xStar uStar sys (Finsupp.single j 1) Φ_x Φ_ω G

@[simp]
lemma detCovMatrix_apply {nx nu nw : ℕ}
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (sys : CoupledTrigPolySystem nx nu nw)
    (Φ_x : EuclideanSpace ℝ (Fin nx) → ℂ)
    (Φ_ω : EuclideanSpace ℝ (Fin nw) → ℂ)
    (G : Matrix (Fin nu) (Fin nx) ℝ) (i j : Fin nx) :
    detCovMatrix xStar uStar sys Φ_x Φ_ω G i j =
      detMomentProp xStar uStar sys (Finsupp.single i 1 + Finsupp.single j 1) Φ_x Φ_ω G -
        detMomentProp xStar uStar sys (Finsupp.single i 1) Φ_x Φ_ω G *
          detMomentProp xStar uStar sys (Finsupp.single j 1) Φ_x Φ_ω G := by
  rfl

/-- Deterministic optimization objective `J(C_det(G)) = w₁ * tr(C_det(G)) + w₂ * det(C_det(G))`
in (`\eqref{P2}`). -/
def detObjective {nx nu nw : ℕ} (w₁ w₂ : ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (sys : CoupledTrigPolySystem nx nu nw)
    (Φ_x : EuclideanSpace ℝ (Fin nx) → ℂ)
    (Φ_ω : EuclideanSpace ℝ (Fin nw) → ℂ)
    (G : Matrix (Fin nu) (Fin nx) ℝ) : ℝ :=
  uncertaintyObj w₁ w₂ (detCovMatrix xStar uStar sys Φ_x Φ_ω G)

@[simp]
lemma detObjective_apply {nx nu nw : ℕ} (w₁ w₂ : ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (sys : CoupledTrigPolySystem nx nu nw)
    (Φ_x : EuclideanSpace ℝ (Fin nx) → ℂ)
    (Φ_ω : EuclideanSpace ℝ (Fin nw) → ℂ)
    (G : Matrix (Fin nu) (Fin nx) ℝ) :
    detObjective w₁ w₂ xStar uStar sys Φ_x Φ_ω G =
      uncertaintyObj w₁ w₂ (detCovMatrix xStar uStar sys Φ_x Φ_ω G) := by
  rfl

/-- Probabilistic state-distribution objective `w₁ * tr(Cov(X)) + w₂ * det(Cov(X))`
(`\eqref{P1}`). -/
def probStateUncertaintyObj {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (w₁ w₂ : ℝ) (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin n)) : ℝ :=
  uncertaintyObj w₁ w₂ (stateCovMatrix P X)

@[simp]
lemma probStateUncertaintyObj_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (w₁ w₂ : ℝ) (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin n)) :
    probStateUncertaintyObj w₁ w₂ P X = uncertaintyObj w₁ w₂ (stateCovMatrix P X) := by
  rfl

private lemma aestronglyMeasurable_termEval {Ω : Type*} [MeasurableSpace Ω] {nx nu nw : ℕ}
    {P : Measure Ω} (t : CoupledTrigPolyTerm nx nu nw)
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    {X : Ω → EuclideanSpace ℝ (Fin nx)} {W : Ω → EuclideanSpace ℝ (Fin nw)}
    (hXm : AEMeasurable X P) (hWm : AEMeasurable W P) :
    AEStronglyMeasurable (fun ω ↦ t.eval G xStar uStar (X ω) (W ω)) P := by
  simp_rw [CoupledTrigPolyTerm.eval_apply]
  have h1 : AEStronglyMeasurable (fun ω ↦ t.stateEval G xStar uStar (X ω)) P :=
    (continuous_stateEval t G xStar uStar).aestronglyMeasurable.comp_aemeasurable hXm
  have h2 : AEStronglyMeasurable (fun ω ↦ t.noiseEval (W ω)) P :=
    (continuous_noiseEval t).aestronglyMeasurable.comp_aemeasurable hWm
  exact (h1.mul h2).const_mul (t.coeff G xStar uStar)

private lemma aestronglyMeasurable_coupledTrigPoly_list {Ω : Type*} [MeasurableSpace Ω]
    {nx nu nw : ℕ} {P : Measure Ω} (ts : List (CoupledTrigPolyTerm nx nu nw))
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    {X : Ω → EuclideanSpace ℝ (Fin nx)} {W : Ω → EuclideanSpace ℝ (Fin nw)}
    (hXm : AEMeasurable X P) (hWm : AEMeasurable W P) :
    AEStronglyMeasurable
      (fun ω ↦ (CoupledTrigPoly.mk ts).eval G xStar uStar (X ω) (W ω)) P := by
  induction ts with
  | nil => simp [aestronglyMeasurable_const]
  | cons t ts ih =>
    simp_rw [CoupledTrigPoly.eval_mk_cons]
    exact (aestronglyMeasurable_termEval t G xStar uStar hXm hWm).add ih

private lemma memLp_closedLoop_coord_two {Ω : Type*} [MeasurableSpace Ω] {nx nu nw : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx)}
    {xStar : EuclideanSpace ℝ (Fin nx)} {uStar : EuclideanSpace ℝ (Fin nu)}
    {sys : CoupledTrigPolySystem nx nu nw}
    (hsys : IsCoupledTrigPolyClosedLoop f xStar uStar sys)
    {X : Ω → EuclideanSpace ℝ (Fin nx)} {W : Ω → EuclideanSpace ℝ (Fin nw)}
    (hXm : AEMeasurable X P) (hWm : AEMeasurable W P) (hXW : X ⟂ᵢ[P] W)
    {ε : ℝ} (hε : 0 < ε) (hXlaw : P.map X = uniformHypercubeMeasure xStar ε)
    (hW : MemLp W (covNoiseOrder sys) P)
    (G : Matrix (Fin nu) (Fin nx) ℝ) (i : Fin nx) :
    MemLp (fun ω ↦ closedLoopStep f xStar uStar G (X ω) (W ω) i) 2 P := by
  have hcoord_eq : (fun ω ↦ closedLoopStep f xStar uStar G (X ω) (W ω) i) =
      fun ω ↦ (CoupledTrigPoly.mk (sys i).terms).eval G xStar uStar (X ω) (W ω) := by
    ext ω
    exact hsys G (X ω) (W ω) i
  have haes : AEStronglyMeasurable
      (fun ω ↦ closedLoopStep f xStar uStar G (X ω) (W ω) i) P := by
    rw [hcoord_eq]
    exact aestronglyMeasurable_coupledTrigPoly_list (sys i).terms G xStar uStar hXm hWm
  let Q2 : CoupledTrigPoly nx nu nw :=
    sys.momentPoly (Finsupp.single i 1 + Finsupp.single i 1)
  have hX2 : MemLp X Q2.maxStateOrder P :=
    memLp_of_map_eq_uniformHypercubeMeasure hXm hε hXlaw _
  have hW2 : MemLp W Q2.maxNoiseOrder P :=
    hW.mono_exponent (Nat.cast_le.mpr (le_covNoiseOrder_pair sys i i))
  have hint_prod : Integrable (fun ω ↦ Q2.eval G xStar uStar (X ω) (W ω)) P :=
    integrable_coupledTrigPoly hXW Q2 hX2 hW2 G xStar uStar
  have hsq_eq : (fun ω ↦ closedLoopStep f xStar uStar G (X ω) (W ω) i ^ 2) =
      fun ω ↦ Q2.eval G xStar uStar (X ω) (W ω) := by
    ext ω
    dsimp only [Q2]
    rw [sys.eval_momentPoly, Finset.prod_eq_single i]
    · rw [hsys G (X ω) (W ω) i]
      simp
    · intro j _ hji
      simp [Finsupp.single_eq_of_ne hji]
    · intro hi_mem
      exact False.elim (hi_mem (Finset.mem_univ i))
  rw [memLp_two_iff_integrable_sq haes, hsq_eq]
  exact hint_prod

/-- Exact equality between the closed-loop state covariance matrix and `detCovMatrix`
(`\eqref{P1}`, `\eqref{P2}`). -/
theorem stateCovMatrix_closedLoop_eq_detCovMatrix {Ω : Type*} [MeasurableSpace Ω] {nx nu nw : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx)}
    {xStar : EuclideanSpace ℝ (Fin nx)} {uStar : EuclideanSpace ℝ (Fin nu)}
    {sys : CoupledTrigPolySystem nx nu nw}
    (hsys : IsCoupledTrigPolyClosedLoop f xStar uStar sys)
    {X : Ω → EuclideanSpace ℝ (Fin nx)} {W : Ω → EuclideanSpace ℝ (Fin nw)}
    (hXm : AEMeasurable X P) (hWm : AEMeasurable W P) (hXW : X ⟂ᵢ[P] W)
    {ε : ℝ} (hε : 0 < ε) (hXlaw : P.map X = uniformHypercubeMeasure xStar ε)
    (hW : MemLp W (covNoiseOrder sys) P)
    (G : Matrix (Fin nu) (Fin nx) ℝ) :
    stateCovMatrix P (fun ω ↦ closedLoopStep f xStar uStar G (X ω) (W ω)) =
      detCovMatrix xStar uStar sys (charFun (P.map X)) (charFun (P.map W)) G := by
  have hcoord : ∀ i : Fin nx,
      MemLp (fun ω ↦ closedLoopStep f xStar uStar G (X ω) (W ω) i) 2 P :=
    memLp_closedLoop_coord_two hsys hXm hWm hXW hε hXlaw hW G
  have hYm : AEMeasurable (fun ω ↦ closedLoopStep f xStar uStar G (X ω) (W ω)) P := by
    have heq : (fun ω ↦ closedLoopStep f xStar uStar G (X ω) (W ω)) =
        WithLp.toLp 2 ∘ fun ω i ↦ closedLoopStep f xStar uStar G (X ω) (W ω) i := by
      ext ω i; rfl
    rw [heq]
    refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable ?_
    rw [aemeasurable_pi_iff]
    intro i
    exact (hcoord i).aestronglyMeasurable.aemeasurable
  ext i j
  rw [stateCovMatrix_apply P hYm i j,
    covariance_eq_rawMoment_sub P i j (hcoord i) (hcoord j),
    detCovMatrix_apply,
    rawMoment_closedLoop_eq_detMomentProp hsys hXm hXW hε hXlaw
      (Finsupp.single i 1 + Finsupp.single j 1)
      (hW.mono_exponent (Nat.cast_le.mpr (le_covNoiseOrder_pair sys i j))) G,
    rawMoment_closedLoop_eq_detMomentProp hsys hXm hXW hε hXlaw
      (Finsupp.single i 1)
      (hW.mono_exponent (Nat.cast_le.mpr (le_covNoiseOrder_single sys i))) G,
    rawMoment_closedLoop_eq_detMomentProp hsys hXm hXW hε hXlaw
      (Finsupp.single j 1)
      (hW.mono_exponent (Nat.cast_le.mpr (le_covNoiseOrder_single sys j))) G]

/-- Exact equality of objectives (`\eqref{P1}` ↔ `\eqref{P2}`): for every gain matrix `G`,
the stochastic state uncertainty objective equals `detObjective`. -/
theorem stateUncertaintyObj_eq_detObjective {Ω : Type*} [MeasurableSpace Ω] {nx nu nw : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx)}
    {xStar : EuclideanSpace ℝ (Fin nx)} {uStar : EuclideanSpace ℝ (Fin nu)}
    {sys : CoupledTrigPolySystem nx nu nw}
    (hsys : IsCoupledTrigPolyClosedLoop f xStar uStar sys)
    {X : Ω → EuclideanSpace ℝ (Fin nx)} {W : Ω → EuclideanSpace ℝ (Fin nw)}
    (hXm : AEMeasurable X P) (hWm : AEMeasurable W P) (hXW : X ⟂ᵢ[P] W)
    {ε : ℝ} (hε : 0 < ε) (hXlaw : P.map X = uniformHypercubeMeasure xStar ε)
    (hW : MemLp W (covNoiseOrder sys) P)
    (w₁ w₂ : ℝ) (G : Matrix (Fin nu) (Fin nx) ℝ) :
    probStateUncertaintyObj w₁ w₂ P (fun ω ↦ closedLoopStep f xStar uStar G (X ω) (W ω)) =
      detObjective w₁ w₂ xStar uStar sys (charFun (P.map X)) (charFun (P.map W)) G := by
  rw [probStateUncertaintyObj_apply, detObjective_apply,
    stateCovMatrix_closedLoop_eq_detCovMatrix hsys hXm hWm hXW hε hXlaw hW G]

/-- Equivalence of optimal controller sets between (`\eqref{P1}`) and (`\eqref{P2}`): a gain
matrix `G*` minimizes the stochastic uncertainty objective over `{G | GainInBox a b G}` if and
only if `G*` minimizes the deterministic objective `detObjective` over `{G | GainInBox a b G}`. -/
theorem isMinOn_P1_iff_isMinOn_P2 {Ω : Type*} [MeasurableSpace Ω] {nx nu nw : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx)}
    {xStar : EuclideanSpace ℝ (Fin nx)} {uStar : EuclideanSpace ℝ (Fin nu)}
    {sys : CoupledTrigPolySystem nx nu nw}
    (hsys : IsCoupledTrigPolyClosedLoop f xStar uStar sys)
    {X : Ω → EuclideanSpace ℝ (Fin nx)} {W : Ω → EuclideanSpace ℝ (Fin nw)}
    (hXm : AEMeasurable X P) (hWm : AEMeasurable W P) (hXW : X ⟂ᵢ[P] W)
    {ε : ℝ} (hε : 0 < ε) (hXlaw : P.map X = uniformHypercubeMeasure xStar ε)
    (hW : MemLp W (covNoiseOrder sys) P)
    (w₁ w₂ : ℝ) (a b GStar : Matrix (Fin nu) (Fin nx) ℝ) :
    IsMinOn
        (fun G ↦ probStateUncertaintyObj w₁ w₂ P
          (fun ω ↦ closedLoopStep f xStar uStar G (X ω) (W ω)))
        {G | GainInBox a b G} GStar ↔
      IsMinOn
        (detObjective w₁ w₂ xStar uStar sys (charFun (P.map X)) (charFun (P.map W)))
        {G | GainInBox a b G} GStar := by
  have heq : (fun G ↦ probStateUncertaintyObj w₁ w₂ P
      (fun ω ↦ closedLoopStep f xStar uStar G (X ω) (W ω))) =
      detObjective w₁ w₂ xStar uStar sys (charFun (P.map X)) (charFun (P.map W)) := by
    ext G
    exact stateUncertaintyObj_eq_detObjective hsys hXm hWm hXW hε hXlaw hW w₁ w₂ G
  rw [heq]

/-- Compactness of the box gain constraint set `{G | GainInBox a b G}` (`\eqref{Con2}`). -/
theorem isCompact_gainBox {nx nu : ℕ} (a b : Matrix (Fin nu) (Fin nx) ℝ) :
    IsCompact {G : Matrix (Fin nu) (Fin nx) ℝ | GainInBox a b G} := by
  have heq : {G : Matrix (Fin nu) (Fin nx) ℝ | GainInBox a b G} =
      Set.pi Set.univ fun i : Fin nu ↦
        Set.pi Set.univ fun j : Fin nx ↦ Set.Icc (a i j) (b i j) := by
    ext G
    constructor
    · intro h i _ j _
      exact (gainInBox_iff.mp h) i j
    · intro h
      exact gainInBox_iff.mpr fun i j ↦ h i (Set.mem_univ i) j (Set.mem_univ j)
  rw [heq]
  exact isCompact_univ_pi fun i ↦ isCompact_univ_pi fun j ↦ isCompact_Icc

/-- Existence of an optimal feedback gain matrix `G*` solving the deterministic optimization
problem (`\eqref{P2}`) over a nonempty compact box `{G | GainInBox a b G}` whenever `detObjective`
is continuous on the box. -/
theorem exists_optimal_gain_P2 {nx nu nw : ℕ} (w₁ w₂ : ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (sys : CoupledTrigPolySystem nx nu nw)
    (Φ_x : EuclideanSpace ℝ (Fin nx) → ℂ)
    (Φ_ω : EuclideanSpace ℝ (Fin nw) → ℂ)
    {a b : Matrix (Fin nu) (Fin nx) ℝ} (hab : ∀ i j, a i j ≤ b i j)
    (hcont : ContinuousOn (detObjective w₁ w₂ xStar uStar sys Φ_x Φ_ω)
      {G | GainInBox a b G}) :
    ∃ GStar : Matrix (Fin nu) (Fin nx) ℝ,
      GainInBox a b GStar ∧
        IsMinOn (detObjective w₁ w₂ xStar uStar sys Φ_x Φ_ω)
          {G | GainInBox a b G} GStar := by
  have hne : {G : Matrix (Fin nu) (Fin nx) ℝ | GainInBox a b G}.Nonempty :=
    ⟨a, gainInBox_iff.mpr fun i j ↦ ⟨le_rfl, hab i j⟩⟩
  exact (isCompact_gainBox a b).exists_isMinOn hne hcont

/-- Existence of an optimal feedback gain matrix `G*` simultaneously solving (`\eqref{P1}`) and
(`\eqref{P2}`) over `{G | GainInBox a b G}`. -/
theorem exists_optimal_gain_P1 {Ω : Type*} [MeasurableSpace Ω] {nx nu nw : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx)}
    {xStar : EuclideanSpace ℝ (Fin nx)} {uStar : EuclideanSpace ℝ (Fin nu)}
    {sys : CoupledTrigPolySystem nx nu nw}
    (hsys : IsCoupledTrigPolyClosedLoop f xStar uStar sys)
    {X : Ω → EuclideanSpace ℝ (Fin nx)} {W : Ω → EuclideanSpace ℝ (Fin nw)}
    (hXm : AEMeasurable X P) (hWm : AEMeasurable W P) (hXW : X ⟂ᵢ[P] W)
    {ε : ℝ} (hε : 0 < ε) (hXlaw : P.map X = uniformHypercubeMeasure xStar ε)
    (hW : MemLp W (covNoiseOrder sys) P)
    (w₁ w₂ : ℝ) {a b : Matrix (Fin nu) (Fin nx) ℝ} (hab : ∀ i j, a i j ≤ b i j)
    (hcont : ContinuousOn
      (detObjective w₁ w₂ xStar uStar sys (charFun (P.map X)) (charFun (P.map W)))
      {G | GainInBox a b G}) :
    ∃ GStar : Matrix (Fin nu) (Fin nx) ℝ,
      GainInBox a b GStar ∧
        IsMinOn
          (fun G ↦ probStateUncertaintyObj w₁ w₂ P
            (fun ω ↦ closedLoopStep f xStar uStar G (X ω) (W ω)))
          {G | GainInBox a b G} GStar := by
  rcases exists_optimal_gain_P2 w₁ w₂ xStar uStar sys
      (charFun (P.map X)) (charFun (P.map W)) hab hcont with ⟨GStar, hbox, hmin⟩
  exact ⟨GStar, hbox,
    (isMinOn_P1_iff_isMinOn_P2 hsys hXm hWm hXW hε hXlaw hW w₁ w₂ a b GStar).mpr hmin⟩

end Papers.arxiv_2303_01628
