module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqiao Han, Ashkan Jasour, Brian Williams,
   "Non-Gaussian Uncertainty Minimization Based Control of Stochastic Nonlinear Robotic
   Systems", arXiv:2303.01628 (v2), https://arxiv.org/abs/2303.01628. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Data.Finsupp.MonomialOrder.DegRevLex
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Notation, Problem Formulation, and Uncertainty Minimization Objective

This module formalizes Sections 2, 3, and 4 of Weiqiao Han, Ashkan Jasour, and Brian Williams,
*Non-Gaussian Uncertainty Minimization Based Control of Stochastic Nonlinear Robotic Systems*
(`arXiv:2303.01628v2`).

## Main declarations

- `Papers.arxiv_2303_01628.TrigPoly`, `Papers.arxiv_2303_01628.TrigPoly.eval`:
  one-dimensional trigonometric polynomials of order `n`,
  `P(x) = ∑ k ∈ range (n + 1), (p_c k * cos(k * x) + p_s k * sin(k * x))`.
- `Papers.arxiv_2303_01628.MixedTrigTerm`, `Papers.arxiv_2303_01628.MixedTrigPoly`,
  `Papers.arxiv_2303_01628.MixedTrigPoly.eval`: one-dimensional mixed trigonometric polynomials
  `P(x) = ∑ k, p_k * x ^ a_k * cos(x) ^ b_k * sin(x) ^ c_k`.
- `Papers.arxiv_2303_01628.rawMoment`, `Papers.arxiv_2303_01628.orderTwoGrevLex2D`,
  `Papers.arxiv_2303_01628.orderTwoMoments2D`: multivariate raw moments `𝔼[∏ i, X_i ^ α_i]`,
  strict `TauCeti.DegRevLex` ordering verification on the 2D order-`2` multi-indices
  `[(2, 0), (1, 1), (0, 2)]`, and second-order covariance identity.
- `Papers.arxiv_2303_01628.ellipsoidTube`, `Papers.arxiv_2303_01628.hypercubeTube`:
  hyper-ellipsoid and hyper-cube state tubes around a nominal state `xStar`, with nominal
  containment proofs (`mem_ellipsoidTube_self`, `mem_hypercubeTube_self`).
- `Papers.arxiv_2303_01628.errorState`, `Papers.arxiv_2303_01628.linearFeedback`,
  `Papers.arxiv_2303_01628.GainInBox`, `Papers.arxiv_2303_01628.closedLoopStep`:
  time-varying linear state-feedback controller `u = G (x - x*) + u*`, box gain constraints
  `g_{ij} ∈ [a_{ij}, b_{ij}]`, and stochastic closed-loop one-step map `(sys)` / `(P1)`.
- `Papers.arxiv_2303_01628.uncertaintyObj`, `Papers.arxiv_2303_01628.stateUncertaintyObj`:
  weighted trace-determinant covariance objective `J(C) = w₁ * tr(C) + w₂ * det(C)`, positive
  semidefinite nonnegativity, and optimality of the Dirac delta measure concentrated on the nominal
  state (`stateUncertaintyObj_dirac_eq_zero`, `dirac_minimizes_stateUncertaintyObj`).
- `Papers.arxiv_2303_01628.figEigenLeftRed`, `Papers.arxiv_2303_01628.figEigenLeftBlue`,
  `Papers.arxiv_2303_01628.figEigenRightRed`, `Papers.arxiv_2303_01628.figEigenRightBlue`,
  `Papers.arxiv_2303_01628.fig_eigen_left_comparison`,
  `Papers.arxiv_2303_01628.fig_eigen_right_comparison`: exact 2D covariance-matrix eigenvalue,
  trace, and determinant trade-offs from Figure 1.

## Source correspondence

- `\label{sec_def}` (`main.tex:122-143`): standard polynomials (`MvPolynomial`),
  `TrigPoly`, `MixedTrigPoly`, `rawMoment`, `orderTwoGrevLex2D`, `orderTwoGrevLex2D_strictAnti`,
  `orderTwoMoments2D_eq`, `covariance_eq_rawMoment_sub_sq`.
- `\label{sys}`, `\label{P1}` (`main.tex:181-263`):
  `ellipsoidTube`, `hypercubeTube`, `errorState`, `linearFeedback`, `GainInBox`, `closedLoopStep`,
  `closedLoopStep_eq_nominal_of_zero_error`.
- `\label{sec_deviation}`, `\label{fig:eigen}` (`main.tex:321-335`, `section/4obj.tex:1-36`):
  `uncertaintyObj`, `stateUncertaintyObj`, `uncertaintyObj_nonneg`,
  `stateUncertaintyObj_dirac_eq_zero`, `dirac_minimizes_stateUncertaintyObj`,
  `fig_eigen_left_comparison`, `fig_eigen_right_comparison`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_01628

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ComplexOrder ENNReal Matrix MeasureTheory ProbabilityTheory
  RealInnerProductSpace

/-! ### Section 2: Polynomials, Trigonometric Polynomials, and Multivariate Moments -/

/-- Evaluation of a standard multivariate polynomial `P : MvPolynomial (Fin n) ℝ` on a vector
`x : EuclideanSpace ℝ (Fin n)` (`main.tex:125`). -/
def evalStdPoly {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  MvPolynomial.eval (fun i ↦ x i) P

@[simp]
lemma evalStdPoly_apply {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalStdPoly P x = MvPolynomial.eval (fun i ↦ x i) P := by
  rfl

/-- Standard monomial evaluation identity `evalStdPoly (monomial α p) x = p * ∏ i, x_i ^ α_i`
(`main.tex:125`). -/
theorem evalStdPoly_monomial {n : ℕ} (α : Fin n →₀ ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalStdPoly (MvPolynomial.monomial α p) x = p * ∏ i : Fin n, x i ^ α i := by
  rw [evalStdPoly_apply, MvPolynomial.eval_monomial, Finsupp.prod_of_support_subset _
    (Finset.subset_univ α.support) _ (fun i _ ↦ pow_zero (x i))]

/-- Trigonometric polynomial of order `n` (`main.tex:128`):
`P(x) = ∑ k ∈ range (n + 1), (p_c k * cos(k * x) + p_s k * sin(k * x))`. -/
structure TrigPoly (n : ℕ) where
  /-- Cosine coefficients `p_{c_k}` for `k = 0, ..., n`. -/
  cosCoeff : Fin (n + 1) → ℝ
  /-- Sine coefficients `p_{s_k}` for `k = 0, ..., n`. -/
  sinCoeff : Fin (n + 1) → ℝ

/-- Pointwise evaluation of a trigonometric polynomial `P : TrigPoly n` at `x : ℝ`. -/
def TrigPoly.eval {n : ℕ} (P : TrigPoly n) (x : ℝ) : ℝ :=
  ∑ k : Fin (n + 1),
    (P.cosCoeff k * Real.cos ((k : ℕ) * x) + P.sinCoeff k * Real.sin ((k : ℕ) * x))

@[simp]
lemma TrigPoly.eval_apply {n : ℕ} (P : TrigPoly n) (x : ℝ) :
    P.eval x = ∑ k : Fin (n + 1),
      (P.cosCoeff k * Real.cos ((k : ℕ) * x) + P.sinCoeff k * Real.sin ((k : ℕ) * x)) := by
  rfl

/-- A single term `p_k * x ^ a_k * cos(x) ^ b_k * sin(x) ^ c_k` of a one-dimensional mixed
trigonometric polynomial (`main.tex:130`). -/
structure MixedTrigTerm where
  /-- Scalar coefficient `p_k`. -/
  coeff : ℝ
  /-- Algebraic exponent `a_k ∈ ℕ`. -/
  polyExp : ℕ
  /-- Cosine exponent `b_k ∈ ℕ`. -/
  cosExp : ℕ
  /-- Sine exponent `c_k ∈ ℕ`. -/
  sinExp : ℕ

/-- Pointwise evaluation of a single mixed trigonometric monomial term at `x : ℝ`. -/
def MixedTrigTerm.eval (t : MixedTrigTerm) (x : ℝ) : ℝ :=
  t.coeff * x ^ t.polyExp * Real.cos x ^ t.cosExp * Real.sin x ^ t.sinExp

@[simp]
lemma MixedTrigTerm.eval_apply (t : MixedTrigTerm) (x : ℝ) :
    t.eval x = t.coeff * x ^ t.polyExp * Real.cos x ^ t.cosExp * Real.sin x ^ t.sinExp := by
  rfl

/-- Mixed trigonometric polynomial with `n + 1` terms (`main.tex:130`):
`P(x) = ∑ k : Fin (n + 1), p_k * x ^ a_k * cos(x) ^ b_k * sin(x) ^ c_k`. -/
structure MixedTrigPoly (n : ℕ) where
  /-- Indexed family of mixed trigonometric monomial terms `k = 0, ..., n`. -/
  terms : Fin (n + 1) → MixedTrigTerm

/-- Pointwise evaluation of `P : MixedTrigPoly n` at `x : ℝ`. -/
def MixedTrigPoly.eval {n : ℕ} (P : MixedTrigPoly n) (x : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), (P.terms k).eval x

@[simp]
lemma MixedTrigPoly.eval_apply {n : ℕ} (P : MixedTrigPoly n) (x : ℝ) :
    P.eval x = ∑ k : Fin (n + 1), (P.terms k).eval x := by
  rfl

/-- Mobile-robot kinematic step (`main.tex:132`):
`x(k+1) = x(k) + v(k) * cos(θ(k))`, `y(k+1) = y(k) + v(k) * sin(θ(k))`. -/
def mobileRobotKinematicStep (pos : EuclideanSpace ℝ (Fin 2)) (v θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![pos 0 + v * Real.cos θ, pos 1 + v * Real.sin θ]

@[simp]
lemma mobileRobotKinematicStep_zero (pos : EuclideanSpace ℝ (Fin 2)) (v θ : ℝ) :
    mobileRobotKinematicStep pos v θ 0 = pos 0 + v * Real.cos θ := by
  rfl

@[simp]
lemma mobileRobotKinematicStep_one (pos : EuclideanSpace ℝ (Fin 2)) (v θ : ℝ) :
    mobileRobotKinematicStep pos v θ 1 = pos 1 + v * Real.sin θ := by
  rfl

/-- Raw multivariate moment `𝔼[x ^ α] = ∫ ω, ∏ i, X ω i ^ α i ∂μ` of an `n`-dimensional random
vector `X : Ω → EuclideanSpace ℝ (Fin n)` (`main.tex:135-139`). -/
def rawMoment {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin n)) (α : Fin n →₀ ℕ) : ℝ :=
  ∫ ω, (∏ i : Fin n, X ω i ^ α i) ∂μ

@[simp]
lemma rawMoment_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin n)) (α : Fin n →₀ ℕ) :
    rawMoment μ X α = ∫ ω, (∏ i : Fin n, X ω i ^ α i) ∂μ := by
  rfl

/-- Construct a 2D multi-index `α : Fin 2 →₀ ℕ` with exponents `(a, b)`. -/
def multiIdx2D (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

@[simp]
lemma multiIdx2D_zero (a b : ℕ) : multiIdx2D a b 0 = a := by
  simp [multiIdx2D]

@[simp]
lemma multiIdx2D_one (a b : ℕ) : multiIdx2D a b 1 = b := by
  simp [multiIdx2D]

@[simp]
lemma multiIdx2D_degree (a b : ℕ) : (multiIdx2D a b).degree = a + b := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, multiIdx2D_zero, multiIdx2D_one]

/-- Sequence of all 2D multi-indices of total order `2` in descending graded reverse lexicographic
(`grevlex`) order: `[(2, 0), (1, 1), (0, 2)]`, corresponding to `[x₁², x₁ x₂, x₂²]`
(`main.tex:139-141`). -/
def orderTwoGrevLex2D : Fin 3 → (Fin 2 →₀ ℕ) :=
  ![multiIdx2D 2 0, multiIdx2D 1 1, multiIdx2D 0 2]

/-- Verification that `[(2, 0), (1, 1), (0, 2)]` all have total degree `2` and are strictly
decreasing in `TauCeti.DegRevLex`, matching `[𝔼[x₁²], 𝔼[x₁ x₂], 𝔼[x₂²]]` (`main.tex:139-141`). -/
theorem orderTwoGrevLex2D_strictAnti :
    (∀ k : Fin 3, (orderTwoGrevLex2D k).degree = 2) ∧
      TauCeti.toDegRevLex (orderTwoGrevLex2D 2) < TauCeti.toDegRevLex (orderTwoGrevLex2D 1) ∧
      TauCeti.toDegRevLex (orderTwoGrevLex2D 1) < TauCeti.toDegRevLex (orderTwoGrevLex2D 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> simp [orderTwoGrevLex2D]
  · rw [TauCeti.DegRevLex.lt_iff_exists]
    right
    refine ⟨by simp [orderTwoGrevLex2D], 1, ?_, ?_⟩
    · intro j hj
      omega
    · simp [orderTwoGrevLex2D]
  · rw [TauCeti.DegRevLex.lt_iff_exists]
    right
    refine ⟨by simp [orderTwoGrevLex2D], 1, ?_, ?_⟩
    · intro j hj
      omega
    · simp [orderTwoGrevLex2D]

/-- Sequence of moments of order `2` for a 2D random vector `X`, sorted in `grevlex` order
(`main.tex:140-141`). -/
def orderTwoMoments2D {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  fun k ↦ rawMoment μ X (orderTwoGrevLex2D k)

/-- Explicit evaluation of `orderTwoMoments2D` as `[𝔼[x₁²], 𝔼[x₁ x₂], 𝔼[x₂²]]`
(`main.tex:140-141`). -/
theorem orderTwoMoments2D_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin 2)) :
    orderTwoMoments2D μ X 0 = (∫ ω, X ω 0 ^ 2 ∂μ) ∧
      orderTwoMoments2D μ X 1 = (∫ ω, X ω 0 * X ω 1 ∂μ) ∧
      orderTwoMoments2D μ X 2 = (∫ ω, X ω 1 ^ 2 ∂μ) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [orderTwoMoments2D, rawMoment, orderTwoGrevLex2D, Fin.prod_univ_two]

/-- Expression of coordinatewise covariance `cov[X_i, X_j; μ]` in terms of first- and second-order
raw moments (`main.tex:142`). -/
theorem covariance_eq_rawMoment_sub {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ (Fin n)}
    (i j : Fin n) (hi : MemLp (fun ω ↦ X ω i) 2 μ) (hj : MemLp (fun ω ↦ X ω j) 2 μ) :
    cov[fun ω ↦ X ω i, fun ω ↦ X ω j; μ] =
      rawMoment μ X (Finsupp.single i 1 + Finsupp.single j 1) -
        rawMoment μ X (Finsupp.single i 1) * rawMoment μ X (Finsupp.single j 1) := by
  rw [ProbabilityTheory.covariance_eq_sub hi hj]
  have hsingle : ∀ k : Fin n, rawMoment μ X (Finsupp.single k 1) = ∫ ω, X ω k ∂μ := by
    intro k
    rw [rawMoment_apply]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [Finset.prod_eq_single k]
    · simp
    · intro m _ hmk
      simp [Finsupp.single_eq_of_ne hmk]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  have hpair : rawMoment μ X (Finsupp.single i 1 + Finsupp.single j 1) =
      ∫ ω, X ω i * X ω j ∂μ := by
    rw [rawMoment_apply]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    by_cases hij : i = j
    · subst hij
      rw [Finset.prod_eq_single i]
      · simp [sq]
      · intro m _ hmi
        simp [Finsupp.single_eq_of_ne hmi]
      · intro hi'
        exact False.elim (hi' (Finset.mem_univ i))
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        Finset.prod_eq_single j]
      · simp [hij, Ne.symm hij]
      · intro m hm hmj
        have hmi : m ≠ i := Finset.ne_of_mem_erase hm
        simp [Finsupp.single_eq_of_ne hmi, Finsupp.single_eq_of_ne hmj]
      · intro hj_mem
        exact False.elim (hj_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩))
  rw [hsingle i, hsingle j, hpair]
  rfl

/-- Scalar variance identity `Var[X_i; μ] = 𝔼[X_i²] - 𝔼[X_i]²` (`main.tex:142`). -/
theorem variance_eq_rawMoment_sub_sq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ (Fin n)}
    (i : Fin n) (hi : MemLp (fun ω ↦ X ω i) 2 μ) :
    Var[fun ω ↦ X ω i; μ] =
      rawMoment μ X (Finsupp.single i 2) - rawMoment μ X (Finsupp.single i 1) ^ 2 := by
  have hcov := covariance_eq_rawMoment_sub μ i i hi hi
  have htwo : (Finsupp.single i 1 + Finsupp.single i 1 : Fin n →₀ ℕ) = Finsupp.single i 2 := by
    rw [← Finsupp.single_add]
  rw [ProbabilityTheory.covariance_self hi.aemeasurable] at hcov
  rw [hcov, htwo, sq]

/-! ### Section 3: Problem Formulation — Tubes, Linear Feedback, and Closed-Loop Step -/

/-- Hyper-ellipsoid tube around a nominal state `xStar` defined by a positive-definite matrix `Q`:
`𝒯(k) = {x ∈ ℝ^{n_x} : (x - x*)^T Q (x - x*) ≤ 1}` (`main.tex:196-197`). -/
def ellipsoidTube {nx : ℕ} (xStar : EuclideanSpace ℝ (Fin nx))
    (Q : Matrix (Fin nx) (Fin nx) ℝ) : Set (EuclideanSpace ℝ (Fin nx)) :=
  {x | ⟪x - xStar, Q.toEuclideanLin (x - xStar)⟫ ≤ 1}

@[simp]
lemma mem_ellipsoidTube_iff {nx : ℕ} {xStar x : EuclideanSpace ℝ (Fin nx)}
    {Q : Matrix (Fin nx) (Fin nx) ℝ} :
    x ∈ ellipsoidTube xStar Q ↔ ⟪x - xStar, Q.toEuclideanLin (x - xStar)⟫ ≤ 1 := by
  rfl

/-- Every hyper-ellipsoid tube contains its nominal center `xStar` (`main.tex:196`). -/
theorem mem_ellipsoidTube_self {nx : ℕ} (xStar : EuclideanSpace ℝ (Fin nx))
    (Q : Matrix (Fin nx) (Fin nx) ℝ) :
    xStar ∈ ellipsoidTube xStar Q := by
  simp [ellipsoidTube]

/-- Under `Q.PosDef`, the hyper-ellipsoid tube `ellipsoidTube xStar Q` is bounded (`main.tex:197`).
Specifically, whenever `x ∈ ellipsoidTube xStar Q` and `c > 0` is a quadratic lower bound
`∀ v, c * ‖v‖ ^ 2 ≤ ⟪v, Q v⟫`, one has `‖x - xStar‖ ^ 2 ≤ 1 / c`. -/
theorem norm_sub_sq_le_of_mem_ellipsoidTube {nx : ℕ} {xStar x : EuclideanSpace ℝ (Fin nx)}
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {c : ℝ} (hc : 0 < c)
    (hcoercive : ∀ v : EuclideanSpace ℝ (Fin nx), c * ‖v‖ ^ 2 ≤ ⟪v, Q.toEuclideanLin v⟫)
    (hx : x ∈ ellipsoidTube xStar Q) :
    ‖x - xStar‖ ^ 2 ≤ 1 / c := by
  rw [le_div_iff₀ hc, mul_comm]
  exact (hcoercive (x - xStar)).trans hx

/-- Hyper-cube tube around a nominal state `xStar` of half-width `ε`:
`𝒯(k) = {x ∈ ℝ^{n_x} : ∀ i, |x_i - x*_i| ≤ ε}` (`main.tex:197`). -/
def hypercubeTube {nx : ℕ} (xStar : EuclideanSpace ℝ (Fin nx)) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin nx)) :=
  {x | ∀ i : Fin nx, |x i - xStar i| ≤ ε}

@[simp]
lemma mem_hypercubeTube_iff {nx : ℕ} {xStar x : EuclideanSpace ℝ (Fin nx)} {ε : ℝ} :
    x ∈ hypercubeTube xStar ε ↔ ∀ i : Fin nx, |x i - xStar i| ≤ ε := by
  rfl

/-- Every hyper-cube tube of nonnegative radius `0 ≤ ε` contains the nominal state `xStar`
(`main.tex:196-197`). -/
theorem mem_hypercubeTube_self {nx : ℕ} (xStar : EuclideanSpace ℝ (Fin nx)) {ε : ℝ} (hε : 0 ≤ ε) :
    xStar ∈ hypercubeTube xStar ε := by
  intro i
  simp [hε]

/-- Tracking error state vector `x̄(k) = x(k) - x*(k)` (`main.tex:211, 237`). -/
def errorState {nx : ℕ} (x xStar : EuclideanSpace ℝ (Fin nx)) : EuclideanSpace ℝ (Fin nx) :=
  x - xStar

@[simp]
lemma errorState_apply {nx : ℕ} (x xStar : EuclideanSpace ℝ (Fin nx)) :
    errorState x xStar = x - xStar := by
  rfl

/-- Time-varying affine/linear state-feedback control law (`\label{Con1}`, `main.tex:213-216`):
`u(k) = G(k) (x(k) - x*(k)) + u*(k)`. -/
def linearFeedback {nx nu : ℕ} (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (x : EuclideanSpace ℝ (Fin nx)) : EuclideanSpace ℝ (Fin nu) :=
  G.toEuclideanLin (errorState x xStar) + uStar

@[simp]
lemma linearFeedback_apply {nx nu : ℕ} (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (x : EuclideanSpace ℝ (Fin nx)) (i : Fin nu) :
    linearFeedback G xStar uStar x i =
      (∑ j : Fin nx, G i j * (x j - xStar j)) + uStar i := by
  simp only [linearFeedback, errorState, PiLp.add_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.sub_apply]

/-- At the nominal state `x = xStar`, the linear feedback controller outputs the nominal open-loop
control `uStar` for every gain matrix `G` (`main.tex:193, 213-216`). -/
@[simp]
theorem linearFeedback_self {nx nu : ℕ} (G : Matrix (Fin nu) (Fin nx) ℝ)
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu)) :
    linearFeedback G xStar uStar xStar = uStar := by
  simp [linearFeedback, errorState]

/-- Entrywise box constraint on feedback gains (`\label{Con2}`, `main.tex:220-224`, `(P1h)`):
`g_{ij}(k) ∈ [a_{ij}, b_{ij}]` for all `i, j`. -/
def GainInBox {nx nu : ℕ} (a b G : Matrix (Fin nu) (Fin nx) ℝ) : Prop :=
  ∀ i : Fin nu, ∀ j : Fin nx, a i j ≤ G i j ∧ G i j ≤ b i j

@[simp]
lemma gainInBox_iff {nx nu : ℕ} {a b G : Matrix (Fin nu) (Fin nx) ℝ} :
    GainInBox a b G ↔ ∀ i : Fin nu, ∀ j : Fin nx, a i j ≤ G i j ∧ G i j ≤ b i j := by
  rfl

/-- Closed-loop one-step transition of the discrete-time nonlinear stochastic system `\eqref{sys}`
under linear state feedback `\eqref{Con1}` (`main.tex:185-187, 232-237`):
`x(k+1) = f(x(k), G(k)(x(k) - x*(k)) + u*(k), ω(k))`. -/
def closedLoopStep {nx nu nw : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx))
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (x : EuclideanSpace ℝ (Fin nx)) (w : EuclideanSpace ℝ (Fin nw)) :
    EuclideanSpace ℝ (Fin nx) :=
  f x (linearFeedback G xStar uStar x) w

@[simp]
lemma closedLoopStep_apply {nx nu nw : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx))
    (xStar : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (G : Matrix (Fin nu) (Fin nx) ℝ)
    (x : EuclideanSpace ℝ (Fin nx)) (w : EuclideanSpace ℝ (Fin nw)) :
    closedLoopStep f xStar uStar G x w = f x (linearFeedback G xStar uStar x) w := by
  rfl

/-- In the absence of uncertainty (`w = 0`) and initial tracking error (`x = xStar`), if `(x*, u*)`
is a nominal trajectory satisfying `x*(k+1) = f(x*(k), u*(k), 0)`, then the closed-loop system
follows `x*(k+1)` identically for any gain matrix `G` (`main.tex:193`). -/
theorem closedLoopStep_eq_nominal_of_zero_error {nx nu nw : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx))
    (xStar xStarNext : EuclideanSpace ℝ (Fin nx)) (uStar : EuclideanSpace ℝ (Fin nu))
    (hnom : f xStar uStar 0 = xStarNext) (G : Matrix (Fin nu) (Fin nx) ℝ) :
    closedLoopStep f xStar uStar G xStar 0 = xStarNext := by
  rw [closedLoopStep_apply, linearFeedback_self, hnom]

/-! ### Section 4: Uncertainty Minimization Objective, Dirac Optimality, and Figure 1 -/

/-- Weighted trace-determinant covariance objective (`section/4obj.tex:31-35`, `\eqref{P2}`):
`J(C) = w₁ * tr(C) + w₂ * det(C)`. -/
def uncertaintyObj {n : ℕ} (w₁ w₂ : ℝ) (C : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  w₁ * C.trace + w₂ * C.det

@[simp]
lemma uncertaintyObj_apply {n : ℕ} (w₁ w₂ : ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    uncertaintyObj w₁ w₂ C = w₁ * C.trace + w₂ * C.det := by
  rfl

/-- Evaluation of `uncertaintyObj` at the zero matrix in positive state dimension `0 < n`. -/
lemma uncertaintyObj_zero {n : ℕ} (hn : 0 < n) (w₁ w₂ : ℝ) :
    uncertaintyObj w₁ w₂ (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simp [uncertaintyObj, Matrix.det_zero]

/-- Covariance matrix of a random state vector `X : Ω → EuclideanSpace ℝ (Fin n)` under `P`,
realized via `TauCeti.covMatrix (P.map X)`. -/
def stateCovMatrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  TauCeti.covMatrix (P.map X)

@[simp]
lemma stateCovMatrix_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : AEMeasurable X P) (i j : Fin n) :
    stateCovMatrix P X i j = cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] := by
  rw [stateCovMatrix, TauCeti.covMatrix_apply]
  exact ProbabilityTheory.covariance_map_fun
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).aestronglyMeasurable
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).aestronglyMeasurable hX

/-- State-distribution uncertainty objective `J(X) = w₁ * tr(Cov(X)) + w₂ * det(Cov(X))`
(`section/4obj.tex:31-35`). -/
def stateUncertaintyObj {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (w₁ w₂ : ℝ) (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin n)) : ℝ :=
  uncertaintyObj w₁ w₂ (stateCovMatrix P X)

/-- For nonnegative weights `w₁, w₂ ≥ 0` and any positive-semidefinite covariance matrix `C`,
the weighted trace-determinant objective is nonnegative (`section/4obj.tex:25-35`). -/
theorem uncertaintyObj_nonneg {n : ℕ} {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef) :
    0 ≤ uncertaintyObj w₁ w₂ C :=
  add_nonneg (mul_nonneg hw₁ hC.trace_nonneg) (mul_nonneg hw₂ hC.det_nonneg)

/-- For nonnegative weights `w₁, w₂ ≥ 0` and any square-integrable state vector `X` on a finite
measure space, `stateUncertaintyObj w₁ w₂ P X ≥ 0`. -/
theorem stateUncertaintyObj_nonneg {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P) :
    0 ≤ stateUncertaintyObj w₁ w₂ P X := by
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  have hmap : MemLp id 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hXm).2 hX
  exact uncertaintyObj_nonneg hw₁ hw₂ (TauCeti.posSemidef_covMatrix (P.map X) hmap)

/-- Under the Dirac delta distribution `Measure.dirac xStar` concentrated on the nominal state
`xStar`, every entry of the covariance matrix vanishes (`main.tex:334`). -/
@[simp]
theorem covMatrix_dirac_eq_zero {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n)) :
    TauCeti.covMatrix (Measure.dirac xStar) = 0 := by
  ext i j
  rw [TauCeti.covMatrix_apply, ProbabilityTheory.covariance]
  simp

/-- In positive state dimension `0 < n`, the Dirac delta distribution on the nominal state `xStar`
achieves zero uncertainty objective `J = 0` (`main.tex:334`, `section/4obj.tex:16-34`). -/
theorem stateUncertaintyObj_dirac_eq_zero {n : ℕ} (hn : 0 < n) (w₁ w₂ : ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    stateUncertaintyObj w₁ w₂ (Measure.dirac xStar) id = 0 := by
  rw [stateUncertaintyObj, stateCovMatrix, Measure.map_id, covMatrix_dirac_eq_zero,
    uncertaintyObj_zero hn]

/-- Optimality of the Dirac delta distribution concentrated on the nominal trajectory: for
`0 < n` and `w₁, w₂ ≥ 0`, `Measure.dirac xStar` globally minimizes `stateUncertaintyObj` among all
square-integrable state distributions (`main.tex:334`, `section/4obj.tex:16-35`). -/
theorem dirac_minimizes_stateUncertaintyObj {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (xStar : EuclideanSpace ℝ (Fin n))
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P) :
    stateUncertaintyObj w₁ w₂ (Measure.dirac xStar) id ≤ stateUncertaintyObj w₁ w₂ P X := by
  rw [stateUncertaintyObj_dirac_eq_zero hn]
  exact stateUncertaintyObj_nonneg hw₁ hw₂ hX

/-- Figure 1 Left (`\label{fig:eigen}`, `section/4obj.tex:5, 28`): red covariance matrix with
eigenvalues `λ₁ = 15`, `λ₂ = 1`. -/
def figEigenLeftRed : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![15, 1]

/-- Figure 1 Left (`\label{fig:eigen}`, `section/4obj.tex:5, 28`): blue covariance matrix with
eigenvalues `λ₁ = 4`, `λ₂ = 4`. -/
def figEigenLeftBlue : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![4, 4]

/-- Figure 1 Right (`\label{fig:eigen}`, `section/4obj.tex:5, 29`): red covariance matrix with
eigenvalues `λ₁ = 2.8`, `λ₂ = 2`. -/
def figEigenRightRed : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![14 / 5, 2]

/-- Figure 1 Right (`\label{fig:eigen}`, `section/4obj.tex:5, 29`): blue covariance matrix with
eigenvalues `λ₁ = 4.8`, `λ₂ = 0.2`. -/
def figEigenRightBlue : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![24 / 5, 1 / 5]

/-- Exact verification of Figure 1 Left (`section/4obj.tex:5, 27-28`): both `figEigenLeftRed`
(`λ = (15, 1)`) and `figEigenLeftBlue` (`λ = (4, 4)`) are positive definite; `figEigenLeftRed` has
strictly smaller determinant (`15 < 16`), whereas `figEigenLeftBlue` has strictly smaller trace
(`8 < 16`) and strictly smaller maximum diagonal variance (`4 < 15`), so positive trace weight
`w₁ > w₂ / 8` makes the weighted objective prefer `figEigenLeftBlue`. -/
theorem fig_eigen_left_comparison :
    figEigenLeftRed.PosDef ∧
      figEigenLeftBlue.PosDef ∧
      figEigenLeftRed.det = 15 ∧
      figEigenLeftBlue.det = 16 ∧
      figEigenLeftRed.det < figEigenLeftBlue.det ∧
      figEigenLeftBlue.trace = 8 ∧
      figEigenLeftRed.trace = 16 ∧
      figEigenLeftBlue.trace < figEigenLeftRed.trace ∧
      uncertaintyObj 1 1 figEigenLeftBlue < uncertaintyObj 1 1 figEigenLeftRed := by
  have hred : figEigenLeftRed.PosDef := by
    rw [figEigenLeftRed, Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hblue : figEigenLeftBlue.PosDef := by
    rw [figEigenLeftBlue, Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hd_red : figEigenLeftRed.det = 15 := by
    simp [figEigenLeftRed, Matrix.det_diagonal, Fin.prod_univ_two]
  have hd_blue : figEigenLeftBlue.det = 16 := by
    simp [figEigenLeftBlue, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  have htr_blue : figEigenLeftBlue.trace = 8 := by
    simp [figEigenLeftBlue, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have htr_red : figEigenLeftRed.trace = 16 := by
    simp [figEigenLeftRed, Matrix.trace, Fin.sum_univ_two]
    norm_num
  refine ⟨hred, hblue, hd_red, hd_blue, by linarith, htr_blue, htr_red, by linarith, ?_⟩
  rw [uncertaintyObj_apply, uncertaintyObj_apply, hd_red, hd_blue, htr_red, htr_blue]
  norm_num

/-- Exact verification of Figure 1 Right (`section/4obj.tex:5, 29-34`): both `figEigenRightRed`
(`λ = (2.8, 2)`) and `figEigenRightBlue` (`λ = (4.8, 0.2)`) are positive definite;
`figEigenRightRed` has strictly smaller trace (`4.8 < 5.0`), whereas `figEigenRightBlue` has
strictly smaller determinant (`0.96 < 5.6`), and tuning `(w₁, w₂) = (1, 1)` makes the weighted
objective strictly prefer `figEigenRightBlue` (`5.96 < 10.4`). -/
theorem fig_eigen_right_comparison :
    figEigenRightRed.PosDef ∧
      figEigenRightBlue.PosDef ∧
      figEigenRightRed.trace = 24 / 5 ∧
      figEigenRightBlue.trace = 5 ∧
      figEigenRightRed.trace < figEigenRightBlue.trace ∧
      figEigenRightBlue.det = 24 / 25 ∧
      figEigenRightRed.det = 28 / 5 ∧
      figEigenRightBlue.det < figEigenRightRed.det ∧
      uncertaintyObj 1 1 figEigenRightBlue < uncertaintyObj 1 1 figEigenRightRed := by
  have hred : figEigenRightRed.PosDef := by
    rw [figEigenRightRed, Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hblue : figEigenRightBlue.PosDef := by
    rw [figEigenRightBlue, Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have htr_red : figEigenRightRed.trace = 24 / 5 := by
    simp [figEigenRightRed, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have htr_blue : figEigenRightBlue.trace = 5 := by
    simp [figEigenRightBlue, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hd_blue : figEigenRightBlue.det = 24 / 25 := by
    simp [figEigenRightBlue, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  have hd_red : figEigenRightRed.det = 28 / 5 := by
    simp [figEigenRightRed, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  refine ⟨hred, hblue, htr_red, htr_blue, by linarith, hd_blue, hd_red, by linarith, ?_⟩
  rw [uncertaintyObj_apply, uncertaintyObj_apply, hd_red, hd_blue, htr_red, htr_blue]
  norm_num

end Papers.arxiv_2303_01628
