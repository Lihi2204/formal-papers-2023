module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yves Rychener, Daniel Kuhn, Tobias Sutter,
   "End-to-End Learning for Stochastic Optimization: A Bayesian Perspective", arXiv:2306.04174,
   https://arxiv.org/abs/2306.04174. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.CondDistrib

import PaperLib.Optimization.Minimax.DanskinEnvelope
import PaperLib.Probability.StochasticApproximation.InvStepWeight
import Mathlib.Analysis.Calculus.MeanValue

/-!
# End-to-End Learning for Stochastic Optimization: Shared Definitions and Smoothness Calculus

Shared mathematical definitions, optimization objectives, Assumption 4.2 smoothness predicates,
chain-rule gradient and $L$-smoothness derivations, and explicit SGD recursions for Algorithms 1–3
from Rychener, Kuhn, and Sutter, *End-to-End Learning for Stochastic Optimization: A Bayesian
Perspective* (`arXiv:2306.04174`).

## Main declarations

* `Papers.arxiv_2306_04174.posteriorExpectedLoss`,
  `Papers.arxiv_2306_04174.staticExpectedLoss`,
  `Papers.arxiv_2306_04174.parametricExpectedLoss`: Bayesian posterior, static functional, and
  parametric expected loss objectives.
* `Papers.arxiv_2306_04174.ermLoss`, `Papers.arxiv_2306_04174.ermStaticExpectedLoss`,
  `Papers.arxiv_2306_04174.ermParametricExpectedLoss`: empirical risk minimization (ERM)
  pointwise, static functional, and parametric objectives.
* `Papers.arxiv_2306_04174.droLoss`, `Papers.arxiv_2306_04174.droStaticExpectedLoss`,
  `Papers.arxiv_2306_04174.droParametricExpectedLoss`: distributionally robust optimization
  (DRO) worst-case pointwise, static functional, and parametric objectives.
* `Papers.arxiv_2306_04174.generalizedExpectedLoss`: expected loss under a conditional
  distribution estimator $\widehat{\mathbb{P}}_k$.
* `Papers.arxiv_2306_04174.IsBoundedLoss`, `Papers.arxiv_2306_04174.IsSmoothLoss`,
  `Papers.arxiv_2306_04174.IsSmoothDecisionMap`: standing boundedness and smoothness
  assumptions on $\ell(y, a)$ and $m_w(x)$.
* `Papers.arxiv_2306_04174.compGrad`, `Papers.arxiv_2306_04174.ermCompGrad`,
  `Papers.arxiv_2306_04174.droCompGrad`, `Papers.arxiv_2306_04174.smoothCompLip`:
  composite chain-rule gradients, uniform bounds, and uniform $L$-smoothness constants.
* `Papers.arxiv_2306_04174.alg1Iterate`, `Papers.arxiv_2306_04174.alg1Grad`,
  `Papers.arxiv_2306_04174.alg2Iterate`, `Papers.arxiv_2306_04174.alg2Grad`,
  `Papers.arxiv_2306_04174.alg3Iterate`, `Papers.arxiv_2306_04174.alg3Grad`:
  explicit SGD recursions and stochastic gradients for Algorithms 1, 2, and 3.

## Source correspondence

Compiled source: `main.tex` (`arXiv:2306.04174`).
* `\eqref{eq:SP}`, `\eqref{eq:SP-static}`, `\eqref{eq:bayesian-interpretation}` —
  `posteriorExpectedLoss`, `staticExpectedLoss`, `parametricExpectedLoss`.
* `\eqref{eq:erm}`, `\eqref{eq:ERM-static}`, `\eqref{eq:bayesian-interpretation-erm}` —
  `ermLoss`, `ermStaticExpectedLoss`, `ermParametricExpectedLoss`.
* `\eqref{eq:dro}`, `\eqref{eq:DRO-static}`, `\eqref{eq:bayesian-interpretation-dro}` —
  `droLoss`, `droStaticExpectedLoss`, `droParametricExpectedLoss`.
* `\label{rem:general-training-sets}`, `\label{rem:general-training-sets2}` —
  `generalizedExpectedLoss`.
* `\label{ass:smoothness}` — `IsBoundedLoss`, `IsSmoothLoss`, `IsSmoothDecisionMap`.
* `\label{algo:training}`, `\label{algo:training-dro}` —
  `alg1Iterate`, `alg1Grad`, `alg2Iterate`, `alg2Grad`, `alg3Iterate`, `alg3Grad`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2306_04174

/-! ### Stochastic, ERM, and DRO optimization objectives -/

section Objectives

/-- Bayesian posterior expected loss $\mathbb{E}[\ell(Y, a) \mid X = x]$ via the regular
conditional probability kernel `ProbabilityTheory.condDistrib`. -/
def posteriorExpectedLoss {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒴 → 𝒜 → ℝ) (x : 𝒳) (a : 𝒜) : ℝ :=
  ∫ y, ℓ y a ∂(condDistrib Y X P x)

theorem posteriorExpectedLoss_def {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴) (ℓ : 𝒴 → 𝒜 → ℝ) :
    posteriorExpectedLoss P X Y ℓ = fun x a ↦ ∫ y, ℓ y a ∂(condDistrib Y X P x) := by rfl

@[simp]
theorem posteriorExpectedLoss_apply {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒴 → 𝒜 → ℝ) (x : 𝒳) (a : 𝒜) :
    posteriorExpectedLoss P X Y ℓ x a = ∫ y, ℓ y a ∂(condDistrib Y X P x) := by rfl

/-- Expected loss $\mathbb{E}[\ell(Y, m(X))]$ of a decision map $m : \mathcal{X} \to \mathcal{A}$
in the static functional stochastic program. -/
def staticExpectedLoss {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → 𝒴) (ℓ : 𝒴 → 𝒜 → ℝ) (m : 𝒳 → 𝒜) : ℝ :=
  ∫ ω, ℓ (Y ω) (m (X ω)) ∂P

theorem staticExpectedLoss_def {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → 𝒴) (ℓ : 𝒴 → 𝒜 → ℝ) :
    staticExpectedLoss P X Y ℓ = fun m ↦ ∫ ω, ℓ (Y ω) (m (X ω)) ∂P := by rfl

@[simp]
theorem staticExpectedLoss_apply {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → 𝒴) (ℓ : 𝒴 → 𝒜 → ℝ) (m : 𝒳 → 𝒜) :
    staticExpectedLoss P X Y ℓ m = ∫ ω, ℓ (Y ω) (m (X ω)) ∂P := by rfl

/-- Parametric expected loss $\varphi(w) = \mathbb{E}[\ell(Y, m_w(X))]$ minimized by the
end-to-end learning SGD algorithm. -/
def parametricExpectedLoss {Ω W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → 𝒴) (ℓ : 𝒴 → 𝒜 → ℝ) (m : W → 𝒳 → 𝒜) (w : W) : ℝ :=
  staticExpectedLoss P X Y ℓ (m w)

theorem parametricExpectedLoss_def {Ω W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → 𝒴) (ℓ : 𝒴 → 𝒜 → ℝ) (m : W → 𝒳 → 𝒜) :
    parametricExpectedLoss P X Y ℓ m = fun w ↦ ∫ ω, ℓ (Y ω) (m w (X ω)) ∂P := by rfl

@[simp]
theorem parametricExpectedLoss_apply {Ω W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → 𝒴) (ℓ : 𝒴 → 𝒜 → ℝ) (m : W → 𝒳 → 𝒜) (w : W) :
    parametricExpectedLoss P X Y ℓ m w = ∫ ω, ℓ (Y ω) (m w (X ω)) ∂P := by rfl

/-- Pointwise empirical risk $\frac{1}{N} \sum_{n=1}^N \ell(\widehat{Y}_n, a)$ associated with a
sample vector $x = (\widehat{Y}_1, \dots, \widehat{Y}_N) \in \mathcal{Y}^N$. -/
def ermLoss {N : ℕ} {𝒴 𝒜 : Type*} (ℓ : 𝒴 → 𝒜 → ℝ) (x : Fin N → 𝒴) (a : 𝒜) : ℝ :=
  ((N : ℝ)⁻¹) * ∑ n : Fin N, ℓ (x n) a

theorem ermLoss_def {N : ℕ} {𝒴 𝒜 : Type*} (ℓ : 𝒴 → 𝒜 → ℝ) :
    ermLoss (N := N) ℓ = fun x a ↦ ((N : ℝ)⁻¹) * ∑ n : Fin N, ℓ (x n) a := by rfl

@[simp]
theorem ermLoss_apply {N : ℕ} {𝒴 𝒜 : Type*} (ℓ : 𝒴 → 𝒜 → ℝ) (x : Fin N → 𝒴) (a : 𝒜) :
    ermLoss ℓ x a = ((N : ℝ)⁻¹) * ∑ n : Fin N, ℓ (x n) a := by rfl

/-- Static functional ERM objective
$\mathbb{E}\bigl[\frac{1}{N} \sum_{n=1}^N \ell(\widehat{Y}_n, m(X))\bigr]$. -/
def ermStaticExpectedLoss {N : ℕ} {Ω 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Fin N → 𝒴) (ℓ : 𝒴 → 𝒜 → ℝ) (m : (Fin N → 𝒴) → 𝒜) : ℝ :=
  ∫ ω, ermLoss ℓ (X ω) (m (X ω)) ∂P

theorem ermStaticExpectedLoss_def {N : ℕ} {Ω 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Fin N → 𝒴) (ℓ : 𝒴 → 𝒜 → ℝ) :
    ermStaticExpectedLoss P X ℓ = fun m ↦ ∫ ω, ermLoss ℓ (X ω) (m (X ω)) ∂P := by rfl

@[simp]
theorem ermStaticExpectedLoss_apply {N : ℕ} {Ω 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Fin N → 𝒴) (ℓ : 𝒴 → 𝒜 → ℝ) (m : (Fin N → 𝒴) → 𝒜) :
    ermStaticExpectedLoss P X ℓ m = ∫ ω, ermLoss ℓ (X ω) (m (X ω)) ∂P := by rfl

/-- Parametric ERM objective
$\psi(w) = \mathbb{E}\bigl[\frac{1}{N} \sum_{n=1}^N \ell(\widehat{Y}_n, m_w(X))\bigr]$. -/
def ermParametricExpectedLoss {N : ℕ} {Ω W 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Fin N → 𝒴) (ℓ : 𝒴 → 𝒜 → ℝ)
    (m : W → (Fin N → 𝒴) → 𝒜) (w : W) : ℝ :=
  ermStaticExpectedLoss P X ℓ (m w)

theorem ermParametricExpectedLoss_def {N : ℕ} {Ω W 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Fin N → 𝒴) (ℓ : 𝒴 → 𝒜 → ℝ) (m : W → (Fin N → 𝒴) → 𝒜) :
    ermParametricExpectedLoss P X ℓ m = fun w ↦ ∫ ω, ermLoss ℓ (X ω) (m w (X ω)) ∂P := by rfl

@[simp]
theorem ermParametricExpectedLoss_apply {N : ℕ} {Ω W 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Fin N → 𝒴) (ℓ : 𝒴 → 𝒜 → ℝ)
    (m : W → (Fin N → 𝒴) → 𝒜) (w : W) :
    ermParametricExpectedLoss P X ℓ m w = ∫ ω, ermLoss ℓ (X ω) (m w (X ω)) ∂P := by rfl

/-- Expected loss $\int_{\mathcal{Y}} \ell(y, a)\, \mathrm{d}\mathbb{Q}(y)$ under a probability
distribution $\mathbb{Q} \in \mathcal{P}(\mathcal{Y})$. -/
def generalizedExpectedLoss {𝒴 𝒜 : Type*} [MeasurableSpace 𝒴]
    (ℓ : 𝒴 → 𝒜 → ℝ) (Q : ProbabilityMeasure 𝒴) (a : 𝒜) : ℝ :=
  ∫ y, ℓ y a ∂(Q : Measure 𝒴)

theorem generalizedExpectedLoss_def {𝒴 𝒜 : Type*} [MeasurableSpace 𝒴]
    (ℓ : 𝒴 → 𝒜 → ℝ) :
    generalizedExpectedLoss ℓ =
      fun (Q : ProbabilityMeasure 𝒴) a ↦ ∫ y, ℓ y a ∂(Q : Measure 𝒴) := by rfl

@[simp]
theorem generalizedExpectedLoss_apply {𝒴 𝒜 : Type*} [MeasurableSpace 𝒴]
    (ℓ : 𝒴 → 𝒜 → ℝ) (Q : ProbabilityMeasure 𝒴) (a : 𝒜) :
    generalizedExpectedLoss ℓ Q a = ∫ y, ℓ y a ∂(Q : Measure 𝒴) := by rfl

/-- Worst-case expected loss
$\sup_{\mathbb{Q} \in \mathcal{U}(x)} \int_{\mathcal{Y}} \ell(y, a)\, \mathrm{d}\mathbb{Q}(y)$
over an ambiguity set $\mathcal{U}(x) \subseteq \mathcal{P}(\mathcal{Y})$. -/
def droLoss {𝒳 𝒴 𝒜 : Type*} [MeasurableSpace 𝒴]
    (ℓ : 𝒴 → 𝒜 → ℝ) (U : 𝒳 → Set (ProbabilityMeasure 𝒴)) (x : 𝒳) (a : 𝒜) : ℝ :=
  sSup ((fun Q : ProbabilityMeasure 𝒴 ↦ ∫ y, ℓ y a ∂(Q : Measure 𝒴)) '' U x)

theorem droLoss_def {𝒳 𝒴 𝒜 : Type*} [MeasurableSpace 𝒴]
    (ℓ : 𝒴 → 𝒜 → ℝ) (U : 𝒳 → Set (ProbabilityMeasure 𝒴)) :
    droLoss ℓ U =
      fun x a ↦ sSup ((fun Q : ProbabilityMeasure 𝒴 ↦ ∫ y, ℓ y a ∂(Q : Measure 𝒴)) '' U x) := by
  rfl

@[simp]
theorem droLoss_apply {𝒳 𝒴 𝒜 : Type*} [MeasurableSpace 𝒴]
    (ℓ : 𝒴 → 𝒜 → ℝ) (U : 𝒳 → Set (ProbabilityMeasure 𝒴)) (x : 𝒳) (a : 𝒜) :
    droLoss ℓ U x a =
      sSup ((fun Q : ProbabilityMeasure 𝒴 ↦ ∫ y, ℓ y a ∂(Q : Measure 𝒴)) '' U x) := by rfl

/-- Static functional DRO objective
$\mathbb{E}\bigl[\sup_{\mathbb{Q} \in \mathcal{U}(X)}
  \int_{\mathcal{Y}} \ell(y, m(X))\, \mathrm{d}\mathbb{Q}(y)\bigr]$. -/
def droStaticExpectedLoss {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    (P : Measure Ω) (X : Ω → 𝒳) (ℓ : 𝒴 → 𝒜 → ℝ)
    (U : 𝒳 → Set (ProbabilityMeasure 𝒴)) (m : 𝒳 → 𝒜) : ℝ :=
  ∫ ω, droLoss ℓ U (X ω) (m (X ω)) ∂P

theorem droStaticExpectedLoss_def {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    (P : Measure Ω) (X : Ω → 𝒳) (ℓ : 𝒴 → 𝒜 → ℝ) (U : 𝒳 → Set (ProbabilityMeasure 𝒴)) :
    droStaticExpectedLoss P X ℓ U = fun m ↦ ∫ ω, droLoss ℓ U (X ω) (m (X ω)) ∂P := by rfl

@[simp]
theorem droStaticExpectedLoss_apply {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    (P : Measure Ω) (X : Ω → 𝒳) (ℓ : 𝒴 → 𝒜 → ℝ)
    (U : 𝒳 → Set (ProbabilityMeasure 𝒴)) (m : 𝒳 → 𝒜) :
    droStaticExpectedLoss P X ℓ U m = ∫ ω, droLoss ℓ U (X ω) (m (X ω)) ∂P := by rfl

/-- Parametric DRO objective
$\chi(w) = \mathbb{E}\bigl[\sup_{\mathbb{Q} \in \mathcal{U}(X)}
  \int_{\mathcal{Y}} \ell(y, m_w(X))\, \mathrm{d}\mathbb{Q}(y)\bigr]$. -/
def droParametricExpectedLoss {Ω W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    (P : Measure Ω) (X : Ω → 𝒳) (ℓ : 𝒴 → 𝒜 → ℝ)
    (U : 𝒳 → Set (ProbabilityMeasure 𝒴)) (m : W → 𝒳 → 𝒜) (w : W) : ℝ :=
  droStaticExpectedLoss P X ℓ U (m w)

theorem droParametricExpectedLoss_def {Ω W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    (P : Measure Ω) (X : Ω → 𝒳) (ℓ : 𝒴 → 𝒜 → ℝ)
    (U : 𝒳 → Set (ProbabilityMeasure 𝒴)) (m : W → 𝒳 → 𝒜) :
    droParametricExpectedLoss P X ℓ U m = fun w ↦ ∫ ω, droLoss ℓ U (X ω) (m w (X ω)) ∂P := by rfl

@[simp]
theorem droParametricExpectedLoss_apply {Ω W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] (P : Measure Ω) (X : Ω → 𝒳) (ℓ : 𝒴 → 𝒜 → ℝ)
    (U : 𝒳 → Set (ProbabilityMeasure 𝒴)) (m : W → 𝒳 → 𝒜) (w : W) :
    droParametricExpectedLoss P X ℓ U m w = ∫ ω, droLoss ℓ U (X ω) (m w (X ω)) ∂P := by rfl

end Objectives

/-! ### Boundedness, smoothness assumptions, and composite chain-rule calculus -/

section Smoothness

/-- Uniform boundedness of the loss function $\ell : \mathcal{Y} \times \mathcal{A} \to \mathbb{R}$
by a finite constant $B \ge 0$. -/
def IsBoundedLoss {𝒴 𝒜 : Type*} (ℓ : 𝒴 → 𝒜 → ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ y a, |ℓ y a| ≤ B

theorem isBoundedLoss_iff {𝒴 𝒜 : Type*} {ℓ : 𝒴 → 𝒜 → ℝ} {B : ℝ} :
    IsBoundedLoss ℓ B ↔ 0 ≤ B ∧ ∀ y a, |ℓ y a| ≤ B := by rfl

/-- Uniform smoothness and bounded-gradient assumption on the loss function $\ell(y, a)$ in the
decision variable $a$: $\ell(y, \cdot)$ has gradient $\mathrm{grad}\ell(y, a)$ uniformly bounded by
$B_g$ and uniformly $L_g$-Lipschitz in $a$ across all $y \in \mathcal{Y}$. -/
def IsSmoothLoss {𝒴 𝒜 : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    (ℓ : 𝒴 → 𝒜 → ℝ) (gradℓ : 𝒴 → 𝒜 → 𝒜) (B_g L_g : ℝ) : Prop :=
  0 ≤ B_g ∧ 0 ≤ L_g ∧
    (∀ y a, HasGradientAt (fun a' ↦ ℓ y a') (gradℓ y a) a) ∧
    (∀ y a, ‖gradℓ y a‖ ≤ B_g) ∧
    (∀ y a₁ a₂, ‖gradℓ y a₁ - gradℓ y a₂‖ ≤ L_g * ‖a₁ - a₂‖)

theorem isSmoothLoss_iff {𝒴 𝒜 : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {B_g L_g : ℝ} :
    IsSmoothLoss ℓ gradℓ B_g L_g ↔
      0 ≤ B_g ∧ 0 ≤ L_g ∧
        (∀ y a, HasGradientAt (fun a' ↦ ℓ y a') (gradℓ y a) a) ∧
        (∀ y a, ‖gradℓ y a‖ ≤ B_g) ∧
        (∀ y a₁ a₂, ‖gradℓ y a₁ - gradℓ y a₂‖ ≤ L_g * ‖a₁ - a₂‖) := by rfl

/-- Uniform smoothness and bounded-derivative assumption on the parametric decision map $m_w(x)$ in
the parameter $w$: $w \mapsto m_w(x)$ has Fréchet derivative $D_m(w, x)$ uniformly bounded in
operator norm by $B_m$ and uniformly $L_m$-Lipschitz in $w$ across all $x \in \mathcal{X}$. -/
def IsSmoothDecisionMap {W 𝒳 𝒜 : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup 𝒜] [NormedSpace ℝ 𝒜]
    (m : W → 𝒳 → 𝒜) (Dm : W → 𝒳 → (W →L[ℝ] 𝒜)) (B_m L_m : ℝ) : Prop :=
  0 ≤ B_m ∧ 0 ≤ L_m ∧
    (∀ x w, HasFDerivAt (fun w' ↦ m w' x) (Dm w x) w) ∧
    (∀ x w, ‖Dm w x‖ ≤ B_m) ∧
    (∀ x w₁ w₂, ‖Dm w₁ x - Dm w₂ x‖ ≤ L_m * ‖w₁ - w₂‖)

theorem isSmoothDecisionMap_iff {W 𝒳 𝒜 : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup 𝒜] [NormedSpace ℝ 𝒜]
    {m : W → 𝒳 → 𝒜} {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)} {B_m L_m : ℝ} :
    IsSmoothDecisionMap m Dm B_m L_m ↔
      0 ≤ B_m ∧ 0 ≤ L_m ∧
        (∀ x w, HasFDerivAt (fun w' ↦ m w' x) (Dm w x) w) ∧
        (∀ x w, ‖Dm w x‖ ≤ B_m) ∧
        (∀ x w₁ w₂, ‖Dm w₁ x - Dm w₂ x‖ ≤ L_m * ‖w₁ - w₂‖) := by rfl

/-- Composite chain-rule gradient $\nabla_w \ell(y, m_w(x)) = (D_w m_w(x))^\dagger \nabla_a
\ell(y, m_w(x))$ in a complete real inner product space $W$. -/
def compGrad {W 𝒳 𝒴 𝒜 : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    (gradℓ : 𝒴 → 𝒜 → 𝒜) (m : W → 𝒳 → 𝒜) (Dm : W → 𝒳 → (W →L[ℝ] 𝒜))
    (w : W) (x : 𝒳) (y : 𝒴) : W :=
  (Dm w x).adjoint (gradℓ y (m w x))

theorem compGrad_def {W 𝒳 𝒴 𝒜 : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    (gradℓ : 𝒴 → 𝒜 → 𝒜) (m : W → 𝒳 → 𝒜) (Dm : W → 𝒳 → (W →L[ℝ] 𝒜)) :
    compGrad gradℓ m Dm = fun w x y ↦ (Dm w x).adjoint (gradℓ y (m w x)) := by rfl

@[simp]
theorem compGrad_apply {W 𝒳 𝒴 𝒜 : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    (gradℓ : 𝒴 → 𝒜 → 𝒜) (m : W → 𝒳 → 𝒜) (Dm : W → 𝒳 → (W →L[ℝ] 𝒜))
    (w : W) (x : 𝒳) (y : 𝒴) :
    compGrad gradℓ m Dm w x y = (Dm w x).adjoint (gradℓ y (m w x)) := by rfl

/-- Composite $L$-smoothness constant $L_m B_g + B_m^2 L_g$ for $w \mapsto \ell(y, m_w(x))$. -/
def smoothCompLip (B_g L_g B_m L_m : ℝ) : ℝ :=
  L_m * B_g + B_m ^ 2 * L_g

@[simp]
theorem smoothCompLip_def (B_g L_g B_m L_m : ℝ) :
    smoothCompLip B_g L_g B_m L_m = L_m * B_g + B_m ^ 2 * L_g := by rfl

/-- Nonnegativity of `smoothCompLip` when all bounds are nonnegative. -/
theorem smoothCompLip_nonneg {B_g L_g B_m L_m : ℝ} (hBg : 0 ≤ B_g) (hLg : 0 ≤ L_g)
    (hLm : 0 ≤ L_m) : 0 ≤ smoothCompLip B_g L_g B_m L_m := by
  rw [smoothCompLip_def]
  positivity

/-- Uniform Lipschitz bound on `ℓ y` from `IsSmoothLoss`. -/
theorem abs_loss_sub_le_of_isSmoothLoss {𝒴 𝒜 : Type*} [NormedAddCommGroup 𝒜]
    [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜] {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜}
    {B_g L_g : ℝ} (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g) (y : 𝒴) (a₁ a₂ : 𝒜) :
    |ℓ y a₁ - ℓ y a₂| ≤ B_g * ‖a₁ - a₂‖ := by
  have hderiv : ∀ a ∈ (Set.univ : Set 𝒜),
      HasFDerivWithinAt (fun a' ↦ ℓ y a') (InnerProductSpace.toDual ℝ 𝒜 (gradℓ y a))
        Set.univ a := fun a _ ↦ (hℓ.2.2.1 y a).hasFDerivAt.hasFDerivWithinAt
  have hnorm : ∀ a ∈ (Set.univ : Set 𝒜),
      ‖(InnerProductSpace.toDual ℝ 𝒜 (gradℓ y a) : 𝒜 →L[ℝ] ℝ)‖ ≤ B_g := fun a _ ↦ by
    rw [(InnerProductSpace.toDual ℝ 𝒜).norm_map]
    exact hℓ.2.2.2.1 y a
  have h := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hnorm
    (Set.mem_univ a₂) (Set.mem_univ a₁)
  rwa [Real.norm_eq_abs] at h

/-- Continuity of `a ↦ ℓ y a` from `IsSmoothLoss`. -/
theorem continuous_loss_of_isSmoothLoss {𝒴 𝒜 : Type*} [NormedAddCommGroup 𝒜]
    [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜] {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜}
    {B_g L_g : ℝ} (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g) (y : 𝒴) :
    Continuous (fun a ↦ ℓ y a) :=
  continuous_iff_continuousAt.mpr fun a ↦ (hℓ.2.2.1 y a).hasFDerivAt.continuousAt

/-- Uniform Lipschitz bound on `w ↦ m w x` from `IsSmoothDecisionMap`. -/
theorem norm_decisionMap_sub_le_of_isSmoothDecisionMap {W 𝒳 𝒜 : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup 𝒜] [NormedSpace ℝ 𝒜]
    {m : W → 𝒳 → 𝒜} {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)} {B_m L_m : ℝ}
    (hm : IsSmoothDecisionMap m Dm B_m L_m) (x : 𝒳) (w₁ w₂ : W) :
    ‖m w₁ x - m w₂ x‖ ≤ B_m * ‖w₁ - w₂‖ :=
  convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w _ ↦ (hm.2.2.1 x w).hasFDerivWithinAt)
    (fun w _ ↦ hm.2.2.2.1 x w)
    (Set.mem_univ w₂) (Set.mem_univ w₁)

/-- Chain rule for `w ↦ ℓ y (m w x)` in Hilbert-space gradient form. -/
theorem hasGradientAt_comp_loss {W 𝒳 𝒴 𝒜 : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → 𝒳 → 𝒜} {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)}
    {B_g L_g B_m L_m : ℝ} (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g)
    (hm : IsSmoothDecisionMap m Dm B_m L_m) (x : 𝒳) (y : 𝒴) (w : W) :
    HasGradientAt (fun w' ↦ ℓ y (m w' x)) (compGrad gradℓ m Dm w x y) w := by
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
  have h1 : HasFDerivAt (fun a' ↦ ℓ y a') (innerSL ℝ (gradℓ y (m w x))) (m w x) :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hℓ.2.2.1 y (m w x))
  have h2 : HasFDerivAt (fun w' ↦ m w' x) (Dm w x) w := hm.2.2.1 x w
  have hcomp : HasFDerivAt (fun w' ↦ ℓ y (m w' x))
      ((innerSL ℝ (gradℓ y (m w x))).comp (Dm w x)) w := h1.comp w h2
  have hclm : innerSL ℝ (compGrad gradℓ m Dm w x y) =
      (innerSL ℝ (gradℓ y (m w x))).comp (Dm w x) := by
    ext v
    simp [compGrad_apply, ContinuousLinearMap.adjoint_inner_left]
  rwa [hclm]

/-- Uniform norm bound `‖compGrad gradℓ m Dm w x y‖ ≤ B_m * B_g`. -/
theorem norm_compGrad_le {W 𝒳 𝒴 𝒜 : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → 𝒳 → 𝒜} {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)}
    {B_g L_g B_m L_m : ℝ} (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g)
    (hm : IsSmoothDecisionMap m Dm B_m L_m) (w : W) (x : 𝒳) (y : 𝒴) :
    ‖compGrad gradℓ m Dm w x y‖ ≤ B_m * B_g := by
  rw [compGrad_apply]
  calc ‖(Dm w x).adjoint (gradℓ y (m w x))‖
      ≤ ‖(Dm w x).adjoint‖ * ‖gradℓ y (m w x)‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖Dm w x‖ * ‖gradℓ y (m w x)‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ B_m * B_g := mul_le_mul (hm.2.2.2.1 x w) (hℓ.2.2.2.1 y (m w x)) (norm_nonneg _) hm.1

/-- Uniform Lipschitz bound on `w ↦ compGrad gradℓ m Dm w x y`. -/
theorem norm_compGrad_sub_le {W 𝒳 𝒴 𝒜 : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → 𝒳 → 𝒜} {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)}
    {B_g L_g B_m L_m : ℝ} (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g)
    (hm : IsSmoothDecisionMap m Dm B_m L_m) (x : 𝒳) (y : 𝒴) (w₁ w₂ : W) :
    ‖compGrad gradℓ m Dm w₁ x y - compGrad gradℓ m Dm w₂ x y‖ ≤
      smoothCompLip B_g L_g B_m L_m * ‖w₁ - w₂‖ := by
  have hsplit : compGrad gradℓ m Dm w₁ x y - compGrad gradℓ m Dm w₂ x y =
      (Dm w₁ x - Dm w₂ x).adjoint (gradℓ y (m w₁ x)) +
        (Dm w₂ x).adjoint (gradℓ y (m w₁ x) - gradℓ y (m w₂ x)) := by
    simp only [compGrad_apply, map_sub, sub_apply]
    abel
  rw [hsplit]
  have h1 : ‖(Dm w₁ x - Dm w₂ x).adjoint (gradℓ y (m w₁ x))‖ ≤
      L_m * B_g * ‖w₁ - w₂‖ := by
    calc ‖(Dm w₁ x - Dm w₂ x).adjoint (gradℓ y (m w₁ x))‖
        ≤ ‖(Dm w₁ x - Dm w₂ x).adjoint‖ * ‖gradℓ y (m w₁ x)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖Dm w₁ x - Dm w₂ x‖ * ‖gradℓ y (m w₁ x)‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ (L_m * ‖w₁ - w₂‖) * B_g :=
          mul_le_mul (hm.2.2.2.2 x w₁ w₂) (hℓ.2.2.2.1 y (m w₁ x)) (norm_nonneg _)
            (mul_nonneg hm.2.1 (norm_nonneg _))
      _ = L_m * B_g * ‖w₁ - w₂‖ := by ring
  have h2 : ‖(Dm w₂ x).adjoint (gradℓ y (m w₁ x) - gradℓ y (m w₂ x))‖ ≤
      B_m ^ 2 * L_g * ‖w₁ - w₂‖ := by
    have hm_lip := norm_decisionMap_sub_le_of_isSmoothDecisionMap hm x w₁ w₂
    have hgrad_lip := hℓ.2.2.2.2 y (m w₁ x) (m w₂ x)
    calc ‖(Dm w₂ x).adjoint (gradℓ y (m w₁ x) - gradℓ y (m w₂ x))‖
        ≤ ‖(Dm w₂ x).adjoint‖ * ‖gradℓ y (m w₁ x) - gradℓ y (m w₂ x)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖Dm w₂ x‖ * ‖gradℓ y (m w₁ x) - gradℓ y (m w₂ x)‖ := by
          rw [LinearIsometryEquiv.norm_map]
      _ ≤ B_m * (L_g * (B_m * ‖w₁ - w₂‖)) := by
          refine mul_le_mul (hm.2.2.2.1 x w₂) ?_ (norm_nonneg _) hm.1
          exact hgrad_lip.trans (mul_le_mul_of_nonneg_left hm_lip hℓ.2.1)
      _ = B_m ^ 2 * L_g * ‖w₁ - w₂‖ := by ring
  calc ‖(Dm w₁ x - Dm w₂ x).adjoint (gradℓ y (m w₁ x)) +
          (Dm w₂ x).adjoint (gradℓ y (m w₁ x) - gradℓ y (m w₂ x))‖
      ≤ ‖(Dm w₁ x - Dm w₂ x).adjoint (gradℓ y (m w₁ x))‖ +
          ‖(Dm w₂ x).adjoint (gradℓ y (m w₁ x) - gradℓ y (m w₂ x))‖ := norm_add_le _ _
    _ ≤ L_m * B_g * ‖w₁ - w₂‖ + B_m ^ 2 * L_g * ‖w₁ - w₂‖ := add_le_add h1 h2
    _ = smoothCompLip B_g L_g B_m L_m * ‖w₁ - w₂‖ := by rw [smoothCompLip_def]; ring

/-- Uniform Lipschitz bound on `w ↦ ℓ y (m w x)`. -/
theorem abs_comp_loss_sub_le {W 𝒳 𝒴 𝒜 : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → 𝒳 → 𝒜} {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)}
    {B_g L_g B_m L_m : ℝ} (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g)
    (hm : IsSmoothDecisionMap m Dm B_m L_m) (x : 𝒳) (y : 𝒴) (w₁ w₂ : W) :
    |ℓ y (m w₁ x) - ℓ y (m w₂ x)| ≤ (B_m * B_g) * ‖w₁ - w₂‖ := by
  have h1 := abs_loss_sub_le_of_isSmoothLoss hℓ y (m w₁ x) (m w₂ x)
  have h2 := norm_decisionMap_sub_le_of_isSmoothDecisionMap hm x w₁ w₂
  calc |ℓ y (m w₁ x) - ℓ y (m w₂ x)|
      ≤ B_g * ‖m w₁ x - m w₂ x‖ := h1
    _ ≤ B_g * (B_m * ‖w₁ - w₂‖) := mul_le_mul_of_nonneg_left h2 hℓ.1
    _ = (B_m * B_g) * ‖w₁ - w₂‖ := by ring

/-- Pointwise `TauCeti.HasLipschitzGrad` for `w ↦ ℓ y (m w x)`. -/
theorem hasLipschitzGrad_comp_loss {W 𝒳 𝒴 𝒜 : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → 𝒳 → 𝒜}
    {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)} {B_g L_g B_m L_m : ℝ} (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g)
    (hm : IsSmoothDecisionMap m Dm B_m L_m) (x : 𝒳) (y : 𝒴) :
    TauCeti.HasLipschitzGrad (smoothCompLip B_g L_g B_m L_m)
      (fun w ↦ ℓ y (m w x)) (fun w ↦ compGrad gradℓ m Dm w x y) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨smoothCompLip_nonneg hℓ.1 hℓ.2.1 hm.2.1, fun w ↦ ?_, fun w₁ w₂ ↦ ?_⟩
  · exact Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_comp_loss hℓ hm x y w)
  · exact norm_compGrad_sub_le hℓ hm x y w₁ w₂

/-- Composite ERM gradient
$\nabla_w \bigl(\frac{1}{N} \sum_{n=1}^N \ell(\widehat{Y}_n, m_w(x))\bigr)$. -/
def ermCompGrad {N : ℕ} {W 𝒴 𝒜 : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    (gradℓ : 𝒴 → 𝒜 → 𝒜) (m : W → (Fin N → 𝒴) → 𝒜) (Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜))
    (w : W) (x : Fin N → 𝒴) : W :=
  ((N : ℝ)⁻¹) • ∑ n : Fin N, compGrad gradℓ m Dm w x (x n)

theorem ermCompGrad_def {N : ℕ} {W 𝒴 𝒜 : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    (gradℓ : 𝒴 → 𝒜 → 𝒜) (m : W → (Fin N → 𝒴) → 𝒜) (Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜)) :
    ermCompGrad gradℓ m Dm =
      fun w x ↦ ((N : ℝ)⁻¹) • ∑ n : Fin N, compGrad gradℓ m Dm w x (x n) := by rfl

@[simp]
theorem ermCompGrad_apply {N : ℕ} {W 𝒴 𝒜 : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    (gradℓ : 𝒴 → 𝒜 → 𝒜) (m : W → (Fin N → 𝒴) → 𝒜) (Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜))
    (w : W) (x : Fin N → 𝒴) :
    ermCompGrad gradℓ m Dm w x =
      ((N : ℝ)⁻¹) • ∑ n : Fin N, compGrad gradℓ m Dm w x (x n) := by rfl

/-- Gradient of `w ↦ ermLoss ℓ x (m w x)`. -/
theorem hasGradientAt_erm_comp_loss {N : ℕ} {W 𝒴 𝒜 : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → (Fin N → 𝒴) → 𝒜}
    {Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜)} {B_g L_g B_m L_m : ℝ}
    (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g) (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (x : Fin N → 𝒴) (w : W) :
    HasGradientAt (fun w' ↦ ermLoss ℓ x (m w' x)) (ermCompGrad gradℓ m Dm w x) w := by
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
  have hsum : HasFDerivAt (fun w' ↦ ∑ n : Fin N, ℓ (x n) (m w' x))
      (∑ n : Fin N, innerSL ℝ (compGrad gradℓ m Dm w x (x n))) w :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun n _ ↦
      Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
        (hasGradientAt_comp_loss hℓ hm x (x n) w)
  have hsmul : HasFDerivAt (fun w' ↦ ((N : ℝ)⁻¹) • ∑ n : Fin N, ℓ (x n) (m w' x))
      (((N : ℝ)⁻¹) • ∑ n : Fin N, innerSL ℝ (compGrad gradℓ m Dm w x (x n))) w :=
    hsum.const_smul ((N : ℝ)⁻¹)
  have hclm : innerSL ℝ (ermCompGrad gradℓ m Dm w x) =
      ((N : ℝ)⁻¹) • ∑ n : Fin N, innerSL ℝ (compGrad gradℓ m Dm w x (x n)) := by
    ext v
    simp [ermCompGrad_apply]
  rw [hclm]
  simpa only [ermLoss_apply, smul_eq_mul] using hsmul

/-- Uniform norm bound on `ermCompGrad`. -/
theorem norm_ermCompGrad_le {N : ℕ} (hN : 0 < N) {W 𝒴 𝒜 : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → (Fin N → 𝒴) → 𝒜}
    {Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜)} {B_g L_g B_m L_m : ℝ}
    (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g) (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (w : W) (x : Fin N → 𝒴) :
    ‖ermCompGrad gradℓ m Dm w x‖ ≤ B_m * B_g := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [ermCompGrad_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
  calc (N : ℝ)⁻¹ * ‖∑ n : Fin N, compGrad gradℓ m Dm w x (x n)‖
      ≤ (N : ℝ)⁻¹ * ∑ n : Fin N, ‖compGrad gradℓ m Dm w x (x n)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ _n : Fin N, (B_m * B_g) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun n _ ↦ norm_compGrad_le hℓ hm w x (x n))
          (inv_nonneg.mpr hNpos.le)
    _ = B_m * B_g := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNpos.ne']

/-- Uniform Lipschitz bound on `w ↦ ermCompGrad gradℓ m Dm w x`. -/
theorem norm_ermCompGrad_sub_le {N : ℕ} (hN : 0 < N) {W 𝒴 𝒜 : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → (Fin N → 𝒴) → 𝒜}
    {Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜)} {B_g L_g B_m L_m : ℝ}
    (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g) (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (x : Fin N → 𝒴) (w₁ w₂ : W) :
    ‖ermCompGrad gradℓ m Dm w₁ x - ermCompGrad gradℓ m Dm w₂ x‖ ≤
      smoothCompLip B_g L_g B_m L_m * ‖w₁ - w₂‖ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [ermCompGrad_apply, ermCompGrad_apply, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
  calc (N : ℝ)⁻¹ * ‖∑ n : Fin N, (compGrad gradℓ m Dm w₁ x (x n) -
          compGrad gradℓ m Dm w₂ x (x n))‖
      ≤ (N : ℝ)⁻¹ * ∑ n : Fin N, ‖compGrad gradℓ m Dm w₁ x (x n) -
          compGrad gradℓ m Dm w₂ x (x n)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ _n : Fin N, (smoothCompLip B_g L_g B_m L_m * ‖w₁ - w₂‖) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun n _ ↦ norm_compGrad_sub_le hℓ hm x (x n) w₁ w₂)
          (inv_nonneg.mpr hNpos.le)
    _ = smoothCompLip B_g L_g B_m L_m * ‖w₁ - w₂‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNpos.ne']

/-- Uniform Lipschitz bound on `w ↦ ermLoss ℓ x (m w x)`. -/
theorem abs_erm_comp_loss_sub_le {N : ℕ} (hN : 0 < N) {W 𝒴 𝒜 : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → (Fin N → 𝒴) → 𝒜}
    {Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜)} {B_g L_g B_m L_m : ℝ}
    (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g) (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (x : Fin N → 𝒴) (w₁ w₂ : W) :
    |ermLoss ℓ x (m w₁ x) - ermLoss ℓ x (m w₂ x)| ≤ (B_m * B_g) * ‖w₁ - w₂‖ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [ermLoss_apply, ermLoss_apply, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
  calc (N : ℝ)⁻¹ * |∑ n : Fin N, (ℓ (x n) (m w₁ x) - ℓ (x n) (m w₂ x))|
      ≤ (N : ℝ)⁻¹ * ∑ n : Fin N, |ℓ (x n) (m w₁ x) - ℓ (x n) (m w₂ x)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNpos.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ _n : Fin N, ((B_m * B_g) * ‖w₁ - w₂‖) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun n _ ↦ abs_comp_loss_sub_le hℓ hm x (x n) w₁ w₂)
          (inv_nonneg.mpr hNpos.le)
    _ = (B_m * B_g) * ‖w₁ - w₂‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNpos.ne']

/-- Composite gradient under a probability measure $\mathbb{Q} \in \mathcal{P}(\mathcal{Y})$:
$\int_{\mathcal{Y}} \nabla_w \ell(y, m_w(x))\, \mathrm{d}\mathbb{Q}(y)$. -/
def droCompGrad {W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace 𝒴] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] (gradℓ : 𝒴 → 𝒜 → 𝒜) (m : W → 𝒳 → 𝒜) (Dm : W → 𝒳 → (W →L[ℝ] 𝒜))
    (w : W) (x : 𝒳) (Q : ProbabilityMeasure 𝒴) : W :=
  ∫ y, compGrad gradℓ m Dm w x y ∂(Q : Measure 𝒴)

theorem droCompGrad_def {W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace 𝒴] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] (gradℓ : 𝒴 → 𝒜 → 𝒜) (m : W → 𝒳 → 𝒜) (Dm : W → 𝒳 → (W →L[ℝ] 𝒜)) :
    droCompGrad gradℓ m Dm =
      fun w x (Q : ProbabilityMeasure 𝒴) ↦ ∫ y, compGrad gradℓ m Dm w x y ∂(Q : Measure 𝒴) := by
  rfl

@[simp]
theorem droCompGrad_apply {W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace 𝒴] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] (gradℓ : 𝒴 → 𝒜 → 𝒜) (m : W → 𝒳 → 𝒜) (Dm : W → 𝒳 → (W →L[ℝ] 𝒜))
    (w : W) (x : 𝒳) (Q : ProbabilityMeasure 𝒴) :
    droCompGrad gradℓ m Dm w x Q = ∫ y, compGrad gradℓ m Dm w x y ∂(Q : Measure 𝒴) := by rfl

/-- Uniform norm bound on `droCompGrad` under any probability measure `Q`. -/
theorem norm_droCompGrad_le {W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace 𝒴] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → 𝒳 → 𝒜}
    {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)} {B_g L_g B_m L_m : ℝ} (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g)
    (hm : IsSmoothDecisionMap m Dm B_m L_m) (w : W) (x : 𝒳) (Q : ProbabilityMeasure 𝒴) :
    ‖droCompGrad gradℓ m Dm w x Q‖ ≤ B_m * B_g := by
  rw [droCompGrad_apply]
  have hle : ‖∫ y, compGrad gradℓ m Dm w x y ∂(Q : Measure 𝒴)‖ ≤
      ∫ _y, (B_m * B_g) ∂(Q : Measure 𝒴) :=
    norm_integral_le_of_norm_le (integrable_const (B_m * B_g))
      (Filter.Eventually.of_forall fun y ↦ norm_compGrad_le hℓ hm w x y)
  simpa [MeasureTheory.integral_const, Measure.real] using hle

/-- Differentiation under a probability measure `Q` for `w ↦ ∫ y, ℓ y (m w x) ∂Q`. -/
theorem hasGradientAt_generalizedExpectedLoss {W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace 𝒴]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup 𝒜]
    [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜] {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜}
    {m : W → 𝒳 → 𝒜} {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)} {B_ℓ B_g L_g B_m L_m : ℝ}
    (hB : IsBoundedLoss ℓ B_ℓ) (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g)
    (hm : IsSmoothDecisionMap m Dm B_m L_m) (x : 𝒳) (Q : ProbabilityMeasure 𝒴) (w₀ : W)
    (hℓ_meas : ∀ w, AEStronglyMeasurable (fun y ↦ ℓ y (m w x)) (Q : Measure 𝒴))
    (hg_meas : AEStronglyMeasurable (fun y ↦ compGrad gradℓ m Dm w₀ x y) (Q : Measure 𝒴)) :
    HasGradientAt (fun w ↦ generalizedExpectedLoss ℓ Q (m w x))
      (droCompGrad gradℓ m Dm w₀ x Q) w₀ := by
  have hint : Integrable (fun y ↦ ℓ y (m w₀ x)) (Q : Measure 𝒴) :=
    (integrable_const B_ℓ).mono' (hℓ_meas w₀)
      (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hB.2 y (m w₀ x))
  have hres := ProbabilityTheory.hasGradientAt_integral_of_lipschitz (P := (Q : Measure 𝒴))
    (F := fun w y ↦ ℓ y (m w x)) (gradF := fun y ↦ compGrad gradℓ m Dm w₀ x y) (w₀ := w₀)
    hint (Filter.Eventually.of_forall hℓ_meas)
    (Filter.Eventually.of_forall fun y ↦ hasGradientAt_comp_loss hℓ hm x y w₀) hg_meas
    ⟨B_m * B_g, 1, zero_lt_one, Filter.Eventually.of_forall fun y w _ ↦
      abs_comp_loss_sub_le hℓ hm x y w w₀⟩
  exact hres.2

/-- Uniform boundedness of `droLoss` when `ℓ` is bounded and `U x` is nonempty. -/
theorem abs_droLoss_le_of_isBoundedLoss {𝒳 𝒴 𝒜 : Type*} [MeasurableSpace 𝒴]
    {ℓ : 𝒴 → 𝒜 → ℝ} {B_ℓ : ℝ} (hB : IsBoundedLoss ℓ B_ℓ)
    {U : 𝒳 → Set (ProbabilityMeasure 𝒴)} {x : 𝒳} (hU : (U x).Nonempty) (a : 𝒜) :
    |droLoss ℓ U x a| ≤ B_ℓ := by
  have himg_ne : ((fun Q : ProbabilityMeasure 𝒴 ↦ ∫ y, ℓ y a ∂(Q : Measure 𝒴)) '' U x).Nonempty :=
    hU.image _
  have hbd_each : ∀ Q : ProbabilityMeasure 𝒴, |∫ y, ℓ y a ∂(Q : Measure 𝒴)| ≤ B_ℓ := fun Q ↦ by
    have hle : ‖∫ y, ℓ y a ∂(Q : Measure 𝒴)‖ ≤ ∫ _y, B_ℓ ∂(Q : Measure 𝒴) :=
      norm_integral_le_of_norm_le (integrable_const B_ℓ)
        (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hB.2 y a)
    simpa [Real.norm_eq_abs, MeasureTheory.integral_const, Measure.real] using hle
  rw [droLoss_apply, abs_le]
  constructor
  · obtain ⟨Q₀, hQ₀⟩ := hU
    have hbdd : BddAbove ((fun Q : ProbabilityMeasure 𝒴 ↦ ∫ y, ℓ y a ∂(Q : Measure 𝒴)) '' U x) :=
      ⟨B_ℓ, by rintro _ ⟨Q, _, rfl⟩; exact (abs_le.mp (hbd_each Q)).2⟩
    exact ((abs_le.mp (hbd_each Q₀)).1).trans (le_csSup hbdd ⟨Q₀, hQ₀, rfl⟩)
  · refine csSup_le himg_ne ?_
    rintro _ ⟨Q, _, rfl⟩
    exact (abs_le.mp (hbd_each Q)).2

/-- Uniform boundedness of `ermLoss` when `ℓ` is bounded and `0 < N`. -/
theorem abs_ermLoss_le_of_isBoundedLoss {N : ℕ} (hN : 0 < N) {𝒴 𝒜 : Type*}
    {ℓ : 𝒴 → 𝒜 → ℝ} {B_ℓ : ℝ} (hB : IsBoundedLoss ℓ B_ℓ) (x : Fin N → 𝒴) (a : 𝒜) :
    |ermLoss ℓ x a| ≤ B_ℓ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [ermLoss_apply, abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
  calc (N : ℝ)⁻¹ * |∑ n : Fin N, ℓ (x n) a|
      ≤ (N : ℝ)⁻¹ * ∑ n : Fin N, |ℓ (x n) a| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNpos.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ _n : Fin N, B_ℓ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hB.2 (x n) a)
          (inv_nonneg.mpr hNpos.le)
    _ = B_ℓ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNpos.ne']

end Smoothness

/-! ### Explicit SGD recursions for Algorithms 1, 2, and 3 -/

section Algorithms

/-- Iterate sequence $w_0, w_1, \dots$ produced by the standard End-to-End Learning SGD scheme
(0-indexed so `alg1Iterate ... k` corresponds to $w_k$, and step $k$ uses sample $(X_k, Y_k)$
and step size $\eta_k$). -/
def alg1Iterate {Ω W 𝒳 𝒴 𝒜 : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    (gradℓ : 𝒴 → 𝒜 → 𝒜) (m : W → 𝒳 → 𝒜) (Dm : W → 𝒳 → (W →L[ℝ] 𝒜))
    (η : ℕ → ℝ) (w₀ : Ω → W) (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → 𝒴) : ℕ → Ω → W
  | 0 => w₀
  | k + 1 => fun ω ↦
      let wk := alg1Iterate gradℓ m Dm η w₀ X Y k ω
      wk - η k • compGrad gradℓ m Dm wk (X k ω) (Y k ω)

@[simp]
theorem alg1Iterate_zero {Ω W 𝒳 𝒴 𝒜 : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    (gradℓ : 𝒴 → 𝒜 → 𝒜) (m : W → 𝒳 → 𝒜) (Dm : W → 𝒳 → (W →L[ℝ] 𝒜))
    (η : ℕ → ℝ) (w₀ : Ω → W) (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → 𝒴) :
    alg1Iterate gradℓ m Dm η w₀ X Y 0 = w₀ := by rfl

/-- Stochastic gradient $g_{k+1} = \nabla_w \ell(Y_k, m_w(X_k))|_{w = w_k}$ computed at step $k$
of the standard End-to-End Learning SGD algorithm. -/
def alg1Grad {Ω W 𝒳 𝒴 𝒜 : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    (gradℓ : 𝒴 → 𝒜 → 𝒜) (m : W → 𝒳 → 𝒜) (Dm : W → 𝒳 → (W →L[ℝ] 𝒜))
    (η : ℕ → ℝ) (w₀ : Ω → W) (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → 𝒴) (k : ℕ) (ω : Ω) : W :=
  compGrad gradℓ m Dm (alg1Iterate gradℓ m Dm η w₀ X Y k ω) (X k ω) (Y k ω)

@[simp]
theorem alg1Grad_apply {Ω W 𝒳 𝒴 𝒜 : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    (gradℓ : 𝒴 → 𝒜 → 𝒜) (m : W → 𝒳 → 𝒜) (Dm : W → 𝒳 → (W →L[ℝ] 𝒜))
    (η : ℕ → ℝ) (w₀ : Ω → W) (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → 𝒴) (k : ℕ) (ω : Ω) :
    alg1Grad gradℓ m Dm η w₀ X Y k ω =
      compGrad gradℓ m Dm (alg1Iterate gradℓ m Dm η w₀ X Y k ω) (X k ω) (Y k ω) := by rfl

@[simp]
theorem alg1Iterate_succ {Ω W 𝒳 𝒴 𝒜 : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    (gradℓ : 𝒴 → 𝒜 → 𝒜) (m : W → 𝒳 → 𝒜) (Dm : W → 𝒳 → (W →L[ℝ] 𝒜))
    (η : ℕ → ℝ) (w₀ : Ω → W) (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → 𝒴) (k : ℕ) (ω : Ω) :
    alg1Iterate gradℓ m Dm η w₀ X Y (k + 1) ω =
      alg1Iterate gradℓ m Dm η w₀ X Y k ω - η k • alg1Grad gradℓ m Dm η w₀ X Y k ω := by rfl

/-- Iterate sequence $w_0, w_1, \dots$ produced by the End-to-End Learning for ERM SGD scheme. -/
def alg2Iterate {N : ℕ} {Ω W 𝒴 𝒜 : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    (gradℓ : 𝒴 → 𝒜 → 𝒜) (m : W → (Fin N → 𝒴) → 𝒜) (Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜))
    (η : ℕ → ℝ) (w₀ : Ω → W) (X : ℕ → Ω → Fin N → 𝒴) : ℕ → Ω → W
  | 0 => w₀
  | k + 1 => fun ω ↦
      let wk := alg2Iterate gradℓ m Dm η w₀ X k ω
      wk - η k • ermCompGrad gradℓ m Dm wk (X k ω)

@[simp]
theorem alg2Iterate_zero {N : ℕ} {Ω W 𝒴 𝒜 : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    (gradℓ : 𝒴 → 𝒜 → 𝒜) (m : W → (Fin N → 𝒴) → 𝒜) (Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜))
    (η : ℕ → ℝ) (w₀ : Ω → W) (X : ℕ → Ω → Fin N → 𝒴) :
    alg2Iterate gradℓ m Dm η w₀ X 0 = w₀ := by rfl

/-- Stochastic gradient computed at step $k$ of the End-to-End Learning for ERM algorithm. -/
def alg2Grad {N : ℕ} {Ω W 𝒴 𝒜 : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    (gradℓ : 𝒴 → 𝒜 → 𝒜) (m : W → (Fin N → 𝒴) → 𝒜) (Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜))
    (η : ℕ → ℝ) (w₀ : Ω → W) (X : ℕ → Ω → Fin N → 𝒴) (k : ℕ) (ω : Ω) : W :=
  ermCompGrad gradℓ m Dm (alg2Iterate gradℓ m Dm η w₀ X k ω) (X k ω)

@[simp]
theorem alg2Grad_apply {N : ℕ} {Ω W 𝒴 𝒜 : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    (gradℓ : 𝒴 → 𝒜 → 𝒜) (m : W → (Fin N → 𝒴) → 𝒜) (Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜))
    (η : ℕ → ℝ) (w₀ : Ω → W) (X : ℕ → Ω → Fin N → 𝒴) (k : ℕ) (ω : Ω) :
    alg2Grad gradℓ m Dm η w₀ X k ω =
      ermCompGrad gradℓ m Dm (alg2Iterate gradℓ m Dm η w₀ X k ω) (X k ω) := by rfl

@[simp]
theorem alg2Iterate_succ {N : ℕ} {Ω W 𝒴 𝒜 : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    (gradℓ : 𝒴 → 𝒜 → 𝒜) (m : W → (Fin N → 𝒴) → 𝒜) (Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜))
    (η : ℕ → ℝ) (w₀ : Ω → W) (X : ℕ → Ω → Fin N → 𝒴) (k : ℕ) (ω : Ω) :
    alg2Iterate gradℓ m Dm η w₀ X (k + 1) ω =
      alg2Iterate gradℓ m Dm η w₀ X k ω - η k • alg2Grad gradℓ m Dm η w₀ X k ω := by rfl

/-- Iterate sequence $w_0, w_1, \dots$ produced by the End-to-End Learning for DRO SGD scheme,
given a worst-case distribution selector `QStar : W → 𝒳 → ProbabilityMeasure 𝒴`. -/
def alg3Iterate {Ω W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace 𝒴] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] (gradℓ : 𝒴 → 𝒜 → 𝒜) (m : W → 𝒳 → 𝒜) (Dm : W → 𝒳 → (W →L[ℝ] 𝒜))
    (QStar : W → 𝒳 → ProbabilityMeasure 𝒴) (η : ℕ → ℝ) (w₀ : Ω → W) (X : ℕ → Ω → 𝒳) :
    ℕ → Ω → W
  | 0 => w₀
  | k + 1 => fun ω ↦
      let wk := alg3Iterate gradℓ m Dm QStar η w₀ X k ω
      wk - η k • droCompGrad gradℓ m Dm wk (X k ω) (QStar wk (X k ω))

@[simp]
theorem alg3Iterate_zero {Ω W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace 𝒴] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] (gradℓ : 𝒴 → 𝒜 → 𝒜) (m : W → 𝒳 → 𝒜) (Dm : W → 𝒳 → (W →L[ℝ] 𝒜))
    (QStar : W → 𝒳 → ProbabilityMeasure 𝒴) (η : ℕ → ℝ) (w₀ : Ω → W) (X : ℕ → Ω → 𝒳) :
    alg3Iterate gradℓ m Dm QStar η w₀ X 0 = w₀ := by rfl

/-- Stochastic gradient computed at step $k$ of the End-to-End Learning for DRO algorithm. -/
def alg3Grad {Ω W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace 𝒴] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] (gradℓ : 𝒴 → 𝒜 → 𝒜) (m : W → 𝒳 → 𝒜) (Dm : W → 𝒳 → (W →L[ℝ] 𝒜))
    (QStar : W → 𝒳 → ProbabilityMeasure 𝒴) (η : ℕ → ℝ) (w₀ : Ω → W) (X : ℕ → Ω → 𝒳)
    (k : ℕ) (ω : Ω) : W :=
  let wk := alg3Iterate gradℓ m Dm QStar η w₀ X k ω
  droCompGrad gradℓ m Dm wk (X k ω) (QStar wk (X k ω))

@[simp]
theorem alg3Grad_apply {Ω W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace 𝒴] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] (gradℓ : 𝒴 → 𝒜 → 𝒜) (m : W → 𝒳 → 𝒜) (Dm : W → 𝒳 → (W →L[ℝ] 𝒜))
    (QStar : W → 𝒳 → ProbabilityMeasure 𝒴) (η : ℕ → ℝ) (w₀ : Ω → W) (X : ℕ → Ω → 𝒳)
    (k : ℕ) (ω : Ω) :
    alg3Grad gradℓ m Dm QStar η w₀ X k ω =
      droCompGrad gradℓ m Dm (alg3Iterate gradℓ m Dm QStar η w₀ X k ω) (X k ω)
        (QStar (alg3Iterate gradℓ m Dm QStar η w₀ X k ω) (X k ω)) := by rfl

@[simp]
theorem alg3Iterate_succ {Ω W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace 𝒴] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] (gradℓ : 𝒴 → 𝒜 → 𝒜) (m : W → 𝒳 → 𝒜) (Dm : W → 𝒳 → (W →L[ℝ] 𝒜))
    (QStar : W → 𝒳 → ProbabilityMeasure 𝒴) (η : ℕ → ℝ) (w₀ : Ω → W) (X : ℕ → Ω → 𝒳)
    (k : ℕ) (ω : Ω) :
    alg3Iterate gradℓ m Dm QStar η w₀ X (k + 1) ω =
      alg3Iterate gradℓ m Dm QStar η w₀ X k ω - η k • alg3Grad gradℓ m Dm QStar η w₀ X k ω := by
  rfl

end Algorithms

end Papers.arxiv_2306_04174

end
end
