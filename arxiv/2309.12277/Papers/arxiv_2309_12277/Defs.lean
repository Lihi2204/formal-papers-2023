module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amos Uderzo, "On some generalizations of
   Hadamard's inversion theorem beyond differentiability", arXiv:2309.12277v1,
   https://arxiv.org/abs/2309.12277v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Subadditive.Basic
public import PaperLib.Geometry.Convex.MinkowskiSubtraction
public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Optimization.MetricRegularity.LinearOpenness
public import PaperLib.Optimization.Quasidifferential.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Convex.DirectionalDerivative
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Core Definitions for Nonsmooth Global Inversion Beyond Differentiability

Core definitions and definitional APIs for Amos Uderzo, *"On some generalizations of Hadamard's
inversion theorem beyond differentiability"* (`arXiv:2309.12277`, `Pall2.tex`):

- Covering, linear openness, metric regularity, and Lipschitz moduli (`coveringAt`, `covBound`,
  `isAlphaCovering`, `isLinearlyOpenAround`, `lopBound`, `isMetricallyRegularAround`, `regBound`,
  `lipBound`) valued in `ℝ≥0∞`, with exact equivalence to `VariationalAnalysis.surModulus` and
  `VariationalAnalysis.regModulus`.
- Strict `μ`-estimators, strict first-order approximations, locally closed graphs, metric
  injectivity (`injBound`, `globalInjBound`), and strong metric regularity
  (`isStronglyRegularAround`).
- Scalarly quasidifferentiable mappings, Minkowski duality `subdiffZero`, the Hörmander quotient
  `HormanderQuotient`, the scalarized and $\stardif$-coquasiderivatives (`sqdcoder`, `starcoder`),
  Condition `(C)` (`satisfiesCondC`), and `flatStarZero`.
- Literal linear-norm and repaired squared local hypomonotonicity (`isLocallyLinearHypomonotoneAt`,
  `isLocallySquaredHypomonotoneAt`).

## Main declarations

- `Papers.«arxiv-2309.12277».coveringAt`, `covBound`, `isAlphaCovering`, `isLocallyInjective`
- `Papers.«arxiv-2309.12277».isLinearlyOpenAround`, `lopBound`, `isMetricallyRegularAround`,
  `regBound`, `lipBound`
- `Papers.«arxiv-2309.12277».isStrictMuEstimator`, `isStrictFirstOrderApprox`,
  `hasLocallyClosedGraphAt`
- `Papers.«arxiv-2309.12277».isMetricallyInjectiveAround`, `injBound`, `globalInjBound`,
  `isStronglyRegularAround`
- `Papers.«arxiv-2309.12277».HormanderQuotient`, `subdiffZero`, `isScalarlyQuasidiffAt`,
  `sqdcoder`, `starcoder`, `satisfiesCondC`, `flatStarZero`
- `Papers.«arxiv-2309.12277».isLocallyLinearHypomonotoneAt`,
  `Papers.«arxiv-2309.12277».isLocallySquaredHypomonotoneAt`

## Source correspondence

Corresponds to Definitions 2.1, 2.2, 2.3, 2.4, 3.1, 3.2, Condition `(C)`, and Definition 4.1 of
`Pall2.tex` (`arXiv:2309.12277`). Both `isLocallyLinearHypomonotoneAt` and
`isLocallySquaredHypomonotoneAt` are formalized here and compared in `Section4.lean` (see
`README.md ## Formalization Notes`).
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

namespace Papers.arxiv_2309_12277

/-! ### 1. Covering, Linear Openness, Metric Regularity, and Lipschitz Bounds -/

section TopologicalBounds

variable {E : Type*} [TopologicalSpace E] {F : Type*}

/-- `f : E → F` is locally injective (`Pall2.tex:385-387`): every point has a neighborhood on
which `f` is injective. -/
def isLocallyInjective (f : E → F) : Prop :=
  ∀ x : E, ∃ U ∈ 𝓝 x, Set.InjOn f U

theorem isLocallyInjective_def (f : E → F) :
    isLocallyInjective f = ∀ x : E, ∃ U ∈ 𝓝 x, Set.InjOn f U := by rfl

@[simp, grind =]
theorem isLocallyInjective_iff {f : E → F} :
    isLocallyInjective f ↔ ∀ x : E, ∃ U ∈ 𝓝 x, Set.InjOn f U := Iff.rfl

end TopologicalBounds

section MetricBounds

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- `f : E → F` is `α`-covering at `x` (`Pall2.tex`, Definition 2.1 `\label{def:acover}`):
`0 < α` and for every `ε > 0` there is `r ∈ (0, ε]` such that
`closedBall (f x) (α * r) ⊆ f '' closedBall x r`. -/
def coveringAt (α : ℝ) (f : E → F) (x : E) : Prop :=
  0 < α ∧ ∀ ε > (0 : ℝ), ∃ r ∈ Set.Ioc (0 : ℝ) ε,
    Metric.closedBall (f x) (α * r) ⊆ f '' Metric.closedBall x r

theorem coveringAt_def (α : ℝ) (f : E → F) (x : E) :
    coveringAt α f x = (0 < α ∧ ∀ ε > (0 : ℝ), ∃ r ∈ Set.Ioc (0 : ℝ) ε,
      Metric.closedBall (f x) (α * r) ⊆ f '' Metric.closedBall x r) := by rfl

@[simp, grind =]
theorem coveringAt_iff {α : ℝ} {f : E → F} {x : E} :
    coveringAt α f x ↔ 0 < α ∧ ∀ ε > (0 : ℝ), ∃ r ∈ Set.Ioc (0 : ℝ) ε,
      Metric.closedBall (f x) (α * r) ⊆ f '' Metric.closedBall x r := Iff.rfl

/-- Exact covering bound $\mathrm{cov}(f; x) \in [0, \infty]$ (`Pall2.tex:376`). -/
noncomputable def covBound (f : E → F) (x : E) : ℝ≥0∞ :=
  sSup {q : ℝ≥0∞ | ∃ α : ℝ, coveringAt α f x ∧ q = ENNReal.ofReal α}

theorem covBound_def (f : E → F) (x : E) :
    covBound f x = sSup {q : ℝ≥0∞ | ∃ α : ℝ, coveringAt α f x ∧ q = ENNReal.ofReal α} := by rfl

/-- Global `α`-covering (`Pall2.tex:380-382`): `0 < α` and for all `x` and `r ≥ 0`,
`closedBall (f x) (α * r) ⊆ f '' closedBall x r`. -/
def isAlphaCovering (α : ℝ) (f : E → F) : Prop :=
  0 < α ∧ ∀ (x : E) {r : ℝ}, 0 ≤ r →
    Metric.closedBall (f x) (α * r) ⊆ f '' Metric.closedBall x r

theorem isAlphaCovering_def (α : ℝ) (f : E → F) :
    isAlphaCovering α f = (0 < α ∧ ∀ (x : E) {r : ℝ}, 0 ≤ r →
      Metric.closedBall (f x) (α * r) ⊆ f '' Metric.closedBall x r) := by rfl

@[simp, grind =]
theorem isAlphaCovering_iff {α : ℝ} {f : E → F} :
    isAlphaCovering α f ↔ 0 < α ∧ ∀ (x : E) {r : ℝ}, 0 ≤ r →
      Metric.closedBall (f x) (α * r) ⊆ f '' Metric.closedBall x r := Iff.rfl

/-- `f : E → F` is linearly open around `xBar` at rate `α > 0` (`Pall2.tex:428-435`): there exist
neighborhoods `U ∈ 𝓝 xBar` and `V ∈ 𝓝 (f xBar)` with `ball (f x) (α * r) ∩ V ⊆ f '' ball x r`
for all `x ∈ U` and `r > 0`. -/
def isLinearlyOpenAtRateAround (α : ℝ) (f : E → F) (xBar : E) : Prop :=
  0 < α ∧ ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 (f xBar),
    ∀ x ∈ U, ∀ r > (0 : ℝ), Metric.ball (f x) (α * r) ∩ V ⊆ f '' Metric.ball x r

theorem isLinearlyOpenAtRateAround_def (α : ℝ) (f : E → F) (xBar : E) :
    isLinearlyOpenAtRateAround α f xBar = (0 < α ∧ ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 (f xBar),
      ∀ x ∈ U, ∀ r > (0 : ℝ), Metric.ball (f x) (α * r) ∩ V ⊆ f '' Metric.ball x r) := by rfl

@[simp, grind =]
theorem isLinearlyOpenAtRateAround_iff {α : ℝ} {f : E → F} {xBar : E} :
    isLinearlyOpenAtRateAround α f xBar ↔ 0 < α ∧ ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 (f xBar),
      ∀ x ∈ U, ∀ r > (0 : ℝ), Metric.ball (f x) (α * r) ∩ V ⊆ f '' Metric.ball x r := Iff.rfl

/-- `f : E → F` is linearly open around `xBar` (`Pall2.tex:428`). -/
def isLinearlyOpenAround (f : E → F) (xBar : E) : Prop :=
  ∃ α : ℝ, isLinearlyOpenAtRateAround α f xBar

theorem isLinearlyOpenAround_def (f : E → F) (xBar : E) :
    isLinearlyOpenAround f xBar = ∃ α : ℝ, isLinearlyOpenAtRateAround α f xBar := by rfl

@[simp, grind =]
theorem isLinearlyOpenAround_iff {f : E → F} {xBar : E} :
    isLinearlyOpenAround f xBar ↔ ∃ α : ℝ, isLinearlyOpenAtRateAround α f xBar := Iff.rfl

/-- Exact linear openness bound $\mathrm{lop}(f; \bar x) \in [0, \infty]$ (`Pall2.tex:437-441`). -/
noncomputable def lopBound (f : E → F) (xBar : E) : ℝ≥0∞ :=
  sSup {q : ℝ≥0∞ | ∃ α : ℝ, isLinearlyOpenAtRateAround α f xBar ∧ q = ENNReal.ofReal α}

theorem lopBound_def (f : E → F) (xBar : E) :
    lopBound f xBar =
      sSup {q : ℝ≥0∞ | ∃ α : ℝ, isLinearlyOpenAtRateAround α f xBar ∧ q = ENNReal.ofReal α} := by
  rfl

/-- `f : E → F` is metrically regular with constant `κ > 0` around `xBar` (`Pall2.tex:461-467`),
using `Metric.infEDist` so empty fibers `f ⁻¹' {y}` have infinite distance. -/
def isMetricallyRegularWithConstantAround (κ : ℝ) (f : E → F) (xBar : E) : Prop :=
  0 < κ ∧ ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 (f xBar),
    ∀ x ∈ U, ∀ y ∈ V, Metric.infEDist x (f ⁻¹' {y}) ≤ ENNReal.ofReal κ * edist y (f x)

theorem isMetricallyRegularWithConstantAround_def (κ : ℝ) (f : E → F) (xBar : E) :
    isMetricallyRegularWithConstantAround κ f xBar = (0 < κ ∧ ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 (f xBar),
      ∀ x ∈ U, ∀ y ∈ V, Metric.infEDist x (f ⁻¹' {y}) ≤ ENNReal.ofReal κ * edist y (f x)) := by
  rfl

@[simp, grind =]
theorem isMetricallyRegularWithConstantAround_iff {κ : ℝ} {f : E → F} {xBar : E} :
    isMetricallyRegularWithConstantAround κ f xBar ↔ 0 < κ ∧ ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 (f xBar),
      ∀ x ∈ U, ∀ y ∈ V, Metric.infEDist x (f ⁻¹' {y}) ≤ ENNReal.ofReal κ * edist y (f x) :=
  Iff.rfl

/-- `f : E → F` is metrically regular around `xBar` (`Pall2.tex:461`). -/
def isMetricallyRegularAround (f : E → F) (xBar : E) : Prop :=
  ∃ κ : ℝ, isMetricallyRegularWithConstantAround κ f xBar

theorem isMetricallyRegularAround_def (f : E → F) (xBar : E) :
    isMetricallyRegularAround f xBar =
      ∃ κ : ℝ, isMetricallyRegularWithConstantAround κ f xBar := by rfl

@[simp, grind =]
theorem isMetricallyRegularAround_iff {f : E → F} {xBar : E} :
    isMetricallyRegularAround f xBar ↔ ∃ κ : ℝ, isMetricallyRegularWithConstantAround κ f xBar :=
  Iff.rfl

/-- Exact metric regularity bound $\mathrm{reg}(f; \bar x) \in [0, \infty]$
(`Pall2.tex:468-471`). -/
noncomputable def regBound (f : E → F) (xBar : E) : ℝ≥0∞ :=
  sInf {q : ℝ≥0∞ | ∃ κ : ℝ, isMetricallyRegularWithConstantAround κ f xBar ∧ q = ENNReal.ofReal κ}

theorem regBound_def (f : E → F) (xBar : E) :
    regBound f xBar = sInf {q : ℝ≥0∞ |
      ∃ κ : ℝ, isMetricallyRegularWithConstantAround κ f xBar ∧ q = ENNReal.ofReal κ} := by rfl

/-- `f : E → F` is locally Lipschitz with constant `ℓ ≥ 0` around `xBar` (`Pall2.tex:245-253`). -/
def isLocallyLipschitzWithAt (ℓ : ℝ) (f : E → F) (xBar : E) : Prop :=
  0 ≤ ℓ ∧ ∃ U ∈ 𝓝 xBar, ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖f x₁ - f x₂‖ ≤ ℓ * ‖x₁ - x₂‖

theorem isLocallyLipschitzWithAt_def (ℓ : ℝ) (f : E → F) (xBar : E) :
    isLocallyLipschitzWithAt ℓ f xBar = (0 ≤ ℓ ∧ ∃ U ∈ 𝓝 xBar,
      ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖f x₁ - f x₂‖ ≤ ℓ * ‖x₁ - x₂‖) := by rfl

@[simp, grind =]
theorem isLocallyLipschitzWithAt_iff {ℓ : ℝ} {f : E → F} {xBar : E} :
    isLocallyLipschitzWithAt ℓ f xBar ↔ 0 ≤ ℓ ∧ ∃ U ∈ 𝓝 xBar,
      ∀ x₁ ∈ U, ∀ x₂ ∈ U, ‖f x₁ - f x₂‖ ≤ ℓ * ‖x₁ - x₂‖ := Iff.rfl

/-- Exact local Lipschitz modulus $\mathrm{lip}(f; \bar x) \in [0, \infty]$ (`Pall2.tex:251-253`).
Non-locally-Lipschitz maps have `lipBound f xBar = ⊤`. -/
noncomputable def lipBound (f : E → F) (xBar : E) : ℝ≥0∞ :=
  sInf {q : ℝ≥0∞ | ∃ ℓ : ℝ, isLocallyLipschitzWithAt ℓ f xBar ∧ q = ENNReal.ofReal ℓ}

theorem lipBound_def (f : E → F) (xBar : E) :
    lipBound f xBar = sInf {q : ℝ≥0∞ |
      ∃ ℓ : ℝ, isLocallyLipschitzWithAt ℓ f xBar ∧ q = ENNReal.ofReal ℓ} := by rfl

/-- `h : E → F` is a strict `μ`-estimator of `f` at `xBar` (`Pall2.tex`, Definition 2.2
`\label{def:mestim}`). -/
def isStrictMuEstimator (μ : ℝ) (f h : E → F) (xBar : E) : Prop :=
  0 ≤ μ ∧ h xBar = f xBar ∧ lipBound (f - h) xBar ≤ ENNReal.ofReal μ

theorem isStrictMuEstimator_def (μ : ℝ) (f h : E → F) (xBar : E) :
    isStrictMuEstimator μ f h xBar =
      (0 ≤ μ ∧ h xBar = f xBar ∧ lipBound (f - h) xBar ≤ ENNReal.ofReal μ) := by rfl

@[simp, grind =]
theorem isStrictMuEstimator_iff {μ : ℝ} {f h : E → F} {xBar : E} :
    isStrictMuEstimator μ f h xBar ↔
      0 ≤ μ ∧ h xBar = f xBar ∧ lipBound (f - h) xBar ≤ ENNReal.ofReal μ := Iff.rfl

/-- `a : E → F` is a strict first-order approximation of `f` at `xBar` (`Pall2.tex`, Example
`\label{ex:strapprox}`, equation `\label{eq:defstrapprox}`). -/
def isStrictFirstOrderApprox (f a : E → F) (xBar : E) : Prop :=
  a xBar = f xBar ∧ lipBound (f - a) xBar = 0

theorem isStrictFirstOrderApprox_def (f a : E → F) (xBar : E) :
    isStrictFirstOrderApprox f a xBar = (a xBar = f xBar ∧ lipBound (f - a) xBar = 0) := by rfl

@[simp, grind =]
theorem isStrictFirstOrderApprox_iff {f a : E → F} {xBar : E} :
    isStrictFirstOrderApprox f a xBar ↔ a xBar = f xBar ∧ lipBound (f - a) xBar = 0 := Iff.rfl

/-- `h : E → F` has locally closed graph around `(xBar, h xBar)` (Dontchev–Rockafellar 3F.1,
hypothesis needed in `Pall2.tex` Proposition `\label{pro:lopenest}`). -/
def hasLocallyClosedGraphAt (h : E → F) (xBar : E) : Prop :=
  ∃ W ∈ 𝓝 (xBar, h xBar), IsClosed (SetValuedMap.graph (fun x ↦ {h x}) ∩ W)

theorem hasLocallyClosedGraphAt_def (h : E → F) (xBar : E) :
    hasLocallyClosedGraphAt h xBar =
      ∃ W ∈ 𝓝 (xBar, h xBar), IsClosed (SetValuedMap.graph (fun x ↦ {h x}) ∩ W) := by rfl

@[simp, grind =]
theorem hasLocallyClosedGraphAt_iff {h : E → F} {xBar : E} :
    hasLocallyClosedGraphAt h xBar ↔
      ∃ W ∈ 𝓝 (xBar, h xBar), IsClosed (SetValuedMap.graph (fun x ↦ {h x}) ∩ W) := Iff.rfl

end MetricBounds

/-! ### 2. Metric Injectivity and Strong Regularity -/

section MetricInjectivity

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- `f : E → F` is metrically injective with constant `β > 0` around `xBar` (`Pall2.tex:613-620`).
-/
def isMetricallyInjectiveWithAround (β : ℝ) (f : E → F) (xBar : E) : Prop :=
  0 < β ∧ ∃ δ > (0 : ℝ), ∀ x₁ ∈ Metric.closedBall xBar δ, ∀ x₂ ∈ Metric.closedBall xBar δ,
    β * ‖x₁ - x₂‖ ≤ ‖f x₁ - f x₂‖

theorem isMetricallyInjectiveWithAround_def (β : ℝ) (f : E → F) (xBar : E) :
    isMetricallyInjectiveWithAround β f xBar = (0 < β ∧ ∃ δ > (0 : ℝ),
      ∀ x₁ ∈ Metric.closedBall xBar δ, ∀ x₂ ∈ Metric.closedBall xBar δ,
        β * ‖x₁ - x₂‖ ≤ ‖f x₁ - f x₂‖) := by rfl

@[simp, grind =]
theorem isMetricallyInjectiveWithAround_iff {β : ℝ} {f : E → F} {xBar : E} :
    isMetricallyInjectiveWithAround β f xBar ↔ 0 < β ∧ ∃ δ > (0 : ℝ),
      ∀ x₁ ∈ Metric.closedBall xBar δ, ∀ x₂ ∈ Metric.closedBall xBar δ,
        β * ‖x₁ - x₂‖ ≤ ‖f x₁ - f x₂‖ := Iff.rfl

/-- `f : E → F` is metrically injective around `xBar` (`Pall2.tex`, Definition 2.3
`\label{def:minjproper}`). -/
def isMetricallyInjectiveAround (f : E → F) (xBar : E) : Prop :=
  ∃ β : ℝ, isMetricallyInjectiveWithAround β f xBar

theorem isMetricallyInjectiveAround_def (f : E → F) (xBar : E) :
    isMetricallyInjectiveAround f xBar = ∃ β : ℝ, isMetricallyInjectiveWithAround β f xBar := by
  rfl

@[simp, grind =]
theorem isMetricallyInjectiveAround_iff {f : E → F} {xBar : E} :
    isMetricallyInjectiveAround f xBar ↔ ∃ β : ℝ, isMetricallyInjectiveWithAround β f xBar :=
  Iff.rfl

/-- Exact metric injection bound $\mathrm{inj}(f; \bar x) \in [0, \infty]$ (`Pall2.tex:621-626`).
-/
noncomputable def injBound (f : E → F) (xBar : E) : ℝ≥0∞ :=
  sSup {q : ℝ≥0∞ | ∃ β : ℝ, isMetricallyInjectiveWithAround β f xBar ∧ q = ENNReal.ofReal β}

theorem injBound_def (f : E → F) (xBar : E) :
    injBound f xBar = sSup {q : ℝ≥0∞ |
      ∃ β : ℝ, isMetricallyInjectiveWithAround β f xBar ∧ q = ENNReal.ofReal β} := by rfl

/-- `f : E → F` is globally metrically injective with constant `β > 0` (`Pall2.tex:656, 687`). -/
def isGloballyMetricallyInjectiveWith (β : ℝ) (f : E → F) : Prop :=
  0 < β ∧ ∀ x₁ x₂ : E, β * ‖x₁ - x₂‖ ≤ ‖f x₁ - f x₂‖

theorem isGloballyMetricallyInjectiveWith_def (β : ℝ) (f : E → F) :
    isGloballyMetricallyInjectiveWith β f =
      (0 < β ∧ ∀ x₁ x₂ : E, β * ‖x₁ - x₂‖ ≤ ‖f x₁ - f x₂‖) := by rfl

@[simp, grind =]
theorem isGloballyMetricallyInjectiveWith_iff {β : ℝ} {f : E → F} :
    isGloballyMetricallyInjectiveWith β f ↔
      0 < β ∧ ∀ x₁ x₂ : E, β * ‖x₁ - x₂‖ ≤ ‖f x₁ - f x₂‖ := Iff.rfl

/-- Global metric injection bound $\mathrm{inj}(f) \in [0, \infty]$ (`Pall2.tex:693`). -/
noncomputable def globalInjBound (f : E → F) : ℝ≥0∞ :=
  sSup {q : ℝ≥0∞ | ∃ β : ℝ, isGloballyMetricallyInjectiveWith β f ∧ q = ENNReal.ofReal β}

theorem globalInjBound_def (f : E → F) :
    globalInjBound f = sSup {q : ℝ≥0∞ |
      ∃ β : ℝ, isGloballyMetricallyInjectiveWith β f ∧ q = ENNReal.ofReal β} := by rfl

/-- `f : E → F` is strongly metrically regular (strongly regular) around `xBar` (`Pall2.tex`,
Definition 2.4 `\label{def:strreg}`). -/
def isStronglyRegularAround (f : E → F) (xBar : E) : Prop :=
  isMetricallyRegularAround f xBar ∧
    ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 (f xBar), ∀ y ∈ V, ∃! x ∈ U, f x = y

theorem isStronglyRegularAround_def (f : E → F) (xBar : E) :
    isStronglyRegularAround f xBar = (isMetricallyRegularAround f xBar ∧
      ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 (f xBar), ∀ y ∈ V, ∃! x ∈ U, f x = y) := by rfl

@[simp, grind =]
theorem isStronglyRegularAround_iff {f : E → F} {xBar : E} :
    isStronglyRegularAround f xBar ↔ isMetricallyRegularAround f xBar ∧
      ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 (f xBar), ∀ y ∈ V, ∃! x ∈ U, f x = y := Iff.rfl

end MetricInjectivity

/-! ### 3. Metric API Lemmas and Equivalence with `VariationalAnalysis` -/

section MetricAPIs

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

lemma coveringAt_pos {α : ℝ} {f : E → F} {x : E} (h : coveringAt α f x) : 0 < α := h.1

lemma coveringAt_mono {α α' : ℝ} {f : E → F} {x : E} (h : coveringAt α f x) (hα' : 0 < α')
    (hle : α' ≤ α) : coveringAt α' f x := by
  refine ⟨hα', fun ε hε ↦ ?_⟩
  obtain ⟨r, hr, hcov⟩ := h.2 ε hε
  exact ⟨r, hr, (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hle hr.1.le)).trans hcov⟩

lemma ofReal_le_covBound {α : ℝ} {f : E → F} {x : E} (h : coveringAt α f x) :
    ENNReal.ofReal α ≤ covBound f x :=
  le_sSup ⟨α, h, rfl⟩

lemma coveringAt_of_lt_covBound {α : ℝ} {f : E → F} {x : E} (hα : 0 < α)
    (hlt : ENNReal.ofReal α < covBound f x) : coveringAt α f x := by
  obtain ⟨_, ⟨β, hβ, rfl⟩, hq⟩ := lt_sSup_iff.mp hlt
  exact coveringAt_mono hβ hα ((ENNReal.ofReal_lt_ofReal_iff hβ.1).mp hq).le

lemma covBound_pos_iff (f : E → F) (x : E) :
    0 < covBound f x ↔ ∃ α : ℝ, coveringAt α f x := by
  refine ⟨fun h ↦ ?_, fun ⟨α, hα⟩ ↦
    (ENNReal.ofReal_pos.mpr hα.1).trans_le (ofReal_le_covBound hα)⟩
  obtain ⟨_, ⟨α, hα, rfl⟩, _⟩ := lt_sSup_iff.mp h
  exact ⟨α, hα⟩

lemma isAlphaCovering.coveringAt {α : ℝ} {f : E → F} (h : isAlphaCovering α f) (x : E) :
    coveringAt α f x :=
  ⟨h.1, fun ε hε ↦ ⟨ε, ⟨hε, le_rfl⟩, h.2 x hε.le⟩⟩

lemma isLinearlyOpenAtRateAround_pos {α : ℝ} {f : E → F} {xBar : E}
    (h : isLinearlyOpenAtRateAround α f xBar) : 0 < α := h.1

lemma isLinearlyOpenAtRateAround_mono_rate {α α' : ℝ} {f : E → F} {xBar : E}
    (h : isLinearlyOpenAtRateAround α f xBar) (hα' : 0 < α') (hle : α' ≤ α) :
    isLinearlyOpenAtRateAround α' f xBar := by
  obtain ⟨_, U, hU, V, hV, hopen⟩ := h
  refine ⟨hα', U, hU, V, hV, fun x hx r hr ↦ ?_⟩
  exact (inter_subset_inter_left V (ball_subset_ball (mul_le_mul_of_nonneg_right hle hr.le))).trans
    (hopen x hx r hr)

lemma ofReal_le_lopBound {α : ℝ} {f : E → F} {xBar : E}
    (h : isLinearlyOpenAtRateAround α f xBar) : ENNReal.ofReal α ≤ lopBound f xBar :=
  le_sSup ⟨α, h, rfl⟩

lemma isLinearlyOpenAtRateAround_of_lt_lopBound {α : ℝ} {f : E → F} {xBar : E}
    (hα : 0 < α) (hlt : ENNReal.ofReal α < lopBound f xBar) :
    isLinearlyOpenAtRateAround α f xBar := by
  obtain ⟨_, ⟨β, hβ, rfl⟩, hq⟩ := lt_sSup_iff.mp hlt
  exact isLinearlyOpenAtRateAround_mono_rate hβ hα ((ENNReal.ofReal_lt_ofReal_iff hβ.1).mp hq).le

lemma lopBound_eq_sSup_surModulus (f : E → F) (xBar : E) :
    lopBound f xBar = sSup {q : ℝ≥0∞ | ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 (f xBar),
      q = VariationalAnalysis.surModulus (fun _ ↦ ⊤) (fun x ↦ {f x}) U V} := by
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨α, ⟨hα, U, hU, V, hV, hopen⟩, rfl⟩
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    rcases eq_or_ne c 0 with rfl | hc0; · exact zero_le
    have hc_lt : c.toReal < α :=
      (ENNReal.ofReal_lt_ofReal_iff hα).mp (by rwa [ENNReal.ofReal_toReal hc.ne_top])
    have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hc.ne_top
    rw [← ENNReal.ofReal_toReal hc.ne_top]
    refine le_trans (VariationalAnalysis.ofReal_le_surModulus_of_isGammaLinearlyOpenAtRate ?_)
      (le_sSup ⟨U, hU, V, hV, rfl⟩)
    refine ⟨hc_pos, fun x hx v hv t _ y ⟨hyB, hyV⟩ ↦ ?_⟩
    rw [mem_singleton_iff.mp hv] at hyB
    rcases lt_or_ge t 0 with ht | ht
    · rw [closedBall_eq_empty.mpr (mul_neg_of_pos_of_neg hc_pos ht)] at hyB; exact False.elim hyB
    · rcases eq_or_lt_of_le ht with rfl | ht_pos
      · rw [mul_zero, mem_closedBall] at hyB
        exact SetValuedMap.mem_image_iff.mpr
          ⟨x, mem_closedBall_self le_rfl, dist_le_zero.mp hyB⟩
      · have hyB' : y ∈ Metric.ball (f x) (α * t) := mem_ball.mpr <|
          (mem_closedBall.mp hyB).trans_lt (mul_lt_mul_of_pos_right hc_lt ht_pos)
        obtain ⟨z, hzB, hfz⟩ := hopen x hx t ht_pos ⟨hyB', hyV⟩
        exact SetValuedMap.mem_image_iff.mpr ⟨z, ball_subset_closedBall hzB, hfz.symm⟩
  · rintro _ ⟨U, hU, V, hV, rfl⟩
    refine sSup_le ?_; rintro _ ⟨r, hr, rfl⟩
    refine ofReal_le_lopBound ⟨hr.pos, U, hU, V, hV, fun x hx t ht y ⟨hyB, hyV⟩ ↦ ?_⟩
    rcases eq_or_ne y (f x) with rfl | _
    · exact ⟨x, mem_ball_self ht, rfl⟩
    · let t' : ℝ := dist y (f x) / r
      have ht' : t' < t := (div_lt_iff₀' hr.pos).mpr (mem_ball.mp hyB)
      have hyB' : y ∈ Metric.closedBall (f x) (r * t') := by
        rw [mem_closedBall, mul_div_cancel₀ _ hr.pos.ne']
      obtain ⟨z, hzB, hfz⟩ := SetValuedMap.mem_image_iff.mp
        (hr.2 x hx (f x) rfl t' ENNReal.ofReal_lt_top ⟨hyB', hyV⟩)
      exact ⟨z, mem_ball.mpr ((mem_closedBall.mp hzB).trans_lt ht'),
        (mem_singleton_iff.mp hfz).symm⟩

lemma regBound_eq_sInf_regModulus (f : E → F) (xBar : E) :
    regBound f xBar = sInf {q : ℝ≥0∞ | ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 (f xBar),
      q = VariationalAnalysis.regModulus (fun _ ↦ ⊤) (fun x ↦ {f x}) U V} := by
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨U, hU, V, hV, rfl⟩; refine le_sInf ?_; rintro _ ⟨κ, hκ, rfl⟩
    refine sInf_le ⟨κ, ⟨hκ.pos, U, hU, V, hV, fun x hx y hy ↦ ?_⟩, rfl⟩
    have hinv : SetValuedMap.inv (fun z ↦ ({f z} : Set F)) y = f ⁻¹' {y} := by
      ext z; simp [eq_comm]
    have heq : Metric.infEDist y ({f x} : Set F) = edist y (f x) := by simp
    have hlt : ENNReal.ofReal κ * Metric.infEDist y ({f x} : Set F) <
        (fun _ : E ↦ (⊤ : ℝ≥0∞)) x :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simpa [heq] using edist_lt_top y (f x))
    rw [← hinv, ← heq]; exact hκ.2 x hx y hy hlt
  · rintro _ ⟨κ, ⟨hκ, U, hU, V, hV, hreg⟩, rfl⟩
    have hinv (y : F) : SetValuedMap.inv (fun z ↦ ({f z} : Set F)) y = f ⁻¹' {y} := by
      ext z; simp [eq_comm]
    have hrm : VariationalAnalysis.IsGammaMetricallyRegularWithConstant
        (fun _ ↦ ⊤) (fun x ↦ {f x}) U V κ := by
      refine ⟨hκ, fun x hx y hy _ ↦ ?_⟩
      have heq : Metric.infEDist y ({f x} : Set F) = edist y (f x) := by simp
      rw [hinv, heq]; exact hreg x hx y hy
    have hmem : VariationalAnalysis.regModulus (fun _ ↦ ⊤) (fun x ↦ {f x}) U V ∈
        {q : ℝ≥0∞ | ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 (f xBar),
          q = VariationalAnalysis.regModulus (fun _ ↦ ⊤) (fun x ↦ {f x}) U V} :=
      ⟨U, hU, V, hV, rfl⟩
    exact (sInf_le hmem).trans (VariationalAnalysis.regModulus_le_ofReal hrm)

/-- Equivalence `regBound f xBar = (lopBound f xBar)⁻¹` (`Pall2.tex` `\label{eq:lopregrel}`). -/
theorem regBound_eq_inv_lopBound (f : E → F) (xBar : E) :
    regBound f xBar = (lopBound f xBar)⁻¹ := by
  rw [regBound_eq_sInf_regModulus, lopBound_eq_sSup_surModulus]
  refine le_antisymm ?_ ?_
  · rw [ENNReal.le_inv_iff_le_inv]; refine sSup_le ?_; rintro _ ⟨U, hU, V, hV, rfl⟩
    rw [ENNReal.le_inv_iff_le_inv, ← VariationalAnalysis.regModulus_eq_inv_surModulus]
    exact sInf_le ⟨U, hU, V, hV, rfl⟩
  · refine le_sInf ?_; rintro _ ⟨U, hU, V, hV, rfl⟩
    rw [VariationalAnalysis.regModulus_eq_inv_surModulus, ENNReal.inv_le_inv]
    exact le_sSup ⟨U, hU, V, hV, rfl⟩

/-- Product relation $\mathrm{lop}(f; \bar x) \cdot \mathrm{reg}(f; \bar x) = 1$ with
$0 \cdot \infty = 1$ (`Pall2.tex`, equation `\label{eq:lopregrel}`). -/
theorem lopBound_mul_regBound_eq_one (f : E → F) (xBar : E) :
    VariationalAnalysis.mulWithZeroTopOne (lopBound f xBar) (regBound f xBar) = 1 := by
  rw [regBound_eq_inv_lopBound, VariationalAnalysis.mulWithZeroTopOne_self_inv]

lemma lopBound_pos_iff (f : E → F) (xBar : E) :
    0 < lopBound f xBar ↔ isLinearlyOpenAround f xBar := by
  refine ⟨fun h ↦ ?_, fun ⟨α, hα⟩ ↦
    (ENNReal.ofReal_pos.mpr hα.1).trans_le (ofReal_le_lopBound hα)⟩
  obtain ⟨_, ⟨α, hα, rfl⟩, _⟩ := lt_sSup_iff.mp h
  exact ⟨α, hα⟩

lemma isLinearlyOpenAround_iff_isMetricallyRegularAround (f : E → F) (xBar : E) :
    isLinearlyOpenAround f xBar ↔ isMetricallyRegularAround f xBar := by
  rw [← lopBound_pos_iff]
  constructor
  · intro h
    obtain ⟨U, hU, V, hV, hs⟩ : ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 (f xBar),
        0 < VariationalAnalysis.surModulus (fun _ ↦ ⊤) (fun x ↦ {f x}) U V := by
      rw [lopBound_eq_sSup_surModulus] at h
      obtain ⟨_, ⟨U, hU, V, hV, rfl⟩, hpos⟩ := lt_sSup_iff.mp h; exact ⟨U, hU, V, hV, hpos⟩
    obtain ⟨κ, hκ⟩ := VariationalAnalysis.isGammaLinearlyOpen_iff_isGammaMetricallyRegular.mp
      (VariationalAnalysis.surModulus_pos_iff.mp hs)
    refine ⟨κ, hκ.pos, U, hU, V, hV, fun x hx y hy ↦ ?_⟩
    have hlt : ENNReal.ofReal κ * Metric.infEDist y ({f x} : Set F) <
        (fun _ : E ↦ (⊤ : ℝ≥0∞)) x :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simpa using edist_lt_top y (f x))
    have hinv : SetValuedMap.inv (fun z ↦ ({f z} : Set F)) y = f ⁻¹' {y} := by
      ext z; simp [eq_comm]
    simpa [hinv] using hκ.2 x hx y hy hlt
  · rintro ⟨κ, hκ, U, hU, V, hV, hreg⟩
    have hinv (y : F) : SetValuedMap.inv (fun z ↦ ({f z} : Set F)) y = f ⁻¹' {y} := by
      ext z; simp [eq_comm]
    have hsur : 0 < VariationalAnalysis.surModulus (fun _ ↦ ⊤) (fun x ↦ {f x}) U V :=
      VariationalAnalysis.surModulus_pos_iff.mpr
        (VariationalAnalysis.isGammaLinearlyOpen_iff_isGammaMetricallyRegular.mpr
          ⟨κ, ⟨hκ, fun x hx y hy _ ↦ by simpa [hinv] using hreg x hx y hy⟩⟩)
    rw [lopBound_eq_sSup_surModulus]; exact hsur.trans_le (le_sSup ⟨U, hU, V, hV, rfl⟩)

lemma isMetricallyRegularWithConstantAround_pos {κ : ℝ} {f : E → F} {xBar : E}
    (h : isMetricallyRegularWithConstantAround κ f xBar) : 0 < κ := h.1

lemma isMetricallyRegularWithConstantAround_mono {κ κ' : ℝ} {f : E → F} {xBar : E}
    (h : isMetricallyRegularWithConstantAround κ f xBar) (hle : κ ≤ κ') :
    isMetricallyRegularWithConstantAround κ' f xBar := by
  obtain ⟨hκ, U, hU, V, hV, hreg⟩ := h
  refine ⟨hκ.trans_le hle, U, hU, V, hV, fun x hx y hy ↦ (hreg x hx y hy).trans ?_⟩
  gcongr

lemma regBound_le_ofReal {κ : ℝ} {f : E → F} {xBar : E}
    (h : isMetricallyRegularWithConstantAround κ f xBar) : regBound f xBar ≤ ENNReal.ofReal κ :=
  sInf_le ⟨κ, h, rfl⟩

lemma isMetricallyRegularWithConstantAround_of_regBound_lt {κ : ℝ} {f : E → F} {xBar : E}
    (_hκ : 0 < κ) (hlt : regBound f xBar < ENNReal.ofReal κ) :
    isMetricallyRegularWithConstantAround κ f xBar := by
  obtain ⟨_, ⟨κ', hκ', rfl⟩, hq⟩ := sInf_lt_iff.mp hlt
  have hlt' : κ' < κ := by
    by_contra! hle
    exact (hq.trans_le (ENNReal.ofReal_le_ofReal hle)).false
  exact isMetricallyRegularWithConstantAround_mono hκ' hlt'.le

lemma isLocallyLipschitzWithAt_nonneg {ℓ : ℝ} {f : E → F} {xBar : E}
    (h : isLocallyLipschitzWithAt ℓ f xBar) : 0 ≤ ℓ := h.1

lemma isLocallyLipschitzWithAt_mono {ℓ ℓ' : ℝ} {f : E → F} {xBar : E}
    (h : isLocallyLipschitzWithAt ℓ f xBar) (hle : ℓ ≤ ℓ') :
    isLocallyLipschitzWithAt ℓ' f xBar :=
  ⟨h.1.trans hle, let ⟨U, hU, hlip⟩ := h.2
    ⟨U, hU, fun x₁ hx₁ x₂ hx₂ ↦ (hlip x₁ hx₁ x₂ hx₂).trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩⟩

lemma isLocallyLipschitzWithAt_iff_closedBall {ℓ : ℝ} {f : E → F} {xBar : E} :
    isLocallyLipschitzWithAt ℓ f xBar ↔ 0 ≤ ℓ ∧ ∃ δ > (0 : ℝ),
      ∀ x₁ ∈ Metric.closedBall xBar δ, ∀ x₂ ∈ Metric.closedBall xBar δ,
        ‖f x₁ - f x₂‖ ≤ ℓ * ‖x₁ - x₂‖ := by
  refine and_congr_right fun _ ↦ ⟨fun ⟨U, hU, hlip⟩ ↦ ?_, fun ⟨δ, hδ, hlip⟩ ↦
    ⟨Metric.closedBall xBar δ, Metric.closedBall_mem_nhds xBar hδ, hlip⟩⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨δ / 2, half_pos hδ, fun x₁ hx₁ x₂ hx₂ ↦
    hlip x₁ (hsub (Metric.closedBall_subset_ball (half_lt_self hδ) hx₁))
      x₂ (hsub (Metric.closedBall_subset_ball (half_lt_self hδ) hx₂))⟩

lemma isLocallyLipschitzWithAt_congr_add_const {ℓ : ℝ} {f : E → F} (c : F) {xBar : E} :
    isLocallyLipschitzWithAt ℓ (fun x ↦ f x + c) xBar ↔ isLocallyLipschitzWithAt ℓ f xBar := by
  simp only [isLocallyLipschitzWithAt_iff, add_sub_add_right_eq_sub]

lemma isLocallyLipschitzWithAt_zero_add_const (c : F) (xBar : E) :
    isLocallyLipschitzWithAt 0 (fun _ : E ↦ c) xBar :=
  ⟨le_rfl, Set.univ, Filter.univ_mem, fun _ _ _ _ ↦ by simp⟩

lemma lipBound_le_ofReal {ℓ : ℝ} {f : E → F} {xBar : E}
    (h : isLocallyLipschitzWithAt ℓ f xBar) : lipBound f xBar ≤ ENNReal.ofReal ℓ :=
  sInf_le ⟨ℓ, h, rfl⟩

lemma isLocallyLipschitzWithAt_of_lipBound_lt {ℓ : ℝ} {f : E → F} {xBar : E}
    (_hℓ : 0 ≤ ℓ) (hlt : lipBound f xBar < ENNReal.ofReal ℓ) :
    isLocallyLipschitzWithAt ℓ f xBar := by
  obtain ⟨_, ⟨ℓ', hℓ', rfl⟩, hq⟩ := sInf_lt_iff.mp hlt
  have hlt' : ℓ' < ℓ := by
    by_contra! hle
    exact (hq.trans_le (ENNReal.ofReal_le_ofReal hle)).false
  exact isLocallyLipschitzWithAt_mono hℓ' hlt'.le

lemma lipBound_lt_top_iff {f : E → F} {xBar : E} :
    lipBound f xBar < ⊤ ↔ ∃ ℓ : ℝ, isLocallyLipschitzWithAt ℓ f xBar := by
  refine ⟨fun h ↦ ?_, fun ⟨ℓ, hℓ⟩ ↦ (lipBound_le_ofReal hℓ).trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨_, ⟨ℓ, hℓ, rfl⟩, _⟩ := sInf_lt_iff.mp h; exact ⟨ℓ, hℓ⟩

lemma lipBound_eq_top_iff {f : E → F} {xBar : E} :
    lipBound f xBar = ⊤ ↔ ¬ ∃ ℓ : ℝ, isLocallyLipschitzWithAt ℓ f xBar := by
  rw [← lipBound_lt_top_iff, lt_top_iff_ne_top, not_not]

lemma lipBound_eq_zero_iff {f : E → F} {xBar : E} :
    lipBound f xBar = 0 ↔ ∀ ε > (0 : ℝ), isLocallyLipschitzWithAt ε f xBar := by
  refine ⟨fun h ε hε ↦ isLocallyLipschitzWithAt_of_lipBound_lt hε.le ?_, fun h ↦ ?_⟩
  · rw [h]; exact ENNReal.ofReal_pos.mpr hε
  · refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_) zero_le
    rcases eq_or_ne c ⊤ with rfl | hc_top
    · exact le_top
    · have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hc_top
      exact (lipBound_le_ofReal (h c.toReal hc_pos)).trans (by rw [ENNReal.ofReal_toReal hc_top])

lemma lipBound_const (c : F) (xBar : E) : lipBound (fun _ : E ↦ c) xBar = 0 :=
  lipBound_eq_zero_iff.mpr fun _ hε ↦
    isLocallyLipschitzWithAt_mono (isLocallyLipschitzWithAt_zero_add_const c xBar) hε.le

lemma lipBound_congr_add_const (f : E → F) (c : F) (xBar : E) :
    lipBound (fun x ↦ f x + c) xBar = lipBound f xBar := by
  simp only [lipBound_def, isLocallyLipschitzWithAt_congr_add_const]

lemma continuousOn_nhds_of_isLocallyLipschitzWithAt {ℓ : ℝ} {f : E → F} {xBar : E}
    (h : isLocallyLipschitzWithAt ℓ f xBar) : ∃ U ∈ 𝓝 xBar, ContinuousOn f U := by
  obtain ⟨hℓ, U, hU, hlip⟩ := h
  refine ⟨U, hU, Metric.continuousOn_iff.mpr fun x hx ε hε ↦ ?_⟩
  refine ⟨ε / (ℓ + 1), div_pos hε (by linarith), fun y hy hxy ↦ ?_⟩
  rw [dist_eq_norm] at hxy ⊢
  calc ‖f y - f x‖ ≤ ℓ * ‖y - x‖ := hlip y hy x hx
    _ ≤ (ℓ + 1) * ‖y - x‖ := by gcongr; linarith
    _ < (ℓ + 1) * (ε / (ℓ + 1)) := mul_lt_mul_of_pos_left hxy (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

lemma continuousAt_of_isLocallyLipschitzWithAt {ℓ : ℝ} {f : E → F} {xBar : E}
    (h : isLocallyLipschitzWithAt ℓ f xBar) : ContinuousAt f xBar :=
  let ⟨_, hU, hc⟩ := continuousOn_nhds_of_isLocallyLipschitzWithAt h; hc.continuousAt hU

lemma isLocallyLipschitzWithAt_sub_triangle {ℓ₁ ℓ₂ : ℝ} {f g : E → F} {xBar : E}
    (hf : isLocallyLipschitzWithAt ℓ₁ f xBar) (hg : isLocallyLipschitzWithAt ℓ₂ g xBar) :
    isLocallyLipschitzWithAt (ℓ₁ + ℓ₂) (f - g) xBar := by
  obtain ⟨h1, U₁, hU₁, hl₁⟩ := hf; obtain ⟨h2, U₂, hU₂, hl₂⟩ := hg
  refine ⟨add_nonneg h1 h2, U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, fun x hx y hy ↦ ?_⟩
  calc ‖(f - g) x - (f - g) y‖
      = ‖(f x - f y) - (g x - g y)‖ := by simp only [Pi.sub_apply]; abel_nf
    _ ≤ ‖f x - f y‖ + ‖g x - g y‖ := norm_sub_le _ _
    _ ≤ ℓ₁ * ‖x - y‖ + ℓ₂ * ‖x - y‖ := add_le_add (hl₁ x hx.1 y hy.1) (hl₂ x hx.2 y hy.2)
    _ = (ℓ₁ + ℓ₂) * ‖x - y‖ := by ring

lemma lipBound_sub_le_add (f g : E → F) (xBar : E) :
    lipBound (f - g) xBar ≤ lipBound f xBar + lipBound g xBar := by
  rcases eq_or_ne (lipBound f xBar) ⊤ with hf | hf
  · simp [hf]
  rcases eq_or_ne (lipBound g xBar) ⊤ with hg | hg
  · simp [hg]
  refine le_of_forall_gt_imp_ge_of_dense fun c hlt ↦ ?_
  rcases eq_or_ne c ⊤ with rfl | hc
  · exact le_top
  have hreal : (lipBound f xBar).toReal + (lipBound g xBar).toReal < c.toReal := by
    rw [← ENNReal.toReal_add hf hg]
    exact (ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.mpr ⟨hf, hg⟩) hc).mpr hlt
  set δ : ℝ := (c.toReal - ((lipBound f xBar).toReal + (lipBound g xBar).toReal)) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hl1 : isLocallyLipschitzWithAt ((lipBound f xBar).toReal + δ) f xBar := by
    refine isLocallyLipschitzWithAt_of_lipBound_lt (by positivity) ?_
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hδ.le, ENNReal.ofReal_toReal hf]
    exact ENNReal.lt_add_right hf (ENNReal.ofReal_pos.mpr hδ).ne'
  have hl2 : isLocallyLipschitzWithAt ((lipBound g xBar).toReal + δ) g xBar := by
    refine isLocallyLipschitzWithAt_of_lipBound_lt (by positivity) ?_
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hδ.le, ENNReal.ofReal_toReal hg]
    exact ENNReal.lt_add_right hg (ENNReal.ofReal_pos.mpr hδ).ne'
  refine (lipBound_le_ofReal (isLocallyLipschitzWithAt_sub_triangle hl1 hl2)).trans ?_
  rw [← ENNReal.ofReal_toReal hc]
  exact ENNReal.ofReal_le_ofReal (by dsimp [δ]; linarith)

lemma isStrictFirstOrderApprox.isStrictMuEstimator {f a : E → F} {xBar : E}
    (ha : isStrictFirstOrderApprox f a xBar) {μ : ℝ} (hμ : 0 ≤ μ) :
    isStrictMuEstimator μ f a xBar :=
  ⟨hμ, ha.1, by simp [ha.2]⟩

lemma hasLocallyClosedGraphAt_of_continuousOn_nhds {h : E → F} {xBar : E} {U : Set E}
    (hU : U ∈ 𝓝 xBar) (hc : ContinuousOn h U) : hasLocallyClosedGraphAt h xBar := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  let W : Set (E × F) := Metric.closedBall xBar (r / 2) ×ˢ Set.univ
  have hW : W ∈ 𝓝 (xBar, h xBar) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Metric.closedBall_mem_nhds xBar (half_pos hr)) univ_mem
  refine ⟨W, hW, ?_⟩
  rw [← isSeqClosed_iff_isClosed]
  intro p q hp hlim
  have h1 : ∀ n, p n ∈ SetValuedMap.graph (fun x ↦ {h x}) ∩ W := hp
  have hp1 : ∀ n, (p n).1 ∈ Metric.closedBall xBar (r / 2) := fun n ↦ (h1 n).2.1
  have hp2 : ∀ n, (p n).2 = h (p n).1 := fun n ↦ mem_singleton_iff.mp (h1 n).1
  have hq1 : q.1 ∈ Metric.closedBall xBar (r / 2) :=
    Metric.isClosed_closedBall.mem_of_tendsto ((continuous_fst.tendsto q).comp hlim)
      (.of_forall hp1)
  have hsub : Metric.closedBall xBar (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hcont_lim : Tendsto (fun n ↦ h (p n).1) atTop (𝓝 (h q.1)) :=
    (hc.continuousWithinAt (hsub hq1)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_fst.tendsto q).comp hlim) (.of_forall fun n ↦ hsub (hp1 n)))
  have hq2 : q.2 = h q.1 := tendsto_nhds_unique
    (((continuous_snd.tendsto q).comp hlim).congr fun n ↦ hp2 n) hcont_lim
  exact ⟨hq2, hq1, trivial⟩

lemma isMetricallyInjectiveWithAround_pos {β : ℝ} {f : E → F} {xBar : E}
    (h : isMetricallyInjectiveWithAround β f xBar) : 0 < β := h.1

lemma isMetricallyInjectiveWithAround_mono {β β' : ℝ} {f : E → F} {xBar : E}
    (h : isMetricallyInjectiveWithAround β f xBar) (hβ' : 0 < β') (hle : β' ≤ β) :
    isMetricallyInjectiveWithAround β' f xBar := by
  obtain ⟨_, δ, hδ, hinj⟩ := h
  refine ⟨hβ', δ, hδ, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans (hinj x₁ hx₁ x₂ hx₂)

lemma ofReal_le_injBound {β : ℝ} {f : E → F} {xBar : E}
    (h : isMetricallyInjectiveWithAround β f xBar) : ENNReal.ofReal β ≤ injBound f xBar :=
  le_sSup ⟨β, h, rfl⟩

lemma isMetricallyInjectiveWithAround_of_lt_injBound {β : ℝ} {f : E → F} {xBar : E}
    (hβ : 0 < β) (hlt : ENNReal.ofReal β < injBound f xBar) :
    isMetricallyInjectiveWithAround β f xBar := by
  obtain ⟨_, ⟨β', hβ', rfl⟩, hq⟩ := lt_sSup_iff.mp hlt
  exact isMetricallyInjectiveWithAround_mono hβ' hβ ((ENNReal.ofReal_lt_ofReal_iff hβ'.1).mp hq).le

lemma injBound_pos_iff (f : E → F) (xBar : E) :
    0 < injBound f xBar ↔ isMetricallyInjectiveAround f xBar := by
  refine ⟨fun h ↦ ?_, fun ⟨β, hβ⟩ ↦
    (ENNReal.ofReal_pos.mpr hβ.1).trans_le (ofReal_le_injBound hβ)⟩
  obtain ⟨_, ⟨β, hβ, rfl⟩, _⟩ := lt_sSup_iff.mp h
  exact ⟨β, hβ⟩

lemma ofReal_le_globalInjBound {β : ℝ} {f : E → F}
    (h : isGloballyMetricallyInjectiveWith β f) : ENNReal.ofReal β ≤ globalInjBound f :=
  le_sSup ⟨β, h, rfl⟩

lemma isGloballyMetricallyInjectiveWith.isMetricallyInjectiveWithAround {β : ℝ} {f : E → F}
    (h : isGloballyMetricallyInjectiveWith β f) (xBar : E) :
    isMetricallyInjectiveWithAround β f xBar :=
  ⟨h.1, 1, zero_lt_one, fun x₁ _ x₂ _ ↦ h.2 x₁ x₂⟩

lemma globalInjBound_le_injBound (f : E → F) (xBar : E) :
    globalInjBound f ≤ injBound f xBar := by
  refine sSup_le ?_
  rintro _ ⟨β, hβ, rfl⟩
  exact ofReal_le_injBound (hβ.isMetricallyInjectiveWithAround xBar)

end MetricAPIs

/-! ### 4. Hörmander Quotient, Minkowski Duality, and $\stardif$-Coquasiderivative -/

section HormanderAndCoquasiderivative

/-- Positive homogeneity of a mapping `h : E → F` (`Pall2.tex:713, 1394`). -/
def isPositivelyHomogeneous {E F : Type*} [SMul ℝ E] [SMul ℝ F] (h : E → F) : Prop :=
  ∀ (lam : ℝ), 0 ≤ lam → ∀ x : E, h (lam • x) = lam • h x

theorem isPositivelyHomogeneous_def {E F : Type*} [SMul ℝ E] [SMul ℝ F] (h : E → F) :
    isPositivelyHomogeneous h = ∀ (lam : ℝ), 0 ≤ lam → ∀ x : E, h (lam • x) = lam • h x := by rfl

@[simp, grind =]
theorem isPositivelyHomogeneous_iff {E F : Type*} [SMul ℝ E] [SMul ℝ F] {h : E → F} :
    isPositivelyHomogeneous h ↔ ∀ (lam : ℝ), 0 ≤ lam → ∀ x : E, h (lam • x) = lam • h x :=
  Iff.rfl

/-- For normed vector spaces, positive homogeneity on `0 < lam` is equivalent to `0 ≤ lam`. -/
lemma isPositivelyHomogeneous_iff_pos {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h : E → F} :
    isPositivelyHomogeneous h ↔ ∀ (lam : ℝ), 0 < lam → ∀ x : E, h (lam • x) = lam • h x := by
  refine ⟨fun hp lam hlam x ↦ hp lam hlam.le x, fun hp lam hlam x ↦ ?_⟩
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · have h2 := hp 2 (by norm_num) 0
    simp only [smul_zero] at h2
    have h0 : h 0 = 0 := by
      rw [← sub_eq_zero, show h 0 - 0 = (2 : ℝ) • h 0 - h 0 by module]
      have : h 0 = (2 : ℝ) • h 0 := h2
      rw [← this, sub_self]
    simp [h0]
  · exact hp lam hpos x

/-- Hörmander equivalence relation $(A, B) \sim (C, D) \iff A + D = B + C$ on
`ConvexBody E × ConvexBody E` (`Pall2.tex:1287-1291`). -/
@[expose] def hormanderSetoid (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] :
    Setoid (ConvexBody E × ConvexBody E) where
  r p q := p.1 + q.2 = p.2 + q.1
  iseqv :=
    { refl := fun p ↦ add_comm p.1 p.2
      symm := fun {p q} h ↦ by rw [add_comm q.1 p.2, ← h, add_comm p.1 q.2]
      trans := fun {p q r} hpq hqr ↦ by
        refine (ConvexBody.add_right_cancel_iff (C := q.2)).mp ?_
        calc p.1 + r.2 + q.2 = (p.1 + q.2) + r.2 := by ac_rfl
          _ = (p.2 + q.1) + r.2 := by rw [hpq]
          _ = p.2 + (q.1 + r.2) := by ac_rfl
          _ = p.2 + (q.2 + r.1) := by rw [hqr]
          _ = p.2 + r.1 + q.2 := by ac_rfl }

/-- The Hörmander quotient space $\mathcal{K}(E)^2 /_\sim$ (`Pall2.tex:1292-1303`). -/
@[expose] def HormanderQuotient (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] : Type _ :=
  Quotient (hormanderSetoid E)

section HormanderAPI

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- Canonical quotient map `[(A, B)]_~` into `HormanderQuotient E`. -/
@[expose] def mkHormander (A B : ConvexBody E) : HormanderQuotient E :=
  Quotient.mk (hormanderSetoid E) (A, B)

theorem mkHormander_def (A B : ConvexBody E) :
    mkHormander A B = Quotient.mk (hormanderSetoid E) (A, B) := by rfl

@[simp, grind =]
theorem mkHormander_eq_iff {A B C D : ConvexBody E} :
    mkHormander A B = mkHormander C D ↔ A + D = B + C :=
  Quotient.eq (r := hormanderSetoid E)

theorem hormanderQuotient_ind {motive : HormanderQuotient E → Prop}
    (h : ∀ A B : ConvexBody E, motive (mkHormander A B)) (q : HormanderQuotient E) :
    motive q :=
  Quotient.inductionOn q fun p ↦ h p.1 p.2

theorem hormanderQuotient_exists_mk (q : HormanderQuotient E) :
    ∃ A B : ConvexBody E, q = mkHormander A B :=
  Quotient.inductionOn q fun p ↦ ⟨p.1, p.2, rfl⟩

instance instZeroHormanderQuotient : Zero (HormanderQuotient E) where
  zero := mkHormander 0 0

theorem zero_def_hormander : (0 : HormanderQuotient E) = mkHormander 0 0 := by rfl

instance instAddHormanderQuotient : Add (HormanderQuotient E) where
  add := Quotient.map₂ (fun p q ↦ (p.1 + q.1, p.2 + q.2)) fun p₁ p₂ hp q₁ q₂ hq ↦ by
    change p₁.1 + p₂.2 = p₁.2 + p₂.1 at hp
    change q₁.1 + q₂.2 = q₁.2 + q₂.1 at hq
    change (p₁.1 + q₁.1) + (p₂.2 + q₂.2) = (p₁.2 + q₁.2) + (p₂.1 + q₂.1)
    calc (p₁.1 + q₁.1) + (p₂.2 + q₂.2) = (p₁.1 + p₂.2) + (q₁.1 + q₂.2) := by ac_rfl
      _ = (p₁.2 + p₂.1) + (q₁.2 + q₂.1) := by rw [hp, hq]
      _ = (p₁.2 + q₁.2) + (p₂.1 + q₂.1) := by ac_rfl

@[simp]
theorem mkHormander_add (A₁ B₁ A₂ B₂ : ConvexBody E) :
    mkHormander A₁ B₁ + mkHormander A₂ B₂ = mkHormander (A₁ + A₂) (B₁ + B₂) := by rfl

instance instSMulNNRealHormanderQuotient : SMul ℝ≥0 (HormanderQuotient E) where
  smul c := Quotient.map (fun p ↦ (c • p.1, c • p.2)) fun p q h ↦ by
    change p.1 + q.2 = p.2 + q.1 at h
    change c • p.1 + c • q.2 = c • p.2 + c • q.1
    rw [← smul_add, h, smul_add]

@[simp]
theorem nnreal_smul_mkHormander (c : ℝ≥0) (A B : ConvexBody E) :
    c • mkHormander A B = mkHormander (c • A) (c • B) := by rfl

/-- Invariance of the $\stardif$-difference under Hörmander equivalence (`Pall2.tex:1361-1365`):
if `A + D = B + C` for convex bodies, then `A \stardif B = C \stardif D`. -/
theorem minkowskiSub_eq_of_hormander {A B C D : ConvexBody E} (h : A + D = B + C) :
    Set.minkowskiSub (A : Set E) (B : Set E) = Set.minkowskiSub (C : Set E) (D : Set E) := by
  have half {A' B' C' D' : ConvexBody E} (heq : A' + D' = B' + C') :
      Set.minkowskiSub (A' : Set E) (B' : Set E) ⊆
        Set.minkowskiSub (C' : Set E) (D' : Set E) := by
    intro x hx
    rw [Set.mem_minkowskiSub] at hx ⊢
    intro d hd
    by_contra hnot
    obtain ⟨f, u, hfC, hfx⟩ := geometric_hahn_banach_closed_point C'.convex C'.isClosed hnot
    obtain ⟨b₀, hb₀_face⟩ := B'.exists_mem_supportFace f
    obtain ⟨hb₀, hfb₀⟩ := ConvexBody.mem_supportFace.mp hb₀_face
    have hsup := congrArg (fun K : ConvexBody E ↦ K.supportFun f) heq
    rw [ConvexBody.supportFun_add, ConvexBody.supportFun_add] at hsup
    have hxB : f x + B'.supportFun f ≤ A'.supportFun f := by
      calc f x + B'.supportFun f = f x + f b₀ := by rw [hfb₀]
        _ = f (x + b₀) := (map_add f x b₀).symm
        _ ≤ A'.supportFun f := A'.apply_le_supportFun f (hx b₀ hb₀)
    have hdD : f d ≤ D'.supportFun f := D'.apply_le_supportFun f hd
    obtain ⟨c₀, hc₀_face⟩ := C'.exists_mem_supportFace f
    obtain ⟨hc₀, hfc₀⟩ := ConvexBody.mem_supportFace.mp hc₀_face
    have hfc' : f (x + d) ≤ f c₀ := by
      rw [map_add, hfc₀]; linarith
    exact lt_irrefl _ (hfc'.trans_lt (lt_trans (hfC c₀ hc₀) hfx))
  exact Subset.antisymm (half h) (half (by rw [add_comm C B, ← h, add_comm A D]))

/-- $\stardif$-difference lifted cleanly to `HormanderQuotient E`. -/
noncomputable def minkowskiDiffHormander : HormanderQuotient E → Set E :=
  Quotient.lift (fun p ↦ Set.minkowskiSub (p.1 : Set E) (p.2 : Set E))
    fun _ _ h ↦ minkowskiSub_eq_of_hormander h

@[simp]
theorem minkowskiDiffHormander_mk (A B : ConvexBody E) :
    minkowskiDiffHormander (mkHormander A B) = Set.minkowskiSub (A : Set E) (B : Set E) := by rfl

end HormanderAPI

section SublinearCalculus

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

omit [Module ℝ E] in
private lemma subadditive_finset_sum_le {ι : Type*} {p : E → ℝ} (hp : Subadditive p)
    (hp0 : p 0 ≤ 0) (s : Finset ι) (g : ι → E) :
    p (∑ i ∈ s, g i) ≤ ∑ i ∈ s, p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp0]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact (hp _ _).trans (add_le_add le_rfl ih)

lemma isSublinear_convexOn {p : E → ℝ} (hp : Subadditive.IsSublinear p) : ConvexOn ℝ univ p :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦
    (hp.subadditive _ _).trans <| by
      rw [hp.map_smul_of_nonneg ha, hp.map_smul_of_nonneg hb]; rfl⟩

private lemma rightDirDeriv_isSublinear {p : E → ℝ} (hp : Subadditive.IsSublinear p) (v : E) :
    TauCeti.rightDirDeriv p 0 v = p v := by
  have himg : (fun t : ℝ ↦ (p (0 + t • v) - p 0) / t) '' Set.Ioi 0 =
      Set.image (fun _ : ℝ ↦ p v) (Set.Ioi 0) := by
    ext y; simp only [mem_image, mem_Ioi, zero_add, hp.map_zero, sub_zero]
    constructor <;> rintro ⟨t, ht, rfl⟩ <;> refine ⟨t, ht, ?_⟩ <;>
      rw [hp.map_smul_of_nonneg ht.le, mul_div_cancel_left₀ _ ht.ne']
  rw [TauCeti.rightDirDeriv_def, himg, Set.Nonempty.image_const nonempty_Ioi, csInf_singleton]

end SublinearCalculus

section MinkowskiDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_norm_bound_of_isSublinear {p : E → ℝ} (hp : Subadditive.IsSublinear p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : E, p v ≤ C * ‖v‖ := by
  let b := stdOrthonormalBasis ℝ E
  let M (i : Fin (Module.finrank ℝ E)) : ℝ := max 0 (max (p (b i)) (p (-b i)))
  let C : ℝ := ∑ i : Fin (Module.finrank ℝ E), M i
  have hM_nn (i : Fin (Module.finrank ℝ E)) : 0 ≤ M i := le_max_left _ _
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ hM_nn i
  refine ⟨C, hC_nn, fun v ↦ ?_⟩
  have hv : ∑ i : Fin (Module.finrank ℝ E), ⟪b i, v⟫_ℝ • b i = v := b.sum_repr' v
  have hp0 : p 0 ≤ 0 := by rw [hp.map_zero]
  calc p v = p (∑ i : Fin (Module.finrank ℝ E), ⟪b i, v⟫_ℝ • b i) := by rw [hv]
    _ ≤ ∑ i : Fin (Module.finrank ℝ E), p (⟪b i, v⟫_ℝ • b i) :=
        subadditive_finset_sum_le hp.subadditive hp0 _ _
    _ ≤ ∑ i : Fin (Module.finrank ℝ E), M i * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcoeff : |⟪b i, v⟫_ℝ| ≤ ‖v‖ := by
          have h1 : |⟪b i, v⟫_ℝ| ≤ ‖b i‖ * ‖v‖ := abs_real_inner_le_norm (b i) v
          rwa [b.orthonormal.norm_eq_one i, one_mul] at h1
        rcases le_or_gt ⟪b i, v⟫_ℝ 0 with hle | hpos
        · have hneg : 0 ≤ -⟪b i, v⟫_ℝ := neg_nonneg.mpr hle
          rw [show ⟪b i, v⟫_ℝ • b i = (-⟪b i, v⟫_ℝ) • (-b i) by rw [smul_neg, neg_smul, neg_neg],
            hp.map_smul_of_nonneg hneg]
          have hpb : p (-b i) ≤ M i := (le_max_right _ _).trans (le_max_right _ _)
          calc (-⟪b i, v⟫_ℝ) * p (-b i) ≤ (-⟪b i, v⟫_ℝ) * M i :=
                mul_le_mul_of_nonneg_left hpb hneg
            _ ≤ ‖v‖ * M i := by
                refine mul_le_mul_of_nonneg_right ?_ (hM_nn i)
                simpa [abs_of_nonpos hle] using hcoeff
            _ = M i * ‖v‖ := mul_comm _ _
        · rw [hp.map_smul_of_nonneg hpos.le]
          have hpb : p (b i) ≤ M i := (le_max_left _ _).trans (le_max_right _ _)
          calc ⟪b i, v⟫_ℝ * p (b i) ≤ ⟪b i, v⟫_ℝ * M i :=
                mul_le_mul_of_nonneg_left hpb hpos.le
            _ ≤ ‖v‖ * M i := by
                refine mul_le_mul_of_nonneg_right ?_ (hM_nn i)
                simpa [abs_of_pos hpos] using hcoeff
            _ = M i * ‖v‖ := mul_comm _ _
    _ = C * ‖v‖ := by rw [← Finset.sum_mul]

lemma isSublinear_continuous {p : E → ℝ} (hp : Subadditive.IsSublinear p) : Continuous p := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_bound_of_isSublinear hp
  refine LipschitzWith.continuous (K := ⟨C, hC⟩) (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
  rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · calc p x - p y = p ((x - y) + y) - p y := by rw [sub_add_cancel]
      _ ≤ (p (x - y) + p y) - p y := sub_le_sub_right (hp.subadditive _ _) _
      _ = p (x - y) := add_sub_cancel_right _ _
      _ ≤ C * ‖x - y‖ := hbd (x - y)
  · calc p y - p x = p ((y - x) + x) - p x := by rw [sub_add_cancel]
      _ ≤ (p (y - x) + p x) - p x := sub_le_sub_right (hp.subadditive _ _) _
      _ = p (y - x) := add_sub_cancel_right _ _
      _ ≤ C * ‖y - x‖ := hbd (y - x)
      _ = C * ‖x - y‖ := by rw [norm_sub_rev]

private lemma subdiffZero_props {p : E → ℝ} (hp : Subadditive.IsSublinear p) :
    let S : Set E := {u : E | ∀ v : E, ⟪u, v⟫_ℝ ≤ p v}
    Convex ℝ S ∧ IsCompact S ∧ S.Nonempty := by
  intro S
  obtain ⟨C, hC, hbd⟩ := exists_norm_bound_of_isSublinear hp
  have hconv : Convex ℝ S := fun u₁ hu₁ u₂ hu₂ a b ha hb hab v ↦ by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 := mul_le_mul_of_nonneg_left (hu₁ v) ha
    have h2 := mul_le_mul_of_nonneg_left (hu₂ v) hb
    linarith [show a * p v + b * p v = p v by rw [← add_mul, hab, one_mul]]
  have hcl : IsClosed S := by
    rw [show S = ⋂ v : E, {u : E | ⟪u, v⟫_ℝ ≤ p v} by ext; simp [S]]
    exact isClosed_iInter fun v ↦
      isClosed_le (continuous_id.inner continuous_const) continuous_const
  have hsub : S ⊆ Metric.closedBall 0 C := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases eq_or_ne u 0 with rfl | hu0
    · simpa using hC
    · have hnorm : ‖u‖ ^ 2 ≤ C * ‖u‖ := by
        calc ‖u‖ ^ 2 = ⟪u, u⟫_ℝ := (real_inner_self_eq_norm_sq u).symm
          _ ≤ p u := hu u
          _ ≤ C * ‖u‖ := hbd u
      have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      nlinarith
  have hcomp : IsCompact S := (isCompact_closedBall (0 : E) C).of_isClosed_subset hcl hsub
  have hp_conv := isSublinear_convexOn hp
  have hp_cont := isSublinear_continuous hp
  obtain ⟨ℓ, hℓ, -⟩ :=
    (TauCeti.isGreatest_eval_subdifferential_coe hp_conv hp_cont.continuousAt 0).1
  have hℓ' : ∀ v : E, ℓ v ≤ p v := fun v ↦ by
    have hv := (TauCeti.mem_subdifferential_coe_iff_forall_le_rightDirDeriv hp_conv).mp hℓ v
    rwa [rightDirDeriv_isSublinear hp] at hv
  let u₀ : E := (InnerProductSpace.toDual ℝ E).symm ℓ
  have hu₀ : u₀ ∈ S := fun v ↦ by
    simpa [u₀, InnerProductSpace.toDual_symm_apply, real_inner_comm] using hℓ' v
  exact ⟨hconv, hcomp, ⟨u₀, hu₀⟩⟩

/-- Minkowski duality map `subdiffZero p hp = ∂p(0) : ConvexBody E` for a sublinear function `p`
on a finite-dimensional real inner product space (`Pall2.tex:1278`). -/
noncomputable def subdiffZero (p : E → ℝ) (hp : Subadditive.IsSublinear p) : ConvexBody E :=
  ⟨{u : E | ∀ v : E, ⟪u, v⟫_ℝ ≤ p v},
    (subdiffZero_props hp).1, (subdiffZero_props hp).2.1, (subdiffZero_props hp).2.2⟩

@[simp, grind =]
theorem mem_subdiffZero_iff {p : E → ℝ} {hp : Subadditive.IsSublinear p} {u : E} :
    u ∈ subdiffZero p hp ↔ ∀ v : E, ⟪u, v⟫_ℝ ≤ p v := Iff.rfl

@[simp, grind =]
theorem innerSupportFun_subdiffZero (p : E → ℝ) (hp : Subadditive.IsSublinear p) (v : E) :
    (subdiffZero p hp).innerSupportFun v = p v := by
  refine le_antisymm ((subdiffZero p hp).innerSupportFun_le_iff.mpr fun u hu ↦ hu v) ?_
  have hp_conv := isSublinear_convexOn hp
  have hp_cont := isSublinear_continuous hp
  obtain ⟨ℓ, hℓ, hℓv⟩ :=
    (TauCeti.isGreatest_eval_subdifferential_coe hp_conv hp_cont.continuousAt v).1
  let u : E := (InnerProductSpace.toDual ℝ E).symm ℓ
  have hu : u ∈ subdiffZero p hp := fun w ↦ by
    have hw := (TauCeti.mem_subdifferential_coe_iff_forall_le_rightDirDeriv hp_conv).mp hℓ w
    rw [rightDirDeriv_isSublinear hp] at hw
    simpa [u, InnerProductSpace.toDual_symm_apply, real_inner_comm] using hw
  have hinner : ⟪u, v⟫_ℝ = p v := by
    simpa [u, InnerProductSpace.toDual_symm_apply, real_inner_comm,
      rightDirDeriv_isSublinear hp] using hℓv
  exact hinner ▸ (subdiffZero p hp).inner_le_innerSupportFun v hu

end MinkowskiDuality

section ScalarlyQuasidiffBasic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `g : E → F` is scalarly quasidifferentiable at `xBar` (`Pall2.tex`, Definition 3.1
`\label{def:scalqdmap}`): for every `w : F`, `x ↦ ⟪w, g x⟫_ℝ` admits a Demyanov–Rubinov
directional-derivative representation `gp v - gm v` with `gp, gm` sublinear. -/
def isScalarlyQuasidiffAt (g : E → F) (xBar : E) : Prop :=
  ∀ w : F, ∃ gp gm : E → ℝ, Subadditive.IsSublinear gp ∧ Subadditive.IsSublinear gm ∧
    ∀ v : E, Optimization.HasDirDerivAt (fun x ↦ ⟪w, g x⟫_ℝ) (gp v - gm v) xBar v

theorem isScalarlyQuasidiffAt_def (g : E → F) (xBar : E) :
    isScalarlyQuasidiffAt g xBar = (∀ w : F, ∃ gp gm : E → ℝ, Subadditive.IsSublinear gp ∧
      Subadditive.IsSublinear gm ∧
      ∀ v : E, Optimization.HasDirDerivAt (fun x ↦ ⟪w, g x⟫_ℝ) (gp v - gm v) xBar v) := by rfl

@[simp, grind =]
theorem isScalarlyQuasidiffAt_iff {g : E → F} {xBar : E} :
    isScalarlyQuasidiffAt g xBar ↔ ∀ w : F, ∃ gp gm : E → ℝ, Subadditive.IsSublinear gp ∧
      Subadditive.IsSublinear gm ∧
      ∀ v : E, Optimization.HasDirDerivAt (fun x ↦ ⟪w, g x⟫_ℝ) (gp v - gm v) xBar v := Iff.rfl

end ScalarlyQuasidiffBasic

section ScalarlyQuasidiff

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Scalarized coquasiderivative $\widetilde{\mathrm{D}}^* g(\bar x) : F \to \mathcal{K}(E)^2/_\sim$
(`Pall2.tex:1296-1301`). When `w` fails to have a sublinear representation, defaults to `0`. -/
noncomputable def sqdcoder (g : E → F) (xBar : E) (w : F) : HormanderQuotient E := by
  classical
  exact if hw : ∃ gp gm : E → ℝ, Subadditive.IsSublinear gp ∧ Subadditive.IsSublinear gm ∧
      ∀ v : E, Optimization.HasDirDerivAt (fun x ↦ ⟪w, g x⟫_ℝ) (gp v - gm v) xBar v
    then mkHormander
      (subdiffZero hw.choose hw.choose_spec.choose_spec.1)
      (subdiffZero hw.choose_spec.choose hw.choose_spec.choose_spec.2.1)
    else 0

theorem sqdcoder_eq_mkHormander {g : E → F} {xBar : E} {w : F} {gp gm : E → ℝ}
    (hgp : Subadditive.IsSublinear gp) (hgm : Subadditive.IsSublinear gm)
    (hdir : ∀ v : E, Optimization.HasDirDerivAt (fun x ↦ ⟪w, g x⟫_ℝ) (gp v - gm v) xBar v) :
    sqdcoder g xBar w = mkHormander (subdiffZero gp hgp) (subdiffZero gm hgm) := by
  classical
  have hw : ∃ gp' gm' : E → ℝ, Subadditive.IsSublinear gp' ∧ Subadditive.IsSublinear gm' ∧
      ∀ v : E, Optimization.HasDirDerivAt (fun x ↦ ⟪w, g x⟫_ℝ) (gp' v - gm' v) xBar v :=
    ⟨gp, gm, hgp, hgm, hdir⟩
  simp only [sqdcoder, hw, ↓reduceDIte, mkHormander_eq_iff]
  rw [ConvexBody.eq_iff_supportFun_eq]
  ext f
  let v : E := (InnerProductSpace.toDual ℝ E).symm f
  have hleft (K : ConvexBody E) : K.supportFun f = K.innerSupportFun v := by
    rw [K.innerSupportFun_eq_supportFun_toDual v]
    simp [v]
  rw [ConvexBody.supportFun_add, ConvexBody.supportFun_add,
    hleft, hleft, hleft, hleft,
    innerSupportFun_subdiffZero, innerSupportFun_subdiffZero,
    innerSupportFun_subdiffZero, innerSupportFun_subdiffZero]
  have hEq : hw.choose v - hw.choose_spec.choose v = gp v - gm v :=
    (hw.choose_spec.choose_spec.2.2 v).unique (hdir v)
  linarith

/-- The $\stardif$-coquasiderivative
$\widetilde{\mathrm{D}}^{\stardif} g(\bar x) : F \rightrightarrows E$
(`Pall2.tex`, Definition 3.2 `\label{def:starcoqdder}`). -/
noncomputable def starcoder (g : E → F) (xBar : E) (w : F) : Set E :=
  minkowskiDiffHormander (sqdcoder g xBar w)

theorem starcoder_def (g : E → F) (xBar : E) (w : F) :
    starcoder g xBar w = minkowskiDiffHormander (sqdcoder g xBar w) := by rfl

theorem starcoder_eq_minkowskiSub {g : E → F} {xBar : E} {w : F} {gp gm : E → ℝ}
    (hgp : Subadditive.IsSublinear gp) (hgm : Subadditive.IsSublinear gm)
    (hdir : ∀ v : E, Optimization.HasDirDerivAt (fun x ↦ ⟪w, g x⟫_ℝ) (gp v - gm v) xBar v) :
    starcoder g xBar w =
      Set.minkowskiSub (subdiffZero gp hgp : Set E) (subdiffZero gm hgm : Set E) := by
  rw [starcoder_def, sqdcoder_eq_mkHormander hgp hgm hdir, minkowskiDiffHormander_mk]

/-- Condition `(C)` around `xBar` (`Pall2.tex:1372-1386`). -/
def satisfiesCondC (g : E → F) (xBar : E) : Prop :=
  ∃ U ∈ 𝓝 xBar, (∀ x ∈ U, isScalarlyQuasidiffAt g x) ∧
    ∀ O : Set E, IsOpen O → SetValuedMap.image (starcoder g xBar) (Metric.sphere (0 : F) 1) ⊆ O →
      ∃ δ > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar δ,
        SetValuedMap.image (starcoder g x) (Metric.sphere (0 : F) 1) ⊆ O

theorem satisfiesCondC_def (g : E → F) (xBar : E) :
    satisfiesCondC g xBar = (∃ U ∈ 𝓝 xBar, (∀ x ∈ U, isScalarlyQuasidiffAt g x) ∧
      ∀ O : Set E, IsOpen O →
        SetValuedMap.image (starcoder g xBar) (Metric.sphere (0 : F) 1) ⊆ O →
        ∃ δ > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar δ,
          SetValuedMap.image (starcoder g x) (Metric.sphere (0 : F) 1) ⊆ O) := by rfl

@[simp, grind =]
theorem satisfiesCondC_iff {g : E → F} {xBar : E} :
    satisfiesCondC g xBar ↔ ∃ U ∈ 𝓝 xBar, (∀ x ∈ U, isScalarlyQuasidiffAt g x) ∧
      ∀ O : Set E, IsOpen O →
        SetValuedMap.image (starcoder g xBar) (Metric.sphere (0 : F) 1) ⊆ O →
        ∃ δ > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar δ,
          SetValuedMap.image (starcoder g x) (Metric.sphere (0 : F) 1) ⊆ O := Iff.rfl

/-- Constant $\flat_0^{\stardif}(h) =
\mathrm{dist}(0, \widetilde{\mathrm{D}}^{\stardif} h(0)(\mathbb{S}))$
in `ℝ≥0∞` (`Pall2.tex:1402`). -/
noncomputable def flatStarZero (h : E → F) : ℝ≥0∞ :=
  Metric.infEDist (0 : E) (SetValuedMap.image (starcoder h 0) (Metric.sphere (0 : F) 1))

theorem flatStarZero_def (h : E → F) :
    flatStarZero h =
      Metric.infEDist (0 : E) (SetValuedMap.image (starcoder h 0) (Metric.sphere (0 : F) 1)) := by
  rfl

end ScalarlyQuasidiff

end HormanderAndCoquasiderivative

/-! ### 5. Local Hypomonotonicity (Literal Linear-Norm vs. Repaired Squared) -/

section Hypomonotonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Literal `Pall2.tex` Definition 4.1 (`\label{def:lochypmonot}`, `Pall2.tex:1579`):
uses $-\gamma \lVert x_1 - x_2 \rVert$ in place of $-\gamma \lVert x_1 - x_2 \rVert^2$. -/
def isLocallyLinearHypomonotoneAt (F : E → Set E) (p : E × E) : Prop :=
  p ∈ SetValuedMap.graph F ∧ ∃ U ∈ 𝓝 p.1, ∃ V ∈ 𝓝 p.2, ∃ γ > (0 : ℝ),
    ∀ x₁ ∈ U, ∀ y₁ ∈ F x₁ ∩ V, ∀ x₂ ∈ U, ∀ y₂ ∈ F x₂ ∩ V,
      -(γ * ‖x₁ - x₂‖) ≤ ⟪y₁ - y₂, x₁ - x₂⟫_ℝ

theorem isLocallyLinearHypomonotoneAt_def (F : E → Set E) (p : E × E) :
    isLocallyLinearHypomonotoneAt F p =
      (p ∈ SetValuedMap.graph F ∧ ∃ U ∈ 𝓝 p.1, ∃ V ∈ 𝓝 p.2, ∃ γ > (0 : ℝ),
        ∀ x₁ ∈ U, ∀ y₁ ∈ F x₁ ∩ V, ∀ x₂ ∈ U, ∀ y₂ ∈ F x₂ ∩ V,
          -(γ * ‖x₁ - x₂‖) ≤ ⟪y₁ - y₂, x₁ - x₂⟫_ℝ) := by rfl

@[simp, grind =]
theorem isLocallyLinearHypomonotoneAt_iff {F : E → Set E} {p : E × E} :
    isLocallyLinearHypomonotoneAt F p ↔
      p ∈ SetValuedMap.graph F ∧ ∃ U ∈ 𝓝 p.1, ∃ V ∈ 𝓝 p.2, ∃ γ > (0 : ℝ),
        ∀ x₁ ∈ U, ∀ y₁ ∈ F x₁ ∩ V, ∀ x₂ ∈ U, ∀ y₂ ∈ F x₂ ∩ V,
          -(γ * ‖x₁ - x₂‖) ≤ ⟪y₁ - y₂, x₁ - x₂⟫_ℝ := Iff.rfl

/-- Standard local hypomonotonicity (`[Mord18, Ch. 5]`): squared norm
$-\gamma \lVert x_1 - x_2 \rVert^2$, used as the sharp repair of `def:lochypmonot`
(`Pall2.tex:1579`). -/
def isLocallySquaredHypomonotoneAt (F : E → Set E) (p : E × E) : Prop :=
  p ∈ SetValuedMap.graph F ∧ ∃ U ∈ 𝓝 p.1, ∃ V ∈ 𝓝 p.2, ∃ γ > (0 : ℝ),
    ∀ x₁ ∈ U, ∀ y₁ ∈ F x₁ ∩ V, ∀ x₂ ∈ U, ∀ y₂ ∈ F x₂ ∩ V,
      -(γ * ‖x₁ - x₂‖ ^ 2) ≤ ⟪y₁ - y₂, x₁ - x₂⟫_ℝ

theorem isLocallySquaredHypomonotoneAt_def (F : E → Set E) (p : E × E) :
    isLocallySquaredHypomonotoneAt F p =
      (p ∈ SetValuedMap.graph F ∧ ∃ U ∈ 𝓝 p.1, ∃ V ∈ 𝓝 p.2, ∃ γ > (0 : ℝ),
        ∀ x₁ ∈ U, ∀ y₁ ∈ F x₁ ∩ V, ∀ x₂ ∈ U, ∀ y₂ ∈ F x₂ ∩ V,
          -(γ * ‖x₁ - x₂‖ ^ 2) ≤ ⟪y₁ - y₂, x₁ - x₂⟫_ℝ) := by rfl

@[simp, grind =]
theorem isLocallySquaredHypomonotoneAt_iff {F : E → Set E} {p : E × E} :
    isLocallySquaredHypomonotoneAt F p ↔
      p ∈ SetValuedMap.graph F ∧ ∃ U ∈ 𝓝 p.1, ∃ V ∈ 𝓝 p.2, ∃ γ > (0 : ℝ),
        ∀ x₁ ∈ U, ∀ y₁ ∈ F x₁ ∩ V, ∀ x₂ ∈ U, ∀ y₂ ∈ F x₂ ∩ V,
          -(γ * ‖x₁ - x₂‖ ^ 2) ≤ ⟪y₁ - y₂, x₁ - x₂⟫_ℝ := Iff.rfl

end Hypomonotonicity

end Papers.arxiv_2309_12277
