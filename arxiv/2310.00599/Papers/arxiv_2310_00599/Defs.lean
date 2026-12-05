module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Kon Kam King, Andrea Pandolfi,
   Marco Piretto, Matteo Ruggiero, "Approximate filtering via discrete dual processes",
   arXiv:2310.00599, https://arxiv.org/abs/2310.00599, DOI:
   https://doi.org/10.1016/j.spa.2023.104268. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Core Definitions, Assumptions, and Generator-Duality Bridge for Discrete-Dual Filtering

Core definitions, parameter recursions, Assumptions 1–4, and the continuous-time generator-to-
semigroup duality bridge (Jansen–Kurt 2014, Proposition 1.2) from Guillaume Kon Kam King,
Andrea Pandolfi, Marco Piretto, and Matteo Ruggiero, *Approximate filtering via discrete dual
processes* (`arXiv:2310.00599`, Sections 2–3).

## Main declarations

* `MultiIndex`, `multiIndexOrigin`, `multiIndexTotal`: countable multi-index space
  $\mathcal{M} = \mathbb{Z}_+^K$ with origin $\mathbf{0}$ and total multiplicity.
* `marginalLikelihood`, `updateOp`, `propOp`: Bayes marginal likelihood $\mu_\xi(y)$, Bayes update
  operator $\phi_y(\xi)$, and signal propagation operator $\psi_t(\xi)$.
* `forwardPredParam`, `forwardParam`, `backwardPredParam`, `backwardParam`: deterministic
  parameter recursions $\vartheta_{i|0:i-1}$, $\vartheta_{i|0:i}$ and backward counterparts
  $\overleftarrow{\vartheta}_{i|i+1:n}$, $\overleftarrow{\vartheta}_{i|i:n}$.
* `IsReversibleSignalDensity`, `IsConjugateDualityFamily`, `IsDiscreteDualProcess`,
  `IsDualityProductStable`: Assumptions 1–4 of the discrete-dual filtering and smoothing framework.
* `dualityFamilyDensity`, `componentMarginal`, `propOp_dualityFamilyDensity`: mixture kernel
  $g(x, \mathbf{m}, \theta) = h(x, \mathbf{m}, \theta)\pi(x)$, component marginals
  $\mu_{\mathbf{m}, \theta}(y)$, and single-component propagation identity.
* `jansenKurt_semigroup_duality`: continuous-time duality identity $\Phi(t, 0) = \Phi(0, t)$
  derived from matching generator partial derivatives along $s \mapsto \Phi(s, t - s)$.

## Source correspondence

- `23.11.25_proofs.tex` (`arXiv:2310.00599`, Section 2,
  L234–375; Section 3, L379–585):
  - `\eqref{update operator}` (L241–242): `marginalLikelihood`, `updateOp`.
  - `\eqref{propagation operator}` (L249): `propOp` (using the dummy integration variable $x$
    rather than the source typographical slip $dx'$).
  - Assumption 1 (L256–257): `IsReversibleSignalDensity`.
  - `\eqref{space M}` (L262–264): `MultiIndex`, `multiIndexOrigin`.
  - Assumption 2 (L267–272): `IsConjugateDualityFamily`, `dualityFamilyDensity`.
  - Assumption 3 (L281–286): `IsDiscreteDualProcess`.
  - Proof of Proposition `\ref{prop:prop&update}` (L317): `propOp_dualityFamilyDensity`.
  - `\eqref{marginals}` (L312): `componentMarginal`.
  - `\eqref{vartheta and M-sets}` (L404–408): `forwardPredParam`, `forwardParam`.
  - Assumption 4 (`\label{hh_stab}`, L527–533): `IsDualityProductStable`.
  - `\eqref{backward lambda e vartheta}` (L541–543): `backwardPredParam`, `backwardParam`.
  - Proposition 1.2 in Jansen–Kurt (2014) (cited at L646, L887):
    `jansenKurt_semigroup_duality`.

## Formalization Notes

None in this module beyond fixing the dummy differential `dx'` → `dx` in Eq. (2) (L249) so that
the propagation integral is well-typed.
-/

public section

noncomputable section

open MeasureTheory Set Filter

namespace Papers.arxiv_2310_00599

/-! ### Multi-index space -/

section MultiIndex

/-- Multi-index space $\mathcal{M} = \mathbb{Z}_+^K$ of non-negative integer $K$-tuples. -/
abbrev MultiIndex (K : ℕ) : Type := Fin K → ℕ

/-- Origin multi-index $\mathbf{0} = (0, \dots, 0) \in \mathcal{M}$. -/
def multiIndexOrigin (K : ℕ) : MultiIndex K := 0

/-- Definitional equality for `multiIndexOrigin`. -/
lemma multiIndexOrigin_def (K : ℕ) : multiIndexOrigin K = (0 : Fin K → ℕ) := by rfl

/-- Coordinatewise evaluation of `multiIndexOrigin`. -/
@[simp, grind =] lemma multiIndexOrigin_apply (K : ℕ) (i : Fin K) :
    multiIndexOrigin K i = 0 := by rfl

/-- Total multiplicity $|\mathbf{m}| = \sum_{j=1}^K m_j$ of a multi-index. -/
def multiIndexTotal {K : ℕ} (m : MultiIndex K) : ℕ := ∑ j, m j

/-- Definitional equality for `multiIndexTotal`. -/
lemma multiIndexTotal_def {K : ℕ} (m : MultiIndex K) :
    multiIndexTotal m = ∑ j, m j := by rfl

/-- Evaluation of `multiIndexTotal` as a finite coordinate sum. -/
@[simp, grind =] lemma multiIndexTotal_apply {K : ℕ} (m : MultiIndex K) :
    multiIndexTotal m = ∑ j, m j := by rfl

/-- Total multiplicity at the origin equals zero. -/
lemma multiIndexTotal_origin (K : ℕ) :
    multiIndexTotal (multiIndexOrigin K) = 0 := by simp [multiIndexTotal]

end MultiIndex

/-! ### Update and propagation operators -/

section Operators

variable {X Y : Type*} [MeasurableSpace X]

/-- Marginal likelihood
$\mu_\xi(y) = \int_{\mathcal{X}} f_x(y) \xi(x)\,\mathrm{d}\mu_{\mathcal{X}}(x)$
of an observation $y$ under prior density $\xi$. -/
def marginalLikelihood (μX : Measure X) (f : X → Y → ℝ) (ξ : X → ℝ) (y : Y) : ℝ :=
  ∫ x, f x y * ξ x ∂μX

/-- Definitional equality for `marginalLikelihood`. -/
lemma marginalLikelihood_def (μX : Measure X) (f : X → Y → ℝ) (ξ : X → ℝ) :
    marginalLikelihood μX f ξ = fun y ↦ ∫ x, f x y * ξ x ∂μX := by rfl

/-- Pointwise evaluation of `marginalLikelihood`. -/
@[simp, grind =] lemma marginalLikelihood_apply (μX : Measure X) (f : X → Y → ℝ)
    (ξ : X → ℝ) (y : Y) :
    marginalLikelihood μX f ξ y = ∫ x, f x y * ξ x ∂μX := by rfl

/-- Bayes update operator $\phi_y(\xi)(x) = \frac{f_x(y)\xi(x)}{\mu_\xi(y)}$ conditioning density
$\xi$ on observation $y$. -/
def updateOp (μX : Measure X) (f : X → Y → ℝ) (y : Y) (ξ : X → ℝ) (x : X) : ℝ :=
  (f x y * ξ x) / marginalLikelihood μX f ξ y

/-- Definitional equality for `updateOp`. -/
lemma updateOp_def (μX : Measure X) (f : X → Y → ℝ) (y : Y) (ξ : X → ℝ) :
    updateOp μX f y ξ = fun x ↦ (f x y * ξ x) / marginalLikelihood μX f ξ y := by rfl

/-- Pointwise evaluation of `updateOp`. -/
@[simp, grind =] lemma updateOp_apply (μX : Measure X) (f : X → Y → ℝ)
    (y : Y) (ξ : X → ℝ) (x : X) :
    updateOp μX f y ξ x = (f x y * ξ x) / marginalLikelihood μX f ξ y := by rfl

/-- Forward signal propagation operator
$\psi_t(\xi)(x') = \int_{\mathcal{X}} \xi(x) P_t(x' \mid x)\,\mathrm{d}\mu_{\mathcal{X}}(x)$
induced by a transition density $P_t(x' \mid x)$ written `P t x x'`. -/
def propOp (μX : Measure X) (P : ℝ → X → X → ℝ) (t : ℝ) (ξ : X → ℝ) (x' : X) : ℝ :=
  ∫ x, ξ x * P t x x' ∂μX

/-- Definitional equality for `propOp`. -/
lemma propOp_def (μX : Measure X) (P : ℝ → X → X → ℝ) (t : ℝ) (ξ : X → ℝ) :
    propOp μX P t ξ = fun x' ↦ ∫ x, ξ x * P t x x' ∂μX := by rfl

/-- Pointwise evaluation of `propOp`. -/
@[simp, grind =] lemma propOp_apply (μX : Measure X) (P : ℝ → X → X → ℝ) (t : ℝ)
    (ξ : X → ℝ) (x' : X) :
    propOp μX P t ξ x' = ∫ x, ξ x * P t x x' ∂μX := by rfl

/-- Nonnegativity of `marginalLikelihood` for nonnegative likelihood and prior density. -/
lemma marginalLikelihood_nonneg (μX : Measure X) {f : X → Y → ℝ} {ξ : X → ℝ} {y : Y}
    (hf : ∀ x, 0 ≤ f x y) (hξ : ∀ x, 0 ≤ ξ x) :
    0 ≤ marginalLikelihood μX f ξ y := by
  rw [marginalLikelihood_apply]
  exact integral_nonneg fun x ↦ mul_nonneg (hf x) (hξ x)

/-- Scalar homogeneity of `marginalLikelihood` in the prior density $\xi$. -/
lemma marginalLikelihood_const_mul (μX : Measure X) (f : X → Y → ℝ) (c : ℝ)
    (ξ : X → ℝ) (y : Y) :
    marginalLikelihood μX f (fun x ↦ c * ξ x) y = c * marginalLikelihood μX f ξ y := by
  rw [marginalLikelihood_apply, marginalLikelihood_apply]
  simp_rw [← mul_assoc, mul_comm (f _ y) c, mul_assoc, integral_const_mul]

/-- Additivity of `marginalLikelihood` in the prior density argument. -/
lemma marginalLikelihood_add (μX : Measure X) (f : X → Y → ℝ) {ξ₁ ξ₂ : X → ℝ} {y : Y}
    (h₁ : Integrable (fun x ↦ f x y * ξ₁ x) μX)
    (h₂ : Integrable (fun x ↦ f x y * ξ₂ x) μX) :
    marginalLikelihood μX f (fun x ↦ ξ₁ x + ξ₂ x) y =
      marginalLikelihood μX f ξ₁ y + marginalLikelihood μX f ξ₂ y := by
  rw [marginalLikelihood_apply, marginalLikelihood_apply, marginalLikelihood_apply]
  simp_rw [mul_add]
  exact integral_add h₁ h₂

/-- Scalar homogeneity of `propOp` in the input density $\xi$. -/
lemma propOp_const_mul (μX : Measure X) (P : ℝ → X → X → ℝ) (t c : ℝ) (ξ : X → ℝ) (x' : X) :
    propOp μX P t (fun x ↦ c * ξ x) x' = c * propOp μX P t ξ x' := by
  rw [propOp_apply, propOp_apply]
  simp_rw [mul_assoc, integral_const_mul]

/-- Additivity of `propOp` in the input density argument. -/
lemma propOp_add (μX : Measure X) (P : ℝ → X → X → ℝ) (t : ℝ) {ξ₁ ξ₂ : X → ℝ} {x' : X}
    (h₁ : Integrable (fun x ↦ ξ₁ x * P t x x') μX)
    (h₂ : Integrable (fun x ↦ ξ₂ x * P t x x') μX) :
    propOp μX P t (fun x ↦ ξ₁ x + ξ₂ x) x' = propOp μX P t ξ₁ x' + propOp μX P t ξ₂ x' := by
  rw [propOp_apply, propOp_apply, propOp_apply]
  simp_rw [add_mul]
  exact integral_add h₁ h₂

end Operators

/-! ### Forward and backward deterministic parameter recursions -/

section ParameterRecursions

variable {Y Θ : Type*}

/-- Deterministic parameter sequence pair $(\vartheta_{i|0:i-1}, \vartheta_{i|0:i})$ computed
forward from initial parameter $\theta_0$ over step $\Delta$ and observations $y_0, y_1, \dots$. -/
def forwardParamPair (TMap : Y → Θ → Θ) (ΘFlow : ℝ → Θ → Θ) (Δ : ℝ)
    (θ₀ : Θ) (y : ℕ → Y) : ℕ → Θ × Θ
  | 0 => (θ₀, TMap (y 0) θ₀)
  | i + 1 =>
    let prev := (forwardParamPair TMap ΘFlow Δ θ₀ y i).2
    let pred := ΘFlow Δ prev
    (pred, TMap (y (i + 1)) pred)

/-- Predictive deterministic parameter $\vartheta_{i|0:i-1}$ at step $i$ before assimilating
observation $y_i$. -/
def forwardPredParam (TMap : Y → Θ → Θ) (ΘFlow : ℝ → Θ → Θ) (Δ : ℝ)
    (θ₀ : Θ) (y : ℕ → Y) (i : ℕ) : Θ :=
  (forwardParamPair TMap ΘFlow Δ θ₀ y i).1

/-- Updated deterministic parameter $\vartheta_{i|0:i}$ at step $i$ after assimilating
observation $y_i$. -/
def forwardParam (TMap : Y → Θ → Θ) (ΘFlow : ℝ → Θ → Θ) (Δ : ℝ)
    (θ₀ : Θ) (y : ℕ → Y) (i : ℕ) : Θ :=
  (forwardParamPair TMap ΘFlow Δ θ₀ y i).2

/-- Base predictive parameter $\vartheta_{0|0:-1} = \theta_0$. -/
@[simp] lemma forwardPredParam_zero (TMap : Y → Θ → Θ) (ΘFlow : ℝ → Θ → Θ) (Δ : ℝ)
    (θ₀ : Θ) (y : ℕ → Y) :
    forwardPredParam TMap ΘFlow Δ θ₀ y 0 = θ₀ := by rfl

/-- Step relation $\vartheta_{i+1|0:i} = \Theta_\Delta(\vartheta_{i|0:i})$. -/
@[simp] lemma forwardPredParam_succ (TMap : Y → Θ → Θ) (ΘFlow : ℝ → Θ → Θ) (Δ : ℝ)
    (θ₀ : Θ) (y : ℕ → Y) (i : ℕ) :
    forwardPredParam TMap ΘFlow Δ θ₀ y (i + 1) =
      ΘFlow Δ (forwardParam TMap ΘFlow Δ θ₀ y i) := by rfl

/-- Update relation $\vartheta_{i|0:i} = T(y_i, \vartheta_{i|0:i-1})$. -/
@[simp] lemma forwardParam_apply (TMap : Y → Θ → Θ) (ΘFlow : ℝ → Θ → Θ) (Δ : ℝ)
    (θ₀ : Θ) (y : ℕ → Y) (i : ℕ) :
    forwardParam TMap ΘFlow Δ θ₀ y i =
      TMap (y i) (forwardPredParam TMap ΘFlow Δ θ₀ y i) := by
  cases i <;> rfl

/-- Auxiliary reverse-indexed pair $(\overleftarrow{\vartheta}_{n-k|n-k+1:n},
\overleftarrow{\vartheta}_{n-k|n-k:n})$ computed backward from horizon $n$. -/
def backwardParamPairAux (TMap : Y → Θ → Θ) (ΘFlow : ℝ → Θ → Θ) (Δ : ℝ)
    (θ₀ : Θ) (y : ℕ → Y) (n : ℕ) : ℕ → Θ × Θ
  | 0 => (θ₀, TMap (y n) θ₀)
  | k + 1 =>
    let next := (backwardParamPairAux TMap ΘFlow Δ θ₀ y n k).2
    let pred := ΘFlow Δ next
    (pred, TMap (y (n - (k + 1))) pred)

/-- Backward predictive deterministic parameter $\overleftarrow{\vartheta}_{i|i+1:n}$ at step
$i \le n$ propagating future information from $i + 1$ back to $i$. -/
def backwardPredParam (TMap : Y → Θ → Θ) (ΘFlow : ℝ → Θ → Θ) (Δ : ℝ)
    (θ₀ : Θ) (y : ℕ → Y) (n i : ℕ) : Θ :=
  (backwardParamPairAux TMap ΘFlow Δ θ₀ y n (n - i)).1

/-- Backward updated deterministic parameter $\overleftarrow{\vartheta}_{i|i:n}$ at step
$i \le n$ including observation $y_i$. -/
def backwardParam (TMap : Y → Θ → Θ) (ΘFlow : ℝ → Θ → Θ) (Δ : ℝ)
    (θ₀ : Θ) (y : ℕ → Y) (n i : ℕ) : Θ :=
  (backwardParamPairAux TMap ΘFlow Δ θ₀ y n (n - i)).2

/-- Terminal backward predictive parameter $\overleftarrow{\vartheta}_{n|n+1:n} = \theta_0$. -/
@[simp] lemma backwardPredParam_self (TMap : Y → Θ → Θ) (ΘFlow : ℝ → Θ → Θ) (Δ : ℝ)
    (θ₀ : Θ) (y : ℕ → Y) (n : ℕ) :
    backwardPredParam TMap ΘFlow Δ θ₀ y n n = θ₀ := by
  simp [backwardPredParam, backwardParamPairAux]

/-- Terminal backward updated parameter $\overleftarrow{\vartheta}_{n|n:n} = T(y_n, \theta_0)$. -/
@[simp] lemma backwardParam_self (TMap : Y → Θ → Θ) (ΘFlow : ℝ → Θ → Θ) (Δ : ℝ)
    (θ₀ : Θ) (y : ℕ → Y) (n : ℕ) :
    backwardParam TMap ΘFlow Δ θ₀ y n n = TMap (y n) θ₀ := by
  simp [backwardParam, backwardParamPairAux]

/-- Backward update relation $\overleftarrow{\vartheta}_{i|i:n} =
T(y_i, \overleftarrow{\vartheta}_{i|i+1:n})$ for $i \le n$. -/
lemma backwardParam_apply (TMap : Y → Θ → Θ) (ΘFlow : ℝ → Θ → Θ) (Δ : ℝ)
    (θ₀ : Θ) (y : ℕ → Y) {n i : ℕ} (hi : i ≤ n) :
    backwardParam TMap ΘFlow Δ θ₀ y n i =
      TMap (y i) (backwardPredParam TMap ΘFlow Δ θ₀ y n i) := by
  rw [backwardParam, backwardPredParam]
  rcases Nat.eq_or_lt_of_le hi with rfl | hlt
  · simp [backwardParamPairAux]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    have hk_sub : n - i = k + 1 := by omega
    have hind : n - (k + 1) = i := by omega
    rw [hk_sub, backwardParamPairAux, hind]

/-- Backward propagation relation $\overleftarrow{\vartheta}_{i|i+1:n} =
\Theta_\Delta(\overleftarrow{\vartheta}_{i+1|i+1:n})$ for $i < n$. -/
lemma backwardPredParam_of_lt (TMap : Y → Θ → Θ) (ΘFlow : ℝ → Θ → Θ) (Δ : ℝ)
    (θ₀ : Θ) (y : ℕ → Y) {n i : ℕ} (hi : i < n) :
    backwardPredParam TMap ΘFlow Δ θ₀ y n i =
      ΘFlow Δ (backwardParam TMap ΘFlow Δ θ₀ y n (i + 1)) := by
  rw [backwardPredParam, backwardParam]
  have hk : n - i = (n - (i + 1)) + 1 := by omega
  rw [hk, backwardParamPairAux]

end ParameterRecursions

/-! ### Duality mixture family and Assumptions 1–4 -/

section DualityFamily

variable {X Y M Θ : Type*}

/-- The duality mixture component density
$g(x, \mathbf{m}, \theta) = h(x, \mathbf{m}, \theta)\pi(x)$. -/
def dualityFamilyDensity (h : X → M → Θ → ℝ) (π : X → ℝ) (x : X) (m : M) (θ : Θ) : ℝ :=
  h x m θ * π x

/-- Definitional equality for `dualityFamilyDensity`. -/
lemma dualityFamilyDensity_def (h : X → M → Θ → ℝ) (π : X → ℝ) :
    dualityFamilyDensity h π = fun x m θ ↦ h x m θ * π x := by rfl

/-- Pointwise evaluation of `dualityFamilyDensity`. -/
@[simp, grind =] lemma dualityFamilyDensity_apply (h : X → M → Θ → ℝ) (π : X → ℝ)
    (x : X) (m : M) (θ : Θ) :
    dualityFamilyDensity h π x m θ = h x m θ * π x := by rfl

/-- Component marginal likelihood
$\mu_{\mathbf{m}, \theta}(y) =
\int_{\mathcal{X}} f_x(y) g(x, \mathbf{m}, \theta)\,\mathrm{d}\mu_{\mathcal{X}}(x)$. -/
def componentMarginal [MeasurableSpace X] (μX : Measure X) (f : X → Y → ℝ)
    (h : X → M → Θ → ℝ) (π : X → ℝ) (m : M) (θ : Θ) (y : Y) : ℝ :=
  marginalLikelihood μX f (fun x ↦ dualityFamilyDensity h π x m θ) y

/-- Definitional equality for `componentMarginal`. -/
lemma componentMarginal_def [MeasurableSpace X] (μX : Measure X) (f : X → Y → ℝ)
    (h : X → M → Θ → ℝ) (π : X → ℝ) (m : M) (θ : Θ) (y : Y) :
    componentMarginal μX f h π m θ y =
      marginalLikelihood μX f (fun x ↦ dualityFamilyDensity h π x m θ) y := by rfl

/-- Integral form of `componentMarginal`. -/
@[simp, grind =] lemma componentMarginal_apply [MeasurableSpace X] (μX : Measure X)
    (f : X → Y → ℝ) (h : X → M → Θ → ℝ) (π : X → ℝ) (m : M) (θ : Θ) (y : Y) :
    componentMarginal μX f h π m θ y =
      ∫ x, f x y * (h x m θ * π x) ∂μX := by rfl

end DualityFamily

section Assumptions

variable {X Y M Θ : Type*} [MeasurableSpace X]

/-- **Reversibility property**: `π` is a probability density on `dom ⊆ X` with respect to the
dominating measure `μX`, and for `t > 0`, `P t x x'` is a Markov transition density from `x` to
`x'` supported on `dom` satisfying detailed balance
$\pi(x) P_t(x' \mid x) = \pi(x') P_t(x \mid x')$. -/
structure IsReversibleSignalDensity (μX : Measure X) (dom : Set X) (π : X → ℝ)
    (P : ℝ → X → X → ℝ) : Prop where
  /-- The state domain `dom` is measurable. -/
  measurable_dom : MeasurableSet dom
  /-- The invariant density `π` is measurable. -/
  measurable_pi : Measurable π
  /-- The invariant density `π` is everywhere nonnegative. -/
  nonneg_pi : ∀ x, 0 ≤ π x
  /-- Outside `dom`, the invariant density `π` vanishes. -/
  pi_eq_zero_of_notMem : ∀ x, x ∉ dom → π x = 0
  /-- The invariant density `π` is integrable with respect to `μX`. -/
  integrable_pi : Integrable π μX
  /-- The invariant density `π` integrates to `1` with respect to `μX`. -/
  integral_pi : ∫ x, π x ∂μX = 1
  /-- For `t > 0`, the transition density `P t` is jointly measurable. -/
  measurable_trans : ∀ t > 0, Measurable (Function.uncurry (P t))
  /-- For `t > 0`, the transition density `P t` is everywhere nonnegative. -/
  nonneg_trans : ∀ t > 0, ∀ x x', 0 ≤ P t x x'
  /-- Outside `dom`, the transition density vanishes in the target argument. -/
  trans_eq_zero_of_notMem : ∀ t > 0, ∀ x x', x' ∉ dom → P t x x' = 0
  /-- For `t > 0` and `x ∈ dom`, `P t x ·` is integrable against `μX`. -/
  integrable_trans : ∀ t > 0, ∀ x ∈ dom, Integrable (fun x' ↦ P t x x') μX
  /-- For `t > 0` and `x ∈ dom`, `P t x ·` integrates to `1` against `μX`. -/
  integral_trans : ∀ t > 0, ∀ x ∈ dom, ∫ x', P t x x' ∂μX = 1
  /-- Detailed balance $\pi(x) P_t(x' \mid x) = \pi(x') P_t(x \mid x')$ on `dom` for `t > 0`. -/
  reversible : ∀ t > 0, ∀ x ∈ dom, ∀ x' ∈ dom, π x * P t x x' = π x' * P t x' x

/-- Detailed balance holds for all `x, x' ∈ X` and `t > 0` because both `π` and `P t` vanish off
`dom`. -/
lemma IsReversibleSignalDensity.reversible_everywhere {μX : Measure X} {dom : Set X}
    {π : X → ℝ} {P : ℝ → X → X → ℝ} (h1 : IsReversibleSignalDensity μX dom π P)
    {t : ℝ} (ht : 0 < t) (x x' : X) :
    π x * P t x x' = π x' * P t x' x := by
  by_cases hx : x ∈ dom
  · by_cases hx' : x' ∈ dom
    · exact h1.reversible t ht x hx x' hx'
    · rw [h1.trans_eq_zero_of_notMem t ht x x' hx', h1.pi_eq_zero_of_notMem x' hx', mul_zero,
        zero_mul]
  · by_cases hx' : x' ∈ dom
    · rw [h1.pi_eq_zero_of_notMem x hx, h1.trans_eq_zero_of_notMem t ht x' x hx, zero_mul,
        mul_zero]
    · rw [h1.pi_eq_zero_of_notMem x hx, h1.pi_eq_zero_of_notMem x' hx', zero_mul, zero_mul]

/-- **Conjugate duality family property**: `h(·, m, θ)` is nonnegative and bounded on `dom`,
satisfies $h(x, \mathbf{0}, \theta') = 1$ for some $\theta' \in \Theta$, makes every
$g(\cdot, \mathbf{m}, \theta) = h(\cdot, \mathbf{m}, \theta)\pi$ a probability density, and the
emission density $f_x(y)$ updates $g(\cdot, \mathbf{m}, \theta)$ to
$g(\cdot, t(y, \mathbf{m}), T(y, \theta))$. -/
structure IsConjugateDualityFamily (μX : Measure X) (dom : Set X) (π : X → ℝ)
    (f : X → Y → ℝ) (h : X → M → Θ → ℝ) (origin : M)
    (tMap : Y → M → M) (TMap : Y → Θ → Θ) : Prop where
  /-- Measurability of $x \mapsto h(x, \mathbf{m}, \theta)$. -/
  measurable_h : ∀ m θ, Measurable (fun x ↦ h x m θ)
  /-- Nonnegativity of $h$ on `dom`. -/
  nonneg_h : ∀ x ∈ dom, ∀ m θ, 0 ≤ h x m θ
  /-- Uniform boundedness $\sup_{x \in \mathrm{dom}} h(x, \mathbf{m}, \theta) < \infty$. -/
  bounded_h : ∀ m θ, ∃ C : ℝ, ∀ x ∈ dom, h x m θ ≤ C
  /-- Normalization at the origin $h(x, \mathbf{0}, \theta') = 1$ for some $\theta' \in \Theta$. -/
  exists_origin_eq_one : ∃ θ' : Θ, ∀ x ∈ dom, h x origin θ' = 1
  /-- Each $g(\cdot, \mathbf{m}, \theta)$ integrates to `1` against `μX`. -/
  integral_g : ∀ m θ, ∫ x, h x m θ * π x ∂μX = 1
  /-- Nonnegativity of the emission likelihood $f_x(y)$ on `dom`. -/
  nonneg_f : ∀ x ∈ dom, ∀ y, 0 ≤ f x y
  /-- Measurability of $x \mapsto f_x(y)$. -/
  measurable_f : ∀ y, Measurable (fun x ↦ f x y)
  /-- Integrability of $x \mapsto f_x(y) g(x, \mathbf{m}, \theta)$ against `μX`. -/
  integrable_f_mul_g : ∀ y m θ, Integrable (fun x ↦ f x y * (h x m θ * π x)) μX
  /-- Pointwise Bayesian conjugacy identity on `dom`:
  $f_x(y) g(x, \mathbf{m}, \theta) = \mu_{\mathbf{m}, \theta}(y) g(x, t(y, \mathbf{m}),
  T(y, \theta))$. -/
  conjugate : ∀ y m θ, ∀ x ∈ dom,
    f x y * (h x m θ * π x) =
      (∫ x', f x' y * (h x' m θ * π x') ∂μX) * (h x (tMap y m) (TMap y θ) * π x)

/-- Integrable variant of `IsConjugateDualityFamily` replacing uniform boundedness of
$h(\cdot, \mathbf{m}, \theta)$ by direct `μX`-integrability of $g(\cdot, \mathbf{m}, \theta)
= h(\cdot, \mathbf{m}, \theta)\pi$, accommodating boundary prior parameters such as
$\theta = \gamma / \sigma^2$ in the CIR model on $[0, \infty)$. -/
structure IsIntegrableConjugateDualityFamily (μX : Measure X) (dom : Set X) (π : X → ℝ)
    (f : X → Y → ℝ) (h : X → M → Θ → ℝ) (origin : M)
    (tMap : Y → M → M) (TMap : Y → Θ → Θ) : Prop where
  /-- Measurability of $x \mapsto h(x, \mathbf{m}, \theta)$. -/
  measurable_h : ∀ m θ, Measurable (fun x ↦ h x m θ)
  /-- Nonnegativity of $h$ on `dom`. -/
  nonneg_h : ∀ x ∈ dom, ∀ m θ, 0 ≤ h x m θ
  /-- Integrability of $g(\cdot, \mathbf{m}, \theta) = h(\cdot, \mathbf{m}, \theta)\pi$ against
  `μX`. -/
  integrable_g : ∀ m θ, Integrable (fun x ↦ h x m θ * π x) μX
  /-- Normalization at the origin $h(x, \mathbf{0}, \theta') = 1$ for some $\theta' \in \Theta$. -/
  exists_origin_eq_one : ∃ θ' : Θ, ∀ x ∈ dom, h x origin θ' = 1
  /-- Each $g(\cdot, \mathbf{m}, \theta)$ integrates to `1` against `μX`. -/
  integral_g : ∀ m θ, ∫ x, h x m θ * π x ∂μX = 1
  /-- Nonnegativity of the emission likelihood $f_x(y)$ on `dom`. -/
  nonneg_f : ∀ x ∈ dom, ∀ y, 0 ≤ f x y
  /-- Measurability of $x \mapsto f_x(y)$. -/
  measurable_f : ∀ y, Measurable (fun x ↦ f x y)
  /-- Integrability of $x \mapsto f_x(y) g(x, \mathbf{m}, \theta)$ against `μX`. -/
  integrable_f_mul_g : ∀ y m θ, Integrable (fun x ↦ f x y * (h x m θ * π x)) μX
  /-- Pointwise Bayesian conjugacy identity on `dom`. -/
  conjugate : ∀ y m θ, ∀ x ∈ dom,
    f x y * (h x m θ * π x) =
      (∫ x', f x' y * (h x' m θ * π x') ∂μX) * (h x (tMap y m) (TMap y θ) * π x)

/-- Integrability of `dualityFamilyDensity` against `μX` under reversibility and bounded
conjugacy. -/
lemma integrable_dualityFamilyDensity {μX : Measure X} {dom : Set X} {π : X → ℝ}
    {P : ℝ → X → X → ℝ} {f : X → Y → ℝ} {h : X → M → Θ → ℝ} {origin : M}
    {tMap : Y → M → M} {TMap : Y → Θ → Θ}
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    (m : M) (θ : Θ) :
    Integrable (fun x ↦ dualityFamilyDensity h π x m θ) μX := by
  obtain ⟨C, hC⟩ := h2.bounded_h m θ
  refine (h1.integrable_pi.const_mul C).mono
    ((h2.measurable_h m θ).mul h1.measurable_pi).aestronglyMeasurable
    (ae_of_all μX fun x ↦ ?_)
  rw [dualityFamilyDensity_apply, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hx : x ∈ dom
  · have hnonneg : 0 ≤ h x m θ * π x := mul_nonneg (h2.nonneg_h x hx m θ) (h1.nonneg_pi x)
    rw [abs_of_nonneg hnonneg]
    exact (mul_le_mul_of_nonneg_right (hC x hx) (h1.nonneg_pi x)).trans (le_abs_self _)
  · simp [h1.pi_eq_zero_of_notMem x hx]

/-- Every `IsConjugateDualityFamily` (with `IsReversibleSignalDensity`) induces an
`IsIntegrableConjugateDualityFamily`. -/
lemma IsConjugateDualityFamily.toIntegrable {μX : Measure X} {dom : Set X} {π : X → ℝ}
    {P : ℝ → X → X → ℝ} {f : X → Y → ℝ} {h : X → M → Θ → ℝ} {origin : M}
    {tMap : Y → M → M} {TMap : Y → Θ → Θ}
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap) :
    IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap where
  measurable_h := h2.measurable_h
  nonneg_h := h2.nonneg_h
  integrable_g := integrable_dualityFamilyDensity h1 h2
  exists_origin_eq_one := h2.exists_origin_eq_one
  integral_g := h2.integral_g
  nonneg_f := h2.nonneg_f
  measurable_f := h2.measurable_f
  integrable_f_mul_g := h2.integrable_f_mul_g
  conjugate := h2.conjugate

/-- Nonnegativity of `dualityFamilyDensity` for every `x : X` under
`IsIntegrableConjugateDualityFamily`. -/
lemma dualityFamilyDensity_nonneg_of_integrable {μX : Measure X} {dom : Set X} {π : X → ℝ}
    {P : ℝ → X → X → ℝ} {f : X → Y → ℝ} {h : X → M → Θ → ℝ} {origin : M}
    {tMap : Y → M → M} {TMap : Y → Θ → Θ}
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    (x : X) (m : M) (θ : Θ) :
    0 ≤ dualityFamilyDensity h π x m θ := by
  rw [dualityFamilyDensity_apply]
  by_cases hx : x ∈ dom
  · exact mul_nonneg (h2.nonneg_h x hx m θ) (h1.nonneg_pi x)
  · rw [h1.pi_eq_zero_of_notMem x hx, mul_zero]

/-- Nonnegativity of `dualityFamilyDensity` for every `x : X`. -/
lemma dualityFamilyDensity_nonneg {μX : Measure X} {dom : Set X} {π : X → ℝ}
    {P : ℝ → X → X → ℝ} {f : X → Y → ℝ} {h : X → M → Θ → ℝ} {origin : M}
    {tMap : Y → M → M} {TMap : Y → Θ → Θ}
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    (x : X) (m : M) (θ : Θ) :
    0 ≤ dualityFamilyDensity h π x m θ :=
  dualityFamilyDensity_nonneg_of_integrable h1 (h2.toIntegrable h1) x m θ

/-- Nonnegativity of `componentMarginal` under `IsIntegrableConjugateDualityFamily`. -/
lemma componentMarginal_nonneg_of_integrable {μX : Measure X} {dom : Set X} {π : X → ℝ}
    {P : ℝ → X → X → ℝ} {f : X → Y → ℝ} {h : X → M → Θ → ℝ} {origin : M}
    {tMap : Y → M → M} {TMap : Y → Θ → Θ}
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    (m : M) (θ : Θ) (y : Y) :
    0 ≤ componentMarginal μX f h π m θ y := by
  rw [componentMarginal_apply]
  refine integral_nonneg fun x ↦ ?_
  by_cases hx : x ∈ dom
  · exact mul_nonneg (h2.nonneg_f x hx y) (mul_nonneg (h2.nonneg_h x hx m θ) (h1.nonneg_pi x))
  · simp [h1.pi_eq_zero_of_notMem x hx]

/-- Nonnegativity of `componentMarginal`. -/
lemma componentMarginal_nonneg {μX : Measure X} {dom : Set X} {π : X → ℝ}
    {P : ℝ → X → X → ℝ} {f : X → Y → ℝ} {h : X → M → Θ → ℝ} {origin : M}
    {tMap : Y → M → M} {TMap : Y → Θ → Θ}
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    (m : M) (θ : Θ) (y : Y) :
    0 ≤ componentMarginal μX f h π m θ y :=
  componentMarginal_nonneg_of_integrable h1 (h2.toIntegrable h1) m θ y

/-- Every `dualityFamilyDensity` vanishes outside `dom`. -/
lemma dualityFamilyDensity_eq_zero_of_notMem {μX : Measure X} {dom : Set X} {π : X → ℝ}
    {P : ℝ → X → X → ℝ} (h1 : IsReversibleSignalDensity μX dom π P)
    (h : X → M → Θ → ℝ) {x : X} (hx : x ∉ dom) (m : M) (θ : Θ) :
    dualityFamilyDensity h π x m θ = 0 := by
  rw [dualityFamilyDensity_apply, h1.pi_eq_zero_of_notMem x hx, mul_zero]

/-- When `π` is `μX`-a.e. strictly positive on `dom`, Bayesian conjugacy at the level of `g`
cancels `π` to yield `f x y * h x m θ = μ_{m,θ}(y) * h x (t y m) (T y θ)` `μX`-a.e. on `dom`. -/
lemma conjugate_dualityFun_ae {μX : Measure X} {dom : Set X} {π : X → ℝ}
    {f : X → Y → ℝ} {h : X → M → Θ → ℝ} {origin : M}
    {tMap : Y → M → M} {TMap : Y → Θ → Θ}
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    (hπ_pos : ∀ᵐ x ∂μX, x ∈ dom → 0 < π x) (y : Y) (m : M) (θ : Θ) :
    ∀ᵐ x ∂μX, x ∈ dom →
      f x y * h x m θ =
        componentMarginal μX f h π m θ y * h x (tMap y m) (TMap y θ) := by
  filter_upwards [hπ_pos] with x hx_pos hx_dom
  have hconj := h2.conjugate y m θ x hx_dom
  have hpi : π x ≠ 0 := (hx_pos hx_dom).ne'
  rw [componentMarginal_apply]
  have hL : (f x y * h x m θ) * π x = f x y * (h x m θ * π x) := by ring
  have hR : (∫ x', f x' y * (h x' m θ * π x') ∂μX) * (h x (tMap y m) (TMap y θ) * π x) =
      ((∫ x', f x' y * (h x' m θ * π x') ∂μX) * h x (tMap y m) (TMap y θ)) * π x := by ring
  exact mul_right_cancel₀ hpi (hL.trans (hconj.trans hR))

/-- **Discrete duality property**: `pDual t θ m n` gives transition probabilities on the discrete
dual space `M` accompanied by deterministic flow `ΘFlow t θ`, satisfying the expectation duality
identity $\mathbb{E}_x[h(X_t, \mathbf{m}, \theta)] =
\mathbb{E}_{\mathbf{m}}[h(x, M_t, \Theta_t(\theta))]$ for `t > 0`. -/
structure IsDiscreteDualProcess (μX : Measure X) (dom : Set X) (P : ℝ → X → X → ℝ)
    (h : X → M → Θ → ℝ) (ΘFlow : ℝ → Θ → Θ) (pDual : ℝ → Θ → M → M → ℝ) : Prop where
  /-- Nonnegativity of dual transition probabilities for `t ≥ 0`. -/
  nonneg_pDual : ∀ t ≥ 0, ∀ θ m n, 0 ≤ pDual t θ m n
  /-- Summability of dual transition probabilities over target states `n` for `t ≥ 0`. -/
  summable_pDual : ∀ t ≥ 0, ∀ θ m, Summable (fun n ↦ pDual t θ m n)
  /-- Unit total probability mass of the dual transitions for `t ≥ 0`. -/
  tsum_pDual : ∀ t ≥ 0, ∀ θ m, ∑' n, pDual t θ m n = 1
  /-- Integrability of `x' ↦ h x' m θ * P t x x'` for `x ∈ dom`, `t > 0`. -/
  integrable_h_mul_trans : ∀ t > 0, ∀ x ∈ dom, ∀ m θ,
    Integrable (fun x' ↦ h x' m θ * P t x x') μX
  /-- Summability of the dual expectation series
  $\sum_{\mathbf{n}} p_{\mathbf{m},\mathbf{n}}(t;\theta) h(x, \mathbf{n}, \Theta_t(\theta))$
  for `x ∈ dom`, `t > 0`. -/
  summable_pDual_mul_h : ∀ t > 0, ∀ x ∈ dom, ∀ m θ,
    Summable (fun n ↦ pDual t θ m n * h x n (ΘFlow t θ))
  /-- Expectation duality identity
  $\int_{\mathcal{X}} h(x', \mathbf{m}, \theta) P_t(x' \mid x)\,\mathrm{d}x'
  = \sum_{\mathbf{n} \in \mathcal{M}} p_{\mathbf{m}, \mathbf{n}}(t; \theta)
  h(x, \mathbf{n}, \Theta_t(\theta))$ for `t > 0`. -/
  duality_identity : ∀ t > 0, ∀ x ∈ dom, ∀ m θ,
    ∫ x', h x' m θ * P t x x' ∂μX = ∑' n, pDual t θ m n * h x n (ΘFlow t θ)

/-- Single-component propagation identity: under reversibility and discrete duality, for `t > 0`,
$\psi_t(g(\cdot, \mathbf{m}, \theta))(x') =
\sum_{\mathbf{n} \in \mathcal{M}} p_{\mathbf{m}, \mathbf{n}}(t; \theta)
g(x', \mathbf{n}, \Theta_t(\theta))$. -/
theorem propOp_dualityFamilyDensity {μX : Measure X} {dom : Set X} {π : X → ℝ}
    {P : ℝ → X → X → ℝ} {h : X → M → Θ → ℝ} {ΘFlow : ℝ → Θ → Θ}
    {pDual : ℝ → Θ → M → M → ℝ}
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {t : ℝ} (ht : 0 < t) (m : M) (θ : Θ) (x' : X) :
    propOp μX P t (fun x ↦ dualityFamilyDensity h π x m θ) x' =
      ∑' n, pDual t θ m n * dualityFamilyDensity h π x' n (ΘFlow t θ) := by
  rw [propOp_apply]
  by_cases hx' : x' ∈ dom
  · have hrev : (fun x ↦ dualityFamilyDensity h π x m θ * P t x x') =
        fun x ↦ π x' * (h x m θ * P t x' x) := by
      ext x
      rw [dualityFamilyDensity_apply]
      calc (h x m θ * π x) * P t x x' = h x m θ * (π x * P t x x') := by ring
        _ = h x m θ * (π x' * P t x' x) := by rw [h1.reversible_everywhere ht x x']
        _ = π x' * (h x m θ * P t x' x) := by ring
    rw [hrev, integral_const_mul, h3.duality_identity t ht x' hx' m θ]
    have hsum : Summable fun n ↦ pDual t θ m n * h x' n (ΘFlow t θ) :=
      h3.summable_pDual_mul_h t ht x' hx' m θ
    rw [← hsum.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [dualityFamilyDensity_apply]
    ring
  · simp [h1.trans_eq_zero_of_notMem t ht _ x' hx', h1.pi_eq_zero_of_notMem x' hx']

/-- **Product stability property**: products of duality functions close up to a state-independent
factor $C_{\mathbf{m},\mathbf{m}',\theta,\theta'}$, i.e.,
$h(x,\mathbf{m},\theta) h(x,\mathbf{m}',\theta') =
C_{\mathbf{m},\mathbf{m}',\theta,\theta'} h(x, d(\mathbf{m},\mathbf{m}'), e(\theta,\theta'))$. -/
structure IsDualityProductStable (dom : Set X) (h : X → M → Θ → ℝ)
    (d : M → M → M) (e : Θ → Θ → Θ) (C : M → M → Θ → Θ → ℝ) : Prop where
  /-- Nonnegativity of the product-stability constant. -/
  nonneg_C : ∀ m m' θ θ', 0 ≤ C m m' θ θ'
  /-- Multiplicative closure identity on `dom`. -/
  prod_eq : ∀ x ∈ dom, ∀ m m' θ θ',
    h x m θ * h x m' θ' = C m m' θ θ' * h x (d m m') (e θ θ')

end Assumptions

/-! ### Jansen–Kurt generator-to-semigroup duality bridge -/

section JansenKurt

/-- **Jansen–Kurt semigroup interpolation lemma (interior differentiability)**: if
$s \mapsto \Phi(s, t - s)$ is continuous on $[0, t]$, $\Phi$ is Fréchet differentiable on
$(0, t) \times (0, t)$, and $\partial_1 \Phi(s, t - s) = \partial_2 \Phi(s, t - s)$ for all
$s \in (0, t)$, then $\Phi(t, 0) = \Phi(0, t)$. -/
theorem jansenKurt_semigroup_duality_of_continuousOn {Φ : ℝ → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    {d₁ d₂ : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun s ↦ Φ s (t - s)) (Icc 0 t))
    (hdiff : ∀ s ∈ Ioo 0 t, ∀ u ∈ Ioo 0 t,
      HasFDerivAt (Function.uncurry Φ)
        (d₁ s u • ContinuousLinearMap.fst ℝ ℝ ℝ + d₂ s u • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (s, u))
    (hmatch : ∀ s ∈ Ioo 0 t, d₁ s (t - s) = d₂ s (t - s)) :
    Φ t 0 = Φ 0 t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · let γ : ℝ → ℝ × ℝ := fun s ↦ (s, t - s)
    let φ : ℝ → ℝ := fun s ↦ Φ s (t - s)
    have hγ : ∀ s : ℝ, HasDerivAt γ (1, (-1 : ℝ)) s := fun s ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ r) 1 s := hasDerivAt_id s
      have h2 : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s := by
        simpa using (hasDerivAt_const s t).fun_sub (hasDerivAt_id s)
      exact h1.prodMk h2
    have hφ_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt φ 0 s := fun s hs ↦ by
      have hu : t - s ∈ Ioo 0 t := ⟨sub_pos.mpr hs.2, sub_lt_self t hs.1⟩
      have hcomp := (hdiff s hs (t - s) hu).comp_hasDerivAt s (hγ s)
      have hzero : (d₁ s (t - s) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          d₂ s (t - s) • ContinuousLinearMap.snd ℝ ℝ ℝ) (1, (-1 : ℝ)) = 0 := by
        simp [hmatch s hs]
      rw [hzero] at hcomp
      exact hcomp
    have hconst : ∀ s ∈ Ioo 0 t, φ s = φ (t / 2) := fun s hs ↦ by
      have hmid : t / 2 ∈ Ioo 0 t := ⟨by linarith, by linarith⟩
      rcases le_total s (t / 2) with hle | hle
      · have hnorm : ‖φ (t / 2) - φ s‖ ≤ 0 * ‖t / 2 - s‖ :=
          (convex_Icc s (t / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun r (hr : r ∈ Icc s (t / 2)) ↦ (hφ_deriv r ⟨lt_of_lt_of_le hs.1 hr.1,
              lt_of_le_of_lt hr.2 hmid.2⟩).hasDerivWithinAt)
            (fun _ _ ↦ by norm_num) ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩
        rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
        exact hnorm.symm
      · have hnorm : ‖φ s - φ (t / 2)‖ ≤ 0 * ‖s - t / 2‖ :=
          (convex_Icc (t / 2) s).norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun r (hr : r ∈ Icc (t / 2) s) ↦ (hφ_deriv r ⟨lt_of_lt_of_le hmid.1 hr.1,
              lt_of_le_of_lt hr.2 hs.2⟩).hasDerivWithinAt)
            (fun _ _ ↦ by norm_num) ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩
        rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
        exact hnorm
    let seq0 : ℕ → ℝ := fun n ↦ t / ((n : ℝ) + 2)
    let seqt : ℕ → ℝ := fun n ↦ t - t / ((n : ℝ) + 2)
    have hmem0 : ∀ n : ℕ, seq0 n ∈ Ioo 0 t := fun n ↦ by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hd : (1 : ℝ) < (n : ℝ) + 2 := by linarith
      exact ⟨by positivity, div_lt_self ht_pos hd⟩
    have hmemt : ∀ n : ℕ, seqt n ∈ Ioo 0 t := fun n ↦ by
      obtain ⟨h1, h2⟩ := hmem0 n
      exact ⟨sub_pos.mpr h2, sub_lt_self t h1⟩
    have htend : Tendsto (fun n : ℕ ↦ t / ((n : ℝ) + 2)) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htend0 : Tendsto seq0 atTop (nhdsWithin 0 (Icc 0 t)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq0 htend
        (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hmem0 n))
    have htendt : Tendsto seqt atTop (nhdsWithin t (Icc 0 t)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seqt
        (by simpa using tendsto_const_nhds.sub htend)
        (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hmemt n))
    have hlim0 : Tendsto (φ ∘ seq0) atTop (nhds (φ 0)) :=
      (hcont 0 ⟨le_rfl, ht⟩).tendsto.comp htend0
    have hlimt : Tendsto (φ ∘ seqt) atTop (nhds (φ t)) :=
      (hcont t ⟨ht, le_rfl⟩).tendsto.comp htendt
    have hc0 : Tendsto (φ ∘ seq0) atTop (nhds (φ (t / 2))) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hconst _ (hmem0 n)).symm)
    have hct : Tendsto (φ ∘ seqt) atTop (nhds (φ (t / 2))) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hconst _ (hmemt n)).symm)
    have heq : φ t = φ 0 := (tendsto_nhds_unique hlimt hct).trans (tendsto_nhds_unique hc0 hlim0)
    simpa [φ] using heq

/-- **Jansen–Kurt semigroup interpolation lemma**: if a two-parameter interpolation
$\Phi(s, u)$ (representing $(P_s Q_u H)(x, m)$) is differentiable on
$[0, t] \times [0, t]$ and satisfies the generator-matching condition
$\partial_1 \Phi(s, t - s) = \partial_2 \Phi(s, t - s)$ along $0 \le s \le t$, then
$\Phi(t, 0) = \Phi(0, t)$. -/
theorem jansenKurt_semigroup_duality {Φ : ℝ → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    {d₁ d₂ : ℝ → ℝ → ℝ}
    (hdiff : ∀ s ∈ Icc 0 t, ∀ u ∈ Icc 0 t,
      HasFDerivAt (Function.uncurry Φ)
        (d₁ s u • ContinuousLinearMap.fst ℝ ℝ ℝ + d₂ s u • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (s, u))
    (hmatch : ∀ s ∈ Icc 0 t, d₁ s (t - s) = d₂ s (t - s)) :
    Φ t 0 = Φ 0 t := by
  refine jansenKurt_semigroup_duality_of_continuousOn ht ?_
    (fun s hs u hu ↦ hdiff s (Ioo_subset_Icc_self hs) u (Ioo_subset_Icc_self hu))
    (fun s hs ↦ hmatch s (Ioo_subset_Icc_self hs))
  intro s hs
  have hγ : ContinuousAt (fun r : ℝ ↦ (r, t - r)) s :=
    continuousAt_id.prodMk (continuousAt_const.sub continuousAt_id)
  have hu : t - s ∈ Icc 0 t := ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩
  exact (ContinuousAt.comp (g := Function.uncurry Φ) (f := fun r : ℝ ↦ (r, t - r))
    (hdiff s hs (t - s) hu).continuousAt hγ).continuousWithinAt

end JansenKurt

end Papers.arxiv_2310_00599

end
