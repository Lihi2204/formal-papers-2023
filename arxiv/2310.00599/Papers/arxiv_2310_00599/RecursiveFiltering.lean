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

public import Papers.arxiv_2310_00599.GeneralFiltering

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Recursive Discrete-Dual Filtering and Exact Active-Support Algorithm

Recursive hidden Markov model predictive and filtering densities, forward discrete-dual mixture
weights, exact multi-step mixture representations, and the exact active-support filtering algorithm
from Guillaume Kon Kam King, Andrea Pandolfi, Marco Piretto, and Matteo Ruggiero, *Approximate
filtering via discrete dual processes* (`arXiv:2310.00599`, Section 3), proved under standard Lean
axioms.

## Main declarations

* `hmmFilterPredPair`, `hmmPredDensity`, `hmmFilterDensity`: recursive hidden Markov model
  predictive and filtering densities $\nu_{i|0:i-1}$ and $\nu_{i|0:i}$.
* `forwardWeightPair`, `forwardPredWeights`, `forwardWeights`: recursive discrete-dual mixture
  weights $w^{(i-1)'}$ and $w^{(i)}$.
* `dualityMixture_origin_eq_pi`: representation of the invariant prior density $\pi$ as the origin
  duality mixture when $h(\cdot, \mathbf{0}, \theta_0) = 1$ on `dom`.
* `cor_recursive_filtering`, `hmmFilterDensity_eq_dualityMixture`: one-step and multi-step exact
  countable-mixture representations of predictive and filtering densities.
* `dualReachable`, `activeSupport`, `FilteringAlgState`, `filteringAlgInit`, `filteringAlgStep`,
  `filteringAlg`, `filteringAlg_sound`: exact active-support filtering algorithm and its soundness
  invariant.

## Source correspondence

- `23.11.25_proofs.tex` (`arXiv:2310.00599`, Section 3, L385–505):
  - `\eqref{filtering distr general}` (L387) and `\eqref{predictive general}` (L391):
    `hmmFilterDensity`, `hmmPredDensity`.
  - Corollary `\ref{prop:rec_filtering}` (L415–439), `\eqref{prediction in thm}` (L420–425),
    `\eqref{filtering in thm}` (L429–436): `forwardPredWeights`, `forwardWeights`,
    `cor_recursive_filtering`, `hmmFilterDensity_eq_dualityMixture`.
  - Algorithm 1 `\label{algorithm}` (L443–504): `dualReachable`, `activeSupport`,
    `FilteringAlgState`, `filteringAlgInit`, `filteringAlgStep`, `filteringAlg`,
    `filteringAlg_sound`.

## Formalization Notes

- In Algorithm 1 (L477), $\mu_{\mathbf{n}, \vartheta_i}(Y_i)$ in the normalizing denominator
  abbreviates $\mu_{\mathbf{n}, \vartheta_{i|0:i-1}}(Y_i)$ matching the numerator.
-/

public section

noncomputable section

open MeasureTheory Set Filter

namespace Papers.arxiv_2310_00599

/-! ### Recursive HMM predictive/filtering densities and mixture weights -/

section RecursiveFiltering

variable {X Y M Θ : Type*} [MeasurableSpace X]

/-- Paired recursive hidden Markov model predictive and filtering densities
$(\nu_{i|0:i-1}, \nu_{i|0:i})$ starting from prior density $\nu_0$ over step $\Delta$. -/
def hmmFilterPredPair (μX : Measure X) (P : ℝ → X → X → ℝ) (f : X → Y → ℝ)
    (Δ : ℝ) (ν₀ : X → ℝ) (y : ℕ → Y) : ℕ → (X → ℝ) × (X → ℝ)
  | 0 => (ν₀, updateOp μX f (y 0) ν₀)
  | i + 1 =>
    let prevFilter := (hmmFilterPredPair μX P f Δ ν₀ y i).2
    let pred := propOp μX P Δ prevFilter
    (pred, updateOp μX f (y (i + 1)) pred)

/-- Predictive signal density $\nu_{i|0:i-1}$ at step $i$ prior to assimilating $y_i$. -/
def hmmPredDensity (μX : Measure X) (P : ℝ → X → X → ℝ) (f : X → Y → ℝ)
    (Δ : ℝ) (ν₀ : X → ℝ) (y : ℕ → Y) (i : ℕ) : X → ℝ :=
  (hmmFilterPredPair μX P f Δ ν₀ y i).1

/-- Definitional equality for `hmmPredDensity`. -/
lemma hmmPredDensity_def (μX : Measure X) (P : ℝ → X → X → ℝ) (f : X → Y → ℝ)
    (Δ : ℝ) (ν₀ : X → ℝ) (y : ℕ → Y) (i : ℕ) :
    hmmPredDensity μX P f Δ ν₀ y i = (hmmFilterPredPair μX P f Δ ν₀ y i).1 := by rfl

/-- Filtering signal density $\nu_{i|0:i}$ at step $i$ after assimilating $y_{0:i}$. -/
def hmmFilterDensity (μX : Measure X) (P : ℝ → X → X → ℝ) (f : X → Y → ℝ)
    (Δ : ℝ) (ν₀ : X → ℝ) (y : ℕ → Y) (i : ℕ) : X → ℝ :=
  (hmmFilterPredPair μX P f Δ ν₀ y i).2

/-- Definitional equality for `hmmFilterDensity`. -/
lemma hmmFilterDensity_def (μX : Measure X) (P : ℝ → X → X → ℝ) (f : X → Y → ℝ)
    (Δ : ℝ) (ν₀ : X → ℝ) (y : ℕ → Y) (i : ℕ) :
    hmmFilterDensity μX P f Δ ν₀ y i = (hmmFilterPredPair μX P f Δ ν₀ y i).2 := by rfl

/-- Initial predictive density $\nu_{0|0:-1} = \nu_0$. -/
@[simp, grind =] lemma hmmPredDensity_zero (μX : Measure X) (P : ℝ → X → X → ℝ)
    (f : X → Y → ℝ) (Δ : ℝ) (ν₀ : X → ℝ) (y : ℕ → Y) :
    hmmPredDensity μX P f Δ ν₀ y 0 = ν₀ := by rfl

/-- Forward propagation relation $\nu_{i+1|0:i} = \psi_\Delta(\nu_{i|0:i})$. -/
@[simp, grind =] lemma hmmPredDensity_succ (μX : Measure X) (P : ℝ → X → X → ℝ)
    (f : X → Y → ℝ) (Δ : ℝ) (ν₀ : X → ℝ) (y : ℕ → Y) (i : ℕ) :
    hmmPredDensity μX P f Δ ν₀ y (i + 1) =
      propOp μX P Δ (hmmFilterDensity μX P f Δ ν₀ y i) := by rfl

/-- Filtering update relation $\nu_{i|0:i} = \phi_{y_i}(\nu_{i|0:i-1})$. -/
@[simp, grind =] lemma hmmFilterDensity_apply (μX : Measure X) (P : ℝ → X → X → ℝ)
    (f : X → Y → ℝ) (Δ : ℝ) (ν₀ : X → ℝ) (y : ℕ → Y) (i : ℕ) (x : X) :
    hmmFilterDensity μX P f Δ ν₀ y i x =
      updateOp μX f (y i) (hmmPredDensity μX P f Δ ν₀ y i) x := by
  cases i <;> rfl

/-- Unapplied filtering update relation $\nu_{i|0:i} = \phi_{y_i}(\nu_{i|0:i-1})$. -/
lemma hmmFilterDensity_eq_updateOp (μX : Measure X) (P : ℝ → X → X → ℝ)
    (f : X → Y → ℝ) (Δ : ℝ) (ν₀ : X → ℝ) (y : ℕ → Y) (i : ℕ) :
    hmmFilterDensity μX P f Δ ν₀ y i =
      updateOp μX f (y i) (hmmPredDensity μX P f Δ ν₀ y i) := by
  cases i <;> rfl

/-- Paired recursive discrete-dual predictive and filtering weight sequences
$(w^{(i-1)'}, w^{(i)})$ initialized from unit mass at `origin` and parameter `θ₀`. -/
def forwardWeightPair (μX : Measure X) (f : X → Y → ℝ) (h : X → M → Θ → ℝ)
    (π : X → ℝ) (origin : M) (tMap : Y → M → M) (TMap : Y → Θ → Θ)
    (ΘFlow : ℝ → Θ → Θ) (pDual : ℝ → Θ → M → M → ℝ) (Δ : ℝ) (θ₀ : Θ) (y : ℕ → Y) :
    ℕ → (M → ℝ) × (M → ℝ)
  | 0 =>
    let wPred : M → ℝ := ({origin} : Set M).indicator 1
    (wPred, pushedUpdateWeights μX f h π tMap (y 0) (forwardPredParam TMap ΘFlow Δ θ₀ y 0) wPred)
  | i + 1 =>
    let prev := (forwardWeightPair μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i).2
    let wPred := propWeights pDual Δ (forwardParam TMap ΘFlow Δ θ₀ y i) prev
    (wPred,
      pushedUpdateWeights μX f h π tMap (y (i + 1))
        (forwardPredParam TMap ΘFlow Δ θ₀ y (i + 1)) wPred)

/-- Predictive mixture weights $w^{(i-1)'}$ at step $i$ prior to assimilating $y_i$. -/
def forwardPredWeights (μX : Measure X) (f : X → Y → ℝ) (h : X → M → Θ → ℝ)
    (π : X → ℝ) (origin : M) (tMap : Y → M → M) (TMap : Y → Θ → Θ)
    (ΘFlow : ℝ → Θ → Θ) (pDual : ℝ → Θ → M → M → ℝ) (Δ : ℝ) (θ₀ : Θ)
    (y : ℕ → Y) (i : ℕ) : M → ℝ :=
  (forwardWeightPair μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i).1

/-- Definitional equality for `forwardPredWeights`. -/
lemma forwardPredWeights_def (μX : Measure X) (f : X → Y → ℝ) (h : X → M → Θ → ℝ)
    (π : X → ℝ) (origin : M) (tMap : Y → M → M) (TMap : Y → Θ → Θ)
    (ΘFlow : ℝ → Θ → Θ) (pDual : ℝ → Θ → M → M → ℝ) (Δ : ℝ) (θ₀ : Θ)
    (y : ℕ → Y) (i : ℕ) :
    forwardPredWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i =
      (forwardWeightPair μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i).1 := by rfl

/-- Updated filtering mixture weights $w^{(i)}$ at step $i$ after assimilating $y_i$. -/
def forwardWeights (μX : Measure X) (f : X → Y → ℝ) (h : X → M → Θ → ℝ)
    (π : X → ℝ) (origin : M) (tMap : Y → M → M) (TMap : Y → Θ → Θ)
    (ΘFlow : ℝ → Θ → Θ) (pDual : ℝ → Θ → M → M → ℝ) (Δ : ℝ) (θ₀ : Θ)
    (y : ℕ → Y) (i : ℕ) : M → ℝ :=
  (forwardWeightPair μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i).2

/-- Definitional equality for `forwardWeights`. -/
lemma forwardWeights_def (μX : Measure X) (f : X → Y → ℝ) (h : X → M → Θ → ℝ)
    (π : X → ℝ) (origin : M) (tMap : Y → M → M) (TMap : Y → Θ → Θ)
    (ΘFlow : ℝ → Θ → Θ) (pDual : ℝ → Θ → M → M → ℝ) (Δ : ℝ) (θ₀ : Θ)
    (y : ℕ → Y) (i : ℕ) :
    forwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i =
      (forwardWeightPair μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i).2 := by rfl

/-- Initial predictive weights place unit mass at `origin`. -/
@[simp, grind =] lemma forwardPredWeights_zero (μX : Measure X) (f : X → Y → ℝ)
    (h : X → M → Θ → ℝ) (π : X → ℝ) (origin : M) (tMap : Y → M → M) (TMap : Y → Θ → Θ)
    (ΘFlow : ℝ → Θ → Θ) (pDual : ℝ → Θ → M → M → ℝ) (Δ : ℝ) (θ₀ : Θ) (y : ℕ → Y) :
    forwardPredWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y 0 =
      ({origin} : Set M).indicator 1 := by rfl

/-- Step propagation relation for `forwardPredWeights`. -/
@[simp, grind =] lemma forwardPredWeights_succ (μX : Measure X) (f : X → Y → ℝ)
    (h : X → M → Θ → ℝ) (π : X → ℝ) (origin : M) (tMap : Y → M → M) (TMap : Y → Θ → Θ)
    (ΘFlow : ℝ → Θ → Θ) (pDual : ℝ → Θ → M → M → ℝ) (Δ : ℝ) (θ₀ : Θ)
    (y : ℕ → Y) (i : ℕ) :
    forwardPredWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y (i + 1) =
      propWeights pDual Δ (forwardParam TMap ΘFlow Δ θ₀ y i)
        (forwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i) := by rfl

/-- Step update relation for `forwardWeights`. -/
@[simp, grind =] lemma forwardWeights_apply (μX : Measure X) (f : X → Y → ℝ)
    (h : X → M → Θ → ℝ) (π : X → ℝ) (origin : M) (tMap : Y → M → M) (TMap : Y → Θ → Θ)
    (ΘFlow : ℝ → Θ → Θ) (pDual : ℝ → Θ → M → M → ℝ) (Δ : ℝ) (θ₀ : Θ)
    (y : ℕ → Y) (i : ℕ) (m : M) :
    forwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i m =
      pushedUpdateWeights μX f h π tMap (y i) (forwardPredParam TMap ΘFlow Δ θ₀ y i)
        (forwardPredWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i) m := by
  cases i <;> rfl

/-- Unapplied step update relation for `forwardWeights`. -/
lemma forwardWeights_eq_pushedUpdateWeights (μX : Measure X) (f : X → Y → ℝ)
    (h : X → M → Θ → ℝ) (π : X → ℝ) (origin : M) (tMap : Y → M → M) (TMap : Y → Θ → Θ)
    (ΘFlow : ℝ → Θ → Θ) (pDual : ℝ → Θ → M → M → ℝ) (Δ : ℝ) (θ₀ : Θ)
    (y : ℕ → Y) (i : ℕ) :
    forwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i =
      pushedUpdateWeights μX f h π tMap (y i) (forwardPredParam TMap ΘFlow Δ θ₀ y i)
        (forwardPredWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i) := by
  cases i <;> rfl

/-- Representation of the invariant prior density `π` as the origin duality mixture when
$h(\cdot, \mathbf{0}, \theta_0) = 1$ on `dom`. -/
lemma dualityMixture_origin_eq_pi {μX : Measure X} {dom : Set X} {π : X → ℝ}
    {P : ℝ → X → X → ℝ} (h1 : IsReversibleSignalDensity μX dom π P)
    {h : X → M → Θ → ℝ} {origin : M} {θ₀ : Θ}
    (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1) :
    dualityMixture h π (({origin} : Set M).indicator 1) θ₀ = π := by
  classical
  ext x
  rw [dualityMixture_apply]
  have hite : (fun m ↦ ({origin} : Set M).indicator (1 : M → ℝ) m *
      dualityFamilyDensity h π x m θ₀) =
      fun m ↦ if m = origin then dualityFamilyDensity h π x origin θ₀ else 0 := by
    ext m
    rcases eq_or_ne m origin with rfl | hm
    · simp
    · simp [hm]
  rw [hite, tsum_ite_eq, dualityFamilyDensity_apply]
  by_cases hx : x ∈ dom
  · rw [hθ₀ x hx, one_mul]
  · rw [h1.pi_eq_zero_of_notMem x hx, mul_zero]

/-- One-step recursive prediction and filtering mixture formulas under
`IsIntegrableConjugateDualityFamily`. -/
theorem cor_recursive_filtering_of_integrable [Countable M]
    {μX : Measure X} {dom : Set X} {π : X → ℝ} {P : ℝ → X → X → ℝ}
    {f : X → Y → ℝ} {h : X → M → Θ → ℝ} {origin : M}
    {tMap : Y → M → M} {TMap : Y → Θ → Θ}
    {ΘFlow : ℝ → Θ → Θ} {pDual : ℝ → Θ → M → M → ℝ}
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {Δ : ℝ} (hΔ : 0 < Δ) (ν₀ : X → ℝ) (θ₀ : Θ) (y : ℕ → Y) (i : ℕ)
    {wPrev : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ wPrev m) (hw_sum : Summable wPrev)
    (hw_one : ∑' m, wPrev m = 1)
    (hfilter : hmmFilterDensity μX P f Δ ν₀ y i =ᵐ[μX]
      dualityMixture h π wPrev (forwardParam TMap ΘFlow Δ θ₀ y i)) :
    let wPred := propWeights pDual Δ (forwardParam TMap ΘFlow Δ θ₀ y i) wPrev
    let θPred := forwardPredParam TMap ΘFlow Δ θ₀ y (i + 1)
    let wNext := pushedUpdateWeights μX f h π tMap (y (i + 1)) θPred wPred
    (∀ m, 0 ≤ wPred m) ∧ Summable wPred ∧ (∑' m, wPred m = 1) ∧
    (∀ x : X, hmmPredDensity μX P f Δ ν₀ y (i + 1) x = dualityMixture h π wPred θPred x) ∧
    (0 < marginalLikelihood μX f (hmmPredDensity μX P f Δ ν₀ y (i + 1)) (y (i + 1)) →
      (∀ m, 0 ≤ wNext m) ∧ Summable wNext ∧ (∑' m, wNext m = 1) ∧
      ∀ x : X, hmmFilterDensity μX P f Δ ν₀ y (i + 1) x =
        dualityMixture h π wNext (forwardParam TMap ΘFlow Δ θ₀ y (i + 1)) x) := by
  dsimp only
  let θPrev := forwardParam TMap ΘFlow Δ θ₀ y i
  have hwPred_nn := propWeights_nonneg h3 hΔ.le θPrev hw_nonneg
  have hwPred_sum := summable_propWeights h3 hΔ.le θPrev hw_nonneg hw_sum
  have hwPred_one := tsum_propWeights h3 hΔ.le θPrev hw_nonneg hw_sum hw_one
  have hpred_eq : ∀ x : X, hmmPredDensity μX P f Δ ν₀ y (i + 1) x =
      dualityMixture h π (propWeights pDual Δ θPrev wPrev)
        (forwardPredParam TMap ΘFlow Δ θ₀ y (i + 1)) x := fun x ↦ by
    rw [hmmPredDensity_succ, propOp_apply, forwardPredParam_succ,
      ← propOp_dualityMixture_of_integrable h1 h2 h3 hΔ hw_nonneg hw_sum θPrev x, propOp_apply]
    refine integral_congr_ae ?_
    filter_upwards [hfilter] with z hz
    exact congrArg (· * P Δ z x) hz
  have hpred_fn := funext hpred_eq
  refine ⟨hwPred_nn, hwPred_sum, hwPred_one, hpred_eq, fun hmarg ↦ ?_⟩
  rw [hpred_fn] at hmarg
  obtain ⟨hNext_nn, hNext_sum, hNext_one, hNext_eq⟩ :=
    updateOp_dualityMixture_pushed_of_integrable h1 h2 hwPred_nn hwPred_sum
      (forwardPredParam TMap ΘFlow Δ θ₀ y (i + 1)) hmarg
  refine ⟨hNext_nn, hNext_sum, hNext_one, fun x ↦ ?_⟩
  rw [hmmFilterDensity_apply, hpred_fn, forwardParam_apply (TMap := TMap) (i := i + 1)]
  exact hNext_eq x

/-- One-step recursive prediction and filtering mixture formulas for a reversible signal,
conjugate duality family, and discrete dual process. -/
theorem cor_recursive_filtering [Countable M]
    {μX : Measure X} {dom : Set X} {π : X → ℝ} {P : ℝ → X → X → ℝ}
    {f : X → Y → ℝ} {h : X → M → Θ → ℝ} {origin : M}
    {tMap : Y → M → M} {TMap : Y → Θ → Θ}
    {ΘFlow : ℝ → Θ → Θ} {pDual : ℝ → Θ → M → M → ℝ}
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {Δ : ℝ} (hΔ : 0 < Δ) (ν₀ : X → ℝ) (θ₀ : Θ) (y : ℕ → Y) (i : ℕ)
    {wPrev : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ wPrev m) (hw_sum : Summable wPrev)
    (hw_one : ∑' m, wPrev m = 1)
    (hfilter : hmmFilterDensity μX P f Δ ν₀ y i =ᵐ[μX]
      dualityMixture h π wPrev (forwardParam TMap ΘFlow Δ θ₀ y i)) :
    let wPred := propWeights pDual Δ (forwardParam TMap ΘFlow Δ θ₀ y i) wPrev
    let θPred := forwardPredParam TMap ΘFlow Δ θ₀ y (i + 1)
    let wNext := pushedUpdateWeights μX f h π tMap (y (i + 1)) θPred wPred
    (∀ m, 0 ≤ wPred m) ∧ Summable wPred ∧ (∑' m, wPred m = 1) ∧
    (∀ x : X, hmmPredDensity μX P f Δ ν₀ y (i + 1) x = dualityMixture h π wPred θPred x) ∧
    (0 < marginalLikelihood μX f (hmmPredDensity μX P f Δ ν₀ y (i + 1)) (y (i + 1)) →
      (∀ m, 0 ≤ wNext m) ∧ Summable wNext ∧ (∑' m, wNext m = 1) ∧
      ∀ x : X, hmmFilterDensity μX P f Δ ν₀ y (i + 1) x =
        dualityMixture h π wNext (forwardParam TMap ΘFlow Δ θ₀ y (i + 1)) x) :=
  cor_recursive_filtering_of_integrable h1 (h2.toIntegrable h1) h3 hΔ ν₀ θ₀ y i
    hw_nonneg hw_sum hw_one hfilter

/-- Multi-step exact mixture representation of predictive and filtering densities starting from
the invariant prior `π` under `IsIntegrableConjugateDualityFamily`. -/
theorem hmmFilterDensity_eq_dualityMixture_of_integrable [Countable M]
    {μX : Measure X} {dom : Set X} {π : X → ℝ} {P : ℝ → X → X → ℝ}
    {f : X → Y → ℝ} {h : X → M → Θ → ℝ} {origin : M}
    {tMap : Y → M → M} {TMap : Y → Θ → Θ}
    {ΘFlow : ℝ → Θ → Θ} {pDual : ℝ → Θ → M → M → ℝ}
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {Δ : ℝ} (hΔ : 0 < Δ) {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1)
    (y : ℕ → Y) (i : ℕ)
    (hmarg : ∀ k ≤ i, 0 < marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)) :
    let wPred := forwardPredWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i
    let wFilt := forwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i
    (∀ m, 0 ≤ wPred m) ∧ Summable wPred ∧ (∑' m, wPred m = 1) ∧
    (∀ x : X, hmmPredDensity μX P f Δ π y i x =
      dualityMixture h π wPred (forwardPredParam TMap ΘFlow Δ θ₀ y i) x) ∧
    (∀ m, 0 ≤ wFilt m) ∧ Summable wFilt ∧ (∑' m, wFilt m = 1) ∧
    ∀ x : X, hmmFilterDensity μX P f Δ π y i x =
      dualityMixture h π wFilt (forwardParam TMap ΘFlow Δ θ₀ y i) x := by
  classical
  induction i with
  | zero =>
    dsimp only
    have hw0_nn : ∀ m, 0 ≤
        forwardPredWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y 0 m := fun m ↦ by
      rw [forwardPredWeights_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) m
    have hw0_sum : Summable
        (forwardPredWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y 0) := by
      rw [forwardPredWeights_zero]
      exact summable_of_ne_finset_zero (s := {origin}) fun m hm ↦
        Set.indicator_of_notMem (by simpa using hm) 1
    have hw0_one : ∑' m,
        forwardPredWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y 0 m = 1 := by
      rw [forwardPredWeights_zero]
      have hite : ({origin} : Set M).indicator (1 : M → ℝ) =
          fun m ↦ if m = origin then (1 : ℝ) else 0 := by
        ext m; by_cases hm : m = origin <;> simp [hm]
      rw [hite, tsum_ite_eq]
    have hpred0_fn : hmmPredDensity μX P f Δ π y 0 =
        dualityMixture h π (forwardPredWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y 0)
          (forwardPredParam TMap ΘFlow Δ θ₀ y 0) := by
      rw [hmmPredDensity_zero, forwardPredParam_zero, forwardPredWeights_zero,
        dualityMixture_origin_eq_pi h1 hθ₀]
    have hmarg0 := hpred0_fn ▸ hmarg 0 le_rfl
    obtain ⟨hF_nn, hF_sum, hF_one, hF_eq⟩ :=
      updateOp_dualityMixture_pushed_of_integrable h1 h2 hw0_nn hw0_sum
        (forwardPredParam TMap ΘFlow Δ θ₀ y 0) hmarg0
    have hwF_eq := forwardWeights_eq_pushedUpdateWeights μX f h π origin tMap TMap ΘFlow pDual
      Δ θ₀ y 0
    refine ⟨hw0_nn, hw0_sum, hw0_one, congrFun hpred0_fn, ?_, ?_, ?_, fun x ↦ ?_⟩
    · intro m; rw [hwF_eq]; exact hF_nn m
    · rw [hwF_eq]; exact hF_sum
    · rw [hwF_eq]; exact hF_one
    · rw [hmmFilterDensity_apply, hpred0_fn, hwF_eq, forwardParam_apply (TMap := TMap) (i := 0)]
      exact hF_eq x
  | succ i ih =>
    dsimp only
    obtain ⟨_, _, _, _, hwF_nn, hwF_sum, hwF_one, hF_eq⟩ :=
      ih fun k hk ↦ hmarg k (Nat.le_succ_of_le hk)
    obtain ⟨hwP_nn, hwP_sum, hwP_one, hP_eq, hUpd⟩ :=
      cor_recursive_filtering_of_integrable h1 h2 h3 hΔ π θ₀ y i
        hwF_nn hwF_sum hwF_one (Filter.Eventually.of_forall hF_eq)
    obtain ⟨hwN_nn, hwN_sum, hwN_one, hN_eq⟩ := hUpd (hmarg (i + 1) le_rfl)
    have hwN_fn := forwardWeights_eq_pushedUpdateWeights μX f h π origin tMap TMap ΘFlow pDual
      Δ θ₀ y (i + 1)
    rw [hwN_fn, forwardPredWeights_succ]
    exact ⟨hwP_nn, hwP_sum, hwP_one, hP_eq, hwN_nn, hwN_sum, hwN_one, hN_eq⟩

/-- Multi-step exact mixture representation of predictive and filtering densities starting from
the invariant prior `π` for a reversible signal, conjugate duality family, and discrete dual
process. -/
theorem hmmFilterDensity_eq_dualityMixture [Countable M]
    {μX : Measure X} {dom : Set X} {π : X → ℝ} {P : ℝ → X → X → ℝ}
    {f : X → Y → ℝ} {h : X → M → Θ → ℝ} {origin : M}
    {tMap : Y → M → M} {TMap : Y → Θ → Θ}
    {ΘFlow : ℝ → Θ → Θ} {pDual : ℝ → Θ → M → M → ℝ}
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {Δ : ℝ} (hΔ : 0 < Δ) {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1)
    (y : ℕ → Y) (i : ℕ)
    (hmarg : ∀ k ≤ i, 0 < marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)) :
    let wPred := forwardPredWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i
    let wFilt := forwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i
    (∀ m, 0 ≤ wPred m) ∧ Summable wPred ∧ (∑' m, wPred m = 1) ∧
    (∀ x : X, hmmPredDensity μX P f Δ π y i x =
      dualityMixture h π wPred (forwardPredParam TMap ΘFlow Δ θ₀ y i) x) ∧
    (∀ m, 0 ≤ wFilt m) ∧ Summable wFilt ∧ (∑' m, wFilt m = 1) ∧
    ∀ x : X, hmmFilterDensity μX P f Δ π y i x =
      dualityMixture h π wFilt (forwardParam TMap ΘFlow Δ θ₀ y i) x :=
  hmmFilterDensity_eq_dualityMixture_of_integrable h1 (h2.toIntegrable h1) h3 hΔ hθ₀ y i hmarg

end RecursiveFiltering

/-! ### Exact active-support recursive filtering algorithm and soundness -/

section FilteringAlgorithm

variable {X Y M Θ : Type*} [MeasurableSpace X]

/-- Dual state subset $\mathcal{B}(S) = \bigcup_{\mathbf{m} \in S} \{\mathbf{n} \in \mathcal{M}
\mid p_{\mathbf{m}, \mathbf{n}}(\Delta; \theta) > 0\}$ reachable in one $\Delta$-step from $S$. -/
def dualReachable (pDual : ℝ → Θ → M → M → ℝ) (Δ : ℝ) (θ : Θ) (S : Set M) : Set M :=
  ⋃ m ∈ S, {n : M | 0 < pDual Δ θ m n}

/-- Definitional equality for `dualReachable`. -/
lemma dualReachable_def (pDual : ℝ → Θ → M → M → ℝ) (Δ : ℝ) (θ : Θ) (S : Set M) :
    dualReachable pDual Δ θ S = ⋃ m ∈ S, {n : M | 0 < pDual Δ θ m n} := by rfl

/-- Membership characterization for `dualReachable`. -/
@[simp, grind =] lemma mem_dualReachable_iff (pDual : ℝ → Θ → M → M → ℝ) (Δ : ℝ)
    (θ : Θ) (S : Set M) (n : M) :
    n ∈ dualReachable pDual Δ θ S ↔ ∃ m ∈ S, 0 < pDual Δ θ m n := by
  simp [dualReachable]

/-- Strictly positive weight support $\{\mathbf{m} \in \mathcal{M} \mid w_{\mathbf{m}} > 0\}$. -/
def activeSupport (w : M → ℝ) : Set M :=
  {m : M | 0 < w m}

/-- Definitional equality for `activeSupport`. -/
lemma activeSupport_def (w : M → ℝ) :
    activeSupport w = {m : M | 0 < w m} := by rfl

/-- Membership characterization for `activeSupport`. -/
@[simp, grind =] lemma mem_activeSupport_iff (w : M → ℝ) (m : M) :
    m ∈ activeSupport w ↔ 0 < w m := by rfl

/-- Output state $(\vartheta_{i|0:i}, \mathcal{M}_{i|0:i}, W_i)$ of the active-support filtering
recursion at step $i$. -/
structure FilteringAlgState (M Θ : Type*) where
  /-- Updated deterministic parameter $\vartheta_{i|0:i}$. -/
  param : Θ
  /-- Active dual multi-index support $\mathcal{M}_{i|0:i} \subseteq \mathcal{M}$. -/
  support : Set M
  /-- Mixture weight table $W_i : \mathcal{M} \to \mathbb{R}$. -/
  weights : M → ℝ

/-- Initialization step setting $\vartheta_{0|0} = T(y_0, \theta_0)$,
$\mathcal{M}_{0|0} = \{t(y_0, \mathbf{0})\}$, and unit weight on $t(y_0, \mathbf{0})$. -/
def filteringAlgInit (origin : M) (tMap : Y → M → M) (TMap : Y → Θ → Θ)
    (θ₀ : Θ) (y₀ : Y) : FilteringAlgState M Θ where
  param := TMap y₀ θ₀
  support := {tMap y₀ origin}
  weights := ({tMap y₀ origin} : Set M).indicator 1

/-- Definitional equality for `filteringAlgInit`. -/
lemma filteringAlgInit_def (origin : M) (tMap : Y → M → M) (TMap : Y → Θ → Θ)
    (θ₀ : Θ) (y₀ : Y) :
    filteringAlgInit origin tMap TMap θ₀ y₀ =
      ⟨TMap y₀ θ₀, {tMap y₀ origin}, ({tMap y₀ origin} : Set M).indicator 1⟩ := by rfl

/-- Parameter field of `filteringAlgInit`. -/
@[simp, grind =] lemma filteringAlgInit_param (origin : M) (tMap : Y → M → M)
    (TMap : Y → Θ → Θ) (θ₀ : Θ) (y₀ : Y) :
    (filteringAlgInit origin tMap TMap θ₀ y₀).param = TMap y₀ θ₀ := by rfl

/-- Support field of `filteringAlgInit`. -/
@[simp, grind =] lemma filteringAlgInit_support (origin : M) (tMap : Y → M → M)
    (TMap : Y → Θ → Θ) (θ₀ : Θ) (y₀ : Y) :
    (filteringAlgInit origin tMap TMap θ₀ y₀).support = {tMap y₀ origin} := by rfl

/-- Weights field of `filteringAlgInit`. -/
@[simp, grind =] lemma filteringAlgInit_weights (origin : M) (tMap : Y → M → M)
    (TMap : Y → Θ → Θ) (θ₀ : Θ) (y₀ : Y) :
    (filteringAlgInit origin tMap TMap θ₀ y₀).weights =
      ({tMap y₀ origin} : Set M).indicator 1 := by rfl

/-- One propagate-then-update step advancing $(\vartheta_{i|0:i}, \mathcal{M}_{i|0:i}, W_i)$ via
$\mathcal{M}^* = \mathcal{B}(\mathcal{M}_{i|0:i})$ and observation $y_{i+1}$. -/
def filteringAlgStep (μX : Measure X) (f : X → Y → ℝ) (h : X → M → Θ → ℝ) (π : X → ℝ)
    (tMap : Y → M → M) (TMap : Y → Θ → Θ) (ΘFlow : ℝ → Θ → Θ)
    (pDual : ℝ → Θ → M → M → ℝ) (Δ : ℝ) (yNext : Y)
    (st : FilteringAlgState M Θ) : FilteringAlgState M Θ :=
  let θPred := ΘFlow Δ st.param
  let MStar := dualReachable pDual Δ st.param st.support
  let WStar : M → ℝ := fun n ↦ ∑' m : st.support, st.weights m * pDual Δ st.param m n
  let denom : ℝ := ∑' n : MStar, WStar n * componentMarginal μX f h π n θPred yNext
  let WNext : M → ℝ := fun m ↦
    (∑' n : MStar, (tMap yNext ⁻¹' {m}).indicator
      (fun k ↦ WStar k * componentMarginal μX f h π k θPred yNext) n) / denom
  { param := TMap yNext θPred
    support := {m | ∃ n ∈ MStar, tMap yNext n = m ∧
      0 < WStar n * componentMarginal μX f h π n θPred yNext}
    weights := WNext }

/-- Definitional equality for `filteringAlgStep`. -/
lemma filteringAlgStep_def (μX : Measure X) (f : X → Y → ℝ) (h : X → M → Θ → ℝ) (π : X → ℝ)
    (tMap : Y → M → M) (TMap : Y → Θ → Θ) (ΘFlow : ℝ → Θ → Θ)
    (pDual : ℝ → Θ → M → M → ℝ) (Δ : ℝ) (yNext : Y) (st : FilteringAlgState M Θ) :
    filteringAlgStep μX f h π tMap TMap ΘFlow pDual Δ yNext st =
      let θPred := ΘFlow Δ st.param
      let MStar := dualReachable pDual Δ st.param st.support
      let WStar : M → ℝ := fun n ↦ ∑' m : st.support, st.weights m * pDual Δ st.param m n
      let denom : ℝ := ∑' n : MStar, WStar n * componentMarginal μX f h π n θPred yNext
      { param := TMap yNext θPred
        support := {m | ∃ n ∈ MStar, tMap yNext n = m ∧
          0 < WStar n * componentMarginal μX f h π n θPred yNext}
        weights := fun m ↦ (∑' n : MStar, (tMap yNext ⁻¹' {m}).indicator
          (fun k ↦ WStar k * componentMarginal μX f h π k θPred yNext) n) / denom } := by rfl

/-- Parameter evaluation of `filteringAlgStep`. -/
@[simp, grind =] lemma filteringAlgStep_param (μX : Measure X) (f : X → Y → ℝ)
    (h : X → M → Θ → ℝ) (π : X → ℝ) (tMap : Y → M → M) (TMap : Y → Θ → Θ)
    (ΘFlow : ℝ → Θ → Θ) (pDual : ℝ → Θ → M → M → ℝ) (Δ : ℝ) (yNext : Y)
    (st : FilteringAlgState M Θ) :
    (filteringAlgStep μX f h π tMap TMap ΘFlow pDual Δ yNext st).param =
      TMap yNext (ΘFlow Δ st.param) := by rfl

/-- Full active-support filtering state sequence over observations `y`. -/
def filteringAlg (μX : Measure X) (f : X → Y → ℝ) (h : X → M → Θ → ℝ) (π : X → ℝ)
    (origin : M) (tMap : Y → M → M) (TMap : Y → Θ → Θ) (ΘFlow : ℝ → Θ → Θ)
    (pDual : ℝ → Θ → M → M → ℝ) (Δ : ℝ) (θ₀ : Θ) (y : ℕ → Y) :
    ℕ → FilteringAlgState M Θ
  | 0 => filteringAlgInit origin tMap TMap θ₀ (y 0)
  | i + 1 =>
    filteringAlgStep μX f h π tMap TMap ΘFlow pDual Δ (y (i + 1))
      (filteringAlg μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i)

/-- Base step of `filteringAlg`. -/
@[simp, grind =] lemma filteringAlg_zero (μX : Measure X) (f : X → Y → ℝ)
    (h : X → M → Θ → ℝ) (π : X → ℝ) (origin : M) (tMap : Y → M → M)
    (TMap : Y → Θ → Θ) (ΘFlow : ℝ → Θ → Θ) (pDual : ℝ → Θ → M → M → ℝ)
    (Δ : ℝ) (θ₀ : Θ) (y : ℕ → Y) :
    filteringAlg μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y 0 =
      filteringAlgInit origin tMap TMap θ₀ (y 0) := by rfl

/-- Recursive step of `filteringAlg`. -/
@[simp, grind =] lemma filteringAlg_succ (μX : Measure X) (f : X → Y → ℝ)
    (h : X → M → Θ → ℝ) (π : X → ℝ) (origin : M) (tMap : Y → M → M)
    (TMap : Y → Θ → Θ) (ΘFlow : ℝ → Θ → Θ) (pDual : ℝ → Θ → M → M → ℝ)
    (Δ : ℝ) (θ₀ : Θ) (y : ℕ → Y) (i : ℕ) :
    filteringAlg μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y (i + 1) =
      filteringAlgStep μX f h π tMap TMap ΘFlow pDual Δ (y (i + 1))
        (filteringAlg μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i) := by rfl

private lemma tsum_subtype_eq_of_zero_off {α : Type*} (g : α → ℝ) (S : Set α)
    (hsub : ∀ a, a ∉ S → g a = 0) :
    ∑' a : S, g a = ∑' a, g a :=
  tsum_subtype_eq_of_support_subset fun a ha ↦ by
    by_contra hnot
    exact ha (hsub a hnot)

private lemma pos_tsum_iff_exists_pos {α : Type*} {g : α → ℝ}
    (hg_nn : ∀ a, 0 ≤ g a) (hg_sum : Summable g) :
    0 < ∑' a, g a ↔ ∃ a, 0 < g a := by
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hzero : ∀ a, g a = 0 := fun a ↦ le_antisymm (hnone a) (hg_nn a)
    simp [hzero] at hpos
  · rintro ⟨a, ha⟩
    exact lt_of_lt_of_le ha (hg_sum.le_tsum a fun b _ ↦ hg_nn b)

/-- Soundness of the active-support filtering algorithm under
`IsIntegrableConjugateDualityFamily`: at every step $i$, the algorithm tracks the exact parameter
$\vartheta_{i|0:i}$, exact weights $w^{(i)}$, exact positive support $\mathcal{M}_{i|0:i} =
\{\mathbf{m} \mid w_{\mathbf{m}}^{(i)} > 0\}$, and exact filtering density by summing over
$\mathcal{M}_{i|0:i}$. -/
theorem filteringAlg_sound_of_integrable [Countable M]
    {μX : Measure X} {dom : Set X} {π : X → ℝ} {P : ℝ → X → X → ℝ}
    {f : X → Y → ℝ} {h : X → M → Θ → ℝ} {origin : M}
    {tMap : Y → M → M} {TMap : Y → Θ → Θ}
    {ΘFlow : ℝ → Θ → Θ} {pDual : ℝ → Θ → M → M → ℝ}
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {Δ : ℝ} (hΔ : 0 < Δ) {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1)
    (y : ℕ → Y) (i : ℕ)
    (hmarg : ∀ k ≤ i, 0 < marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)) :
    let st := filteringAlg μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i
    let wFilt := forwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i
    st.param = forwardParam TMap ΘFlow Δ θ₀ y i ∧
    st.weights = wFilt ∧
    st.support = activeSupport wFilt ∧
    ∀ x : X, hmmFilterDensity μX P f Δ π y i x =
      ∑' m : st.support, st.weights m * dualityFamilyDensity h π x m st.param := by
  classical
  have hmain :
      (filteringAlg μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i).param =
        forwardParam TMap ΘFlow Δ θ₀ y i ∧
      (filteringAlg μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i).weights =
        forwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i ∧
      (filteringAlg μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i).support =
        activeSupport (forwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i) := by
    induction i with
    | zero =>
      rw [filteringAlg_zero]
      let w0 : M → ℝ := ({origin} : Set M).indicator 1
      have hmarg0 : 0 < componentMarginal μX f h π origin θ₀ (y 0) := by
        have hm0 := hmarg 0 le_rfl
        rw [hmmPredDensity_zero, ← dualityMixture_origin_eq_pi h1 hθ₀] at hm0
        have hw0_nn : ∀ m, 0 ≤ w0 m := fun m ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) m
        have hw0_sum : Summable w0 :=
          summable_of_ne_finset_zero (s := {origin}) fun m hm ↦
            Set.indicator_of_notMem (by simpa using hm) 1
        obtain ⟨_, htsum⟩ := summable_and_tsum_componentMarginal_of_integrable h1 h2
          hw0_nn hw0_sum θ₀ hm0
        rw [← htsum] at hm0
        have hite : (fun n ↦ w0 n * componentMarginal μX f h π n θ₀ (y 0)) =
            fun n ↦ if n = origin then componentMarginal μX f h π origin θ₀ (y 0) else 0 := by
          ext n
          rcases eq_or_ne n origin with rfl | hn
          · simp [w0]
          · simp [w0, hn]
        rwa [hite, tsum_ite_eq] at hm0
      have hw0 : forwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y 0 =
          ({tMap (y 0) origin} : Set M).indicator 1 := by
        ext m
        rw [forwardWeights_apply, forwardPredParam_zero, forwardPredWeights_zero,
          pushedUpdateWeights_apply]
        have hden : (∑' n, ({origin} : Set M).indicator (1 : M → ℝ) n *
            componentMarginal μX f h π n θ₀ (y 0)) =
            componentMarginal μX f h π origin θ₀ (y 0) := by
          have hite : (fun n ↦ ({origin} : Set M).indicator (1 : M → ℝ) n *
              componentMarginal μX f h π n θ₀ (y 0)) =
              fun n ↦ if n = origin then componentMarginal μX f h π origin θ₀ (y 0) else 0 := by
            ext n
            rcases eq_or_ne n origin with rfl | hn
            · simp
            · simp [hn]
          rw [hite, tsum_ite_eq]
        have hnum : (∑' n, (tMap (y 0) ⁻¹' {m}).indicator
            (fun k ↦ ({origin} : Set M).indicator (1 : M → ℝ) k *
              componentMarginal μX f h π k θ₀ (y 0)) n) =
            if m = tMap (y 0) origin then componentMarginal μX f h π origin θ₀ (y 0) else 0 := by
          have hite : (fun n ↦ (tMap (y 0) ⁻¹' {m}).indicator
              (fun k ↦ ({origin} : Set M).indicator (1 : M → ℝ) k *
                componentMarginal μX f h π k θ₀ (y 0)) n) =
              fun n ↦ if n = origin then
                (if m = tMap (y 0) origin then
                  componentMarginal μX f h π origin θ₀ (y 0) else 0) else 0 := by
            ext n
            rcases eq_or_ne n origin with rfl | hn
            · by_cases hm : m = tMap (y 0) n <;> simp [hm, eq_comm]
            · simp [hn]
          rw [hite, tsum_ite_eq]
        rw [hnum, hden]
        by_cases hm : m = tMap (y 0) origin
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hm).elim, div_self hmarg0.ne',
            Set.indicator_of_mem (Set.mem_singleton_iff.mpr hm), Pi.one_apply]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim, zero_div,
            Set.indicator_of_notMem (by simpa using hm)]
      refine ⟨by simp, hw0.symm, ?_⟩
      ext m
      rw [filteringAlgInit_support, mem_singleton_iff, mem_activeSupport_iff, hw0]
      by_cases hm : m = tMap (y 0) origin <;> simp [hm]
    | succ i ih =>
      obtain ⟨hparam_i, hweights_i, hsupp_i⟩ :=
        ih fun k hk ↦ hmarg k (Nat.le_succ_of_le hk)
      obtain ⟨hwP_nn, hwP_sum, _, hP_eq, _, _, _, _⟩ :=
        hmmFilterDensity_eq_dualityMixture_of_integrable h1 h2 h3 hΔ hθ₀ y (i + 1) hmarg
      obtain ⟨_, _, _, _, hwPrev_nn, hwPrev_sum, _, _⟩ :=
        hmmFilterDensity_eq_dualityMixture_of_integrable h1 h2 h3 hΔ hθ₀ y i
          fun k hk ↦ hmarg k (Nat.le_succ_of_le hk)
      let st_i := filteringAlg μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i
      let θPrev := forwardParam TMap ΘFlow Δ θ₀ y i
      let θPred := forwardPredParam TMap ΘFlow Δ θ₀ y (i + 1)
      let wPrev := forwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i
      let wPred := forwardPredWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y (i + 1)
      have hθPred_eq : ΘFlow Δ st_i.param = θPred := by
        change ΘFlow Δ st_i.param = forwardPredParam TMap ΘFlow Δ θ₀ y (i + 1)
        rw [hparam_i, forwardPredParam_succ]
      have hWStar_eq : ∀ n : M,
          (∑' m : st_i.support, st_i.weights m * pDual Δ st_i.param m n) = wPred n := fun n ↦ by
        change (∑' m : st_i.support, st_i.weights m * pDual Δ st_i.param m n) =
          forwardPredWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y (i + 1) n
        rw [hparam_i, hweights_i, hsupp_i, forwardPredWeights_succ, propWeights_apply]
        exact tsum_subtype_eq_of_zero_off
          (fun m ↦ wPrev m * pDual Δ θPrev m n) (activeSupport wPrev) fun m hm ↦ by
            have hm0 : wPrev m = 0 :=
              le_antisymm (not_lt.mp (by rwa [mem_activeSupport_iff] at hm)) (hwPrev_nn m)
            rw [hm0, zero_mul]
      have hMStar_eq : dualReachable pDual Δ st_i.param st_i.support =
          activeSupport wPred := by
        ext n
        change n ∈ dualReachable pDual Δ st_i.param st_i.support ↔ 0 < wPred n
        rw [hparam_i, hsupp_i, mem_dualReachable_iff]
        have hwPred_n : wPred n = ∑' m, wPrev m * pDual Δ θPrev m n := by
          change forwardPredWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y (i + 1) n = _
          rw [forwardPredWeights_succ, propWeights_apply]
        rw [hwPred_n, pos_tsum_iff_exists_pos
          (fun m ↦ mul_nonneg (hwPrev_nn m) (h3.nonneg_pDual Δ hΔ.le θPrev m n))
          (summable_mul_pDual h3 hΔ.le θPrev hwPrev_nn hwPrev_sum n)]
        constructor
        · rintro ⟨m, hm, hp⟩
          rw [mem_activeSupport_iff] at hm
          exact ⟨m, mul_pos hm hp⟩
        · rintro ⟨m, hmp⟩
          exact ⟨m, (mem_activeSupport_iff wPrev m).mpr
              (pos_of_mul_pos_left hmp (h3.nonneg_pDual Δ hΔ.le θPrev m n)),
            pos_of_mul_pos_right hmp (hwPrev_nn m)⟩
      have hmarg_succ : 0 < marginalLikelihood μX f (dualityMixture h π wPred θPred)
          (y (i + 1)) := (funext hP_eq) ▸ hmarg (i + 1) le_rfl
      obtain ⟨hsum_cm, htsum_cm⟩ := summable_and_tsum_componentMarginal_of_integrable
        h1 h2 hwP_nn hwP_sum θPred hmarg_succ
      have hzero_off_MStar : ∀ n, n ∉ dualReachable pDual Δ st_i.param st_i.support →
          wPred n = 0 := fun n hn ↦ by
        rw [hMStar_eq, mem_activeSupport_iff] at hn
        exact le_antisymm (not_lt.mp hn) (hwP_nn n)
      have hdenom_eq : (∑' n : dualReachable pDual Δ st_i.param st_i.support,
          (∑' m : st_i.support, st_i.weights m * pDual Δ st_i.param m n) *
            componentMarginal μX f h π n (ΘFlow Δ st_i.param) (y (i + 1))) =
          ∑' n, wPred n * componentMarginal μX f h π n θPred (y (i + 1)) := by
        simp_rw [hWStar_eq, hθPred_eq]
        exact tsum_subtype_eq_of_zero_off
          (fun n ↦ wPred n * componentMarginal μX f h π n θPred (y (i + 1)))
          (dualReachable pDual Δ st_i.param st_i.support) fun n hn ↦ by
            rw [hzero_off_MStar n hn, zero_mul]
      have hweights_succ : (filteringAlg μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y
          (i + 1)).weights =
          forwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y (i + 1) := by
        ext m
        rw [filteringAlg_succ]
        change (filteringAlgStep μX f h π tMap TMap ΘFlow pDual Δ (y (i + 1)) st_i).weights m =
          forwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y (i + 1) m
        rw [filteringAlgStep_def]
        dsimp only
        rw [hdenom_eq, forwardWeights_apply, pushedUpdateWeights_apply]
        congr 1
        simp_rw [hWStar_eq, hθPred_eq]
        exact tsum_subtype_eq_of_zero_off
          (fun n ↦ (tMap (y (i + 1)) ⁻¹' {m}).indicator
            (fun k ↦ wPred k * componentMarginal μX f h π k θPred (y (i + 1))) n)
          (dualReachable pDual Δ st_i.param st_i.support) fun n hn ↦ by
            by_cases htn : n ∈ tMap (y (i + 1)) ⁻¹' {m}
            · rw [Set.indicator_of_mem htn, hzero_off_MStar n hn, zero_mul]
            · exact Set.indicator_of_notMem htn _
      have hsupp_succ : (filteringAlg μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y
          (i + 1)).support =
          activeSupport (forwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y
            (i + 1)) := by
        ext m
        rw [filteringAlg_succ]
        change m ∈ (filteringAlgStep μX f h π tMap TMap ΘFlow pDual Δ (y (i + 1)) st_i).support ↔
          m ∈ activeSupport (forwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y (i + 1))
        rw [filteringAlgStep_def]
        dsimp only
        simp_rw [hWStar_eq, hθPred_eq]
        rw [mem_ofPred, mem_activeSupport_iff, forwardWeights_apply, pushedUpdateWeights_apply]
        change (∃ n ∈ dualReachable pDual Δ st_i.param st_i.support,
            tMap (y (i + 1)) n = m ∧
            0 < wPred n * componentMarginal μX f h π n θPred (y (i + 1))) ↔
          0 < (∑' n, (tMap (y (i + 1)) ⁻¹' {m}).indicator
            (fun k ↦ wPred k * componentMarginal μX f h π k θPred (y (i + 1))) n) /
            ∑' n, wPred n * componentMarginal μX f h π n θPred (y (i + 1))
        rw [htsum_cm, div_pos_iff_of_pos_right hmarg_succ]
        have hfib_nn : ∀ n, 0 ≤ (tMap (y (i + 1)) ⁻¹' {m}).indicator
            (fun k ↦ wPred k * componentMarginal μX f h π k θPred (y (i + 1))) n := fun n ↦
          Set.indicator_nonneg (fun k _ ↦ mul_nonneg (hwP_nn k)
            (componentMarginal_nonneg_of_integrable h1 h2 k θPred (y (i + 1)))) n
        have hfib_sum : Summable ((tMap (y (i + 1)) ⁻¹' {m}).indicator
            (fun k ↦ wPred k * componentMarginal μX f h π k θPred (y (i + 1)))) :=
          Summable.of_nonneg_of_le hfib_nn
            (fun n ↦ Set.indicator_le_self' (fun k _ ↦ mul_nonneg (hwP_nn k)
              (componentMarginal_nonneg_of_integrable h1 h2 k θPred (y (i + 1)))) n) hsum_cm
        rw [pos_tsum_iff_exists_pos hfib_nn hfib_sum, hMStar_eq]
        constructor
        · rintro ⟨n, _, htn, hpos⟩
          exact ⟨n, by rwa [Set.indicator_of_mem (by simpa using htn)]⟩
        · rintro ⟨n, hpos⟩
          by_cases htn : tMap (y (i + 1)) n = m
          · rw [Set.indicator_of_mem (by simpa using htn)] at hpos
            exact ⟨n, (mem_activeSupport_iff wPred n).mpr (pos_of_mul_pos_left hpos
              (componentMarginal_nonneg_of_integrable h1 h2 n θPred (y (i + 1)))), htn, hpos⟩
          · rw [Set.indicator_of_notMem (by simpa using htn)] at hpos
            exact False.elim (lt_irrefl 0 hpos)
      refine ⟨?_, hweights_succ, hsupp_succ⟩
      rw [filteringAlg_succ]
      change (filteringAlgStep μX f h π tMap TMap ΘFlow pDual Δ (y (i + 1)) st_i).param = _
      rw [filteringAlgStep_param, hθPred_eq, forwardParam_apply (TMap := TMap) (i := i + 1)]
  dsimp only
  obtain ⟨hparam, hweights, hsupp⟩ := hmain
  obtain ⟨_, _, _, _, hwF_nn, _, _, hF_eq⟩ :=
    hmmFilterDensity_eq_dualityMixture_of_integrable h1 h2 h3 hΔ hθ₀ y i hmarg
  refine ⟨hparam, hweights, hsupp, fun x ↦ ?_⟩
  rw [hF_eq x, dualityMixture_apply, hparam, hweights, hsupp]
  symm
  exact tsum_subtype_eq_of_zero_off
    (fun m ↦ forwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i m *
      dualityFamilyDensity h π x m (forwardParam TMap ΘFlow Δ θ₀ y i))
    (activeSupport (forwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i))
    fun m hm ↦ by
      rw [mem_activeSupport_iff] at hm
      have hm0 := le_antisymm (not_lt.mp hm) (hwF_nn m)
      rw [hm0, zero_mul]

/-- Soundness of the active-support filtering algorithm for a reversible signal, conjugate duality
family, and discrete dual process. -/
theorem filteringAlg_sound [Countable M]
    {μX : Measure X} {dom : Set X} {π : X → ℝ} {P : ℝ → X → X → ℝ}
    {f : X → Y → ℝ} {h : X → M → Θ → ℝ} {origin : M}
    {tMap : Y → M → M} {TMap : Y → Θ → Θ}
    {ΘFlow : ℝ → Θ → Θ} {pDual : ℝ → Θ → M → M → ℝ}
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {Δ : ℝ} (hΔ : 0 < Δ) {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1)
    (y : ℕ → Y) (i : ℕ)
    (hmarg : ∀ k ≤ i, 0 < marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)) :
    let st := filteringAlg μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i
    let wFilt := forwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i
    st.param = forwardParam TMap ΘFlow Δ θ₀ y i ∧
    st.weights = wFilt ∧
    st.support = activeSupport wFilt ∧
    ∀ x : X, hmmFilterDensity μX P f Δ π y i x =
      ∑' m : st.support, st.weights m * dualityFamilyDensity h π x m st.param :=
  filteringAlg_sound_of_integrable h1 (h2.toIntegrable h1) h3 hΔ hθ₀ y i hmarg

end FilteringAlgorithm

end Papers.arxiv_2310_00599

end
