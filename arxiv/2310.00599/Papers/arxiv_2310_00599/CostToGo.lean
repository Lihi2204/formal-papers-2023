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

public import Papers.arxiv_2310_00599.RecursiveFiltering

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Trajectory Density, Cost-to-Go Likelihood, and Backward Dual Weights

Joint hidden Markov model trajectory densities, recursive cost-to-go likelihoods (information
filter), backward discrete-dual weights, countable-mixture cost-to-go duality expansion, and exact
product factorization of the smoothing normalizing constant without assuming global
$\sigma$-finiteness of the dominating measure, from Guillaume Kon Kam King, Andrea Pandolfi,
Marco Piretto, and Matteo Ruggiero, *Approximate filtering via discrete dual processes*
(`arXiv:2310.00599`, Section 3), proved under standard Lean axioms.

## Main declarations

* `hmmTrajectoryDensity`: joint hidden Markov model trajectory-and-observation density
  $p(x_{0:n}, y_{0:n})$ on `(Fin (n + 1) → X)`.
* `costToGoAux`, `costToGo`, `costToGoLI`: future-observation likelihood (cost-to-go / information
  filter) $p(y_{i+1:n} \mid x_i)$ and its $\mathbb{R}_{\ge 0}^\infty$ Lebesgue-integral counterpart
  on the $\sigma$-finite positive-prior support.
* `hmmSmoothDensity`: normalized Bayes marginal smoothing density $\nu_{i|0:n}(x_i)$.
* `backwardWeights`, `smoothingRawWeights`, `smoothingWeights`: backward discrete-dual weight
  recursion $\overleftarrow{w}^{(i+1)}$ and joint smoothing weights on $\mathcal{M} \times
  \mathcal{M}$.
* `costToGo_mul_pi_eq_dualityMixture`, `costToGo_eq_tsum_backwardWeights`: exact cost-to-go
  duality expansion in terms of `backwardWeights`.
* `integral_costToGo_mul_hmmFilterDensity`: exact factorization of the smoothing normalizing
  constant $\int_{\mathcal{X}} p(y_{i+1:n} \mid z) \nu_{i|0:i}(z)\,\mathrm{d}\mu_{\mathcal{X}}(z)
  = \prod_{k=i+1}^n \mu_{\nu_{k|0:k-1}}(y_k)$.

## Source correspondence

- `23.11.25_proofs.tex` (`arXiv:2310.00599`, Section 3,
  L385–399 and L524–584):
  - `\eqref{filtering distr general}` (L387) and `\eqref{smoothing distr general}` (L397):
    `hmmTrajectoryDensity`, `costToGo`, `hmmSmoothDensity`.
  - Backward recursion (L560) and cost-to-go expansion (L578) in Proposition `\ref{prop: smoothing}`
    (L548–581): `backwardWeights`, `smoothingRawWeights`, `smoothingWeights`,
    `costToGo_mul_pi_eq_dualityMixture`, `costToGo_eq_tsum_backwardWeights`,
    `integral_costToGo_mul_hmmFilterDensity`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace Papers.arxiv_2310_00599

/-! ### Joint trajectory density, cost-to-go likelihood, and Bayes smoothing density -/

section TrajectoryAndCostToGoDefs

variable {X Y M Θ : Type*}

private lemma snoc_last_const {i : ℕ} (p : Fin i → X) (x : X) :
    Fin.snoc (α := fun _ : Fin (i + 1) ↦ X) p x (Fin.last i) = x :=
  Fin.snoc_last (n := i) (α := fun _ ↦ X) x p

private lemma snoc_castSucc_const {i : ℕ} (p : Fin i → X) (x : X) (k : Fin i) :
    Fin.snoc (α := fun _ : Fin (i + 1) ↦ X) p x k.castSucc = p k :=
  Fin.snoc_castSucc (n := i) (α := fun _ ↦ X) x p k

private lemma snoc_zero_last_const (p : Fin 0 → X) (x : X) :
    Fin.snoc (α := fun _ : Fin 1 ↦ X) p x 0 = x := by simpa using snoc_last_const p x

/-- Joint hidden Markov model trajectory-and-observation density
$p(x_{0:n}, y_{0:n}) = \nu_0(x_0) f_{x_0}(y_0) \prod_{k=0}^{n-1}
P_\Delta(x_{k+1} \mid x_k) f_{x_{k+1}}(y_{k+1})$ on `(Fin (n + 1) → X)`. -/
def hmmTrajectoryDensity (P : ℝ → X → X → ℝ) (f : X → Y → ℝ) (Δ : ℝ) (ν₀ : X → ℝ)
    (y : ℕ → Y) (n : ℕ) (xVec : Fin (n + 1) → X) : ℝ :=
  (ν₀ (xVec 0) * f (xVec 0) (y 0)) *
    ∏ k : Fin n, (P Δ (xVec k.castSucc) (xVec k.succ) * f (xVec k.succ) (y ((k : ℕ) + 1)))

/-- Definitional equality for `hmmTrajectoryDensity`. -/
lemma hmmTrajectoryDensity_def (P : ℝ → X → X → ℝ) (f : X → Y → ℝ) (Δ : ℝ) (ν₀ : X → ℝ)
    (y : ℕ → Y) (n : ℕ) : hmmTrajectoryDensity P f Δ ν₀ y n = fun xVec ↦
      (ν₀ (xVec 0) * f (xVec 0) (y 0)) * ∏ k : Fin n,
        (P Δ (xVec k.castSucc) (xVec k.succ) * f (xVec k.succ) (y ((k : ℕ) + 1))) := by rfl

/-- Pointwise evaluation of `hmmTrajectoryDensity`. -/
@[simp, grind =] lemma hmmTrajectoryDensity_apply (P : ℝ → X → X → ℝ) (f : X → Y → ℝ) (Δ : ℝ)
    (ν₀ : X → ℝ) (y : ℕ → Y) (n : ℕ) (xVec : Fin (n + 1) → X) :
    hmmTrajectoryDensity P f Δ ν₀ y n xVec = (ν₀ (xVec 0) * f (xVec 0) (y 0)) * ∏ k : Fin n,
      (P Δ (xVec k.castSucc) (xVec k.succ) * f (xVec k.succ) (y ((k : ℕ) + 1))) := by rfl

/-- Evaluation of `hmmTrajectoryDensity` at horizon `0`. -/
lemma hmmTrajectoryDensity_zero (P : ℝ → X → X → ℝ) (f : X → Y → ℝ) (Δ : ℝ)
    (ν₀ : X → ℝ) (y : ℕ → Y) (xVec : Fin 1 → X) :
    hmmTrajectoryDensity P f Δ ν₀ y 0 xVec = ν₀ (xVec 0) * f (xVec 0) (y 0) := by
  simp [hmmTrajectoryDensity]

/-- One-step extension of `hmmTrajectoryDensity` along `Fin.snoc`. -/
lemma hmmTrajectoryDensity_snoc (P : ℝ → X → X → ℝ) (f : X → Y → ℝ) (Δ : ℝ) (ν₀ : X → ℝ)
    (y : ℕ → Y) (i : ℕ) (past : Fin (i + 1) → X) (xNext : X) :
    hmmTrajectoryDensity P f Δ ν₀ y (i + 1) (Fin.snoc past xNext) =
      hmmTrajectoryDensity P f Δ ν₀ y i past *
        (P Δ (past (Fin.last i)) xNext * f xNext (y (i + 1))) := by
  rw [hmmTrajectoryDensity_apply, hmmTrajectoryDensity_apply, Fin.prod_univ_castSucc,
    show Fin.snoc (α := fun _ ↦ X) past xNext 0 = past 0 by simp, Finset.prod_congr rfl fun k _ ↦
      by rw [snoc_castSucc_const past xNext k.castSucc, ← Fin.castSucc_succ,
        snoc_castSucc_const past xNext k.succ, Fin.val_castSucc],
    snoc_castSucc_const past xNext (Fin.last i), Fin.succ_last, snoc_last_const past xNext,
    Fin.val_last]; ring

/-- Auxiliary reverse-horizon recursion computing $p(y_{i+1:i+k} \mid x_i)$ over `k` future
observations after step `i`. -/
def costToGoAux [MeasurableSpace X] (μX : Measure X) (P : ℝ → X → X → ℝ) (f : X → Y → ℝ)
    (Δ : ℝ) (y : ℕ → Y) : ℕ → ℕ → X → ℝ
  | 0, _, _ => 1
  | k + 1, i, x => ∫ x', P Δ x x' * (f x' (y (i + 1)) * costToGoAux μX P f Δ y k (i + 1) x') ∂μX

/-- Future-observation likelihood (cost-to-go / information filter) $p(y_{i+1:n} \mid x_i)$,
equal to `1` for `n ≤ i` and recursively integrating over $x_{i+1}$ for `i < n`. -/
def costToGo [MeasurableSpace X] (μX : Measure X) (P : ℝ → X → X → ℝ) (f : X → Y → ℝ)
    (Δ : ℝ) (y : ℕ → Y) (n i : ℕ) (x : X) : ℝ := costToGoAux μX P f Δ y (n - i) i x

/-- Definitional equality for `costToGo`. -/
lemma costToGo_def [MeasurableSpace X] (μX : Measure X) (P : ℝ → X → X → ℝ) (f : X → Y → ℝ)
    (Δ : ℝ) (y : ℕ → Y) (n i : ℕ) :
    costToGo μX P f Δ y n i = costToGoAux μX P f Δ y (n - i) i := by rfl

/-- When `n ≤ i`, there are no future observations and `costToGo` equals `1`. -/
lemma costToGo_of_le [MeasurableSpace X] (μX : Measure X) (P : ℝ → X → X → ℝ) (f : X → Y → ℝ)
    (Δ : ℝ) (y : ℕ → Y) {n i : ℕ} (hi : n ≤ i) (x : X) : costToGo μX P f Δ y n i x = 1 := by
  rw [costToGo, Nat.sub_eq_zero_of_le hi]; rfl

/-- Terminal boundary condition $p(y_{n+1:n} \mid x_n) = 1$ for `costToGo`. -/
@[simp, grind =] lemma costToGo_self [MeasurableSpace X] (μX : Measure X) (P : ℝ → X → X → ℝ)
    (f : X → Y → ℝ) (Δ : ℝ) (y : ℕ → Y) (n : ℕ) (x : X) :
    costToGo μX P f Δ y n n x = 1 := costToGo_of_le μX P f Δ y le_rfl x

/-- One-step backward integral recursion for `costToGo` when `i < n`. -/
lemma costToGo_of_lt [MeasurableSpace X] (μX : Measure X) (P : ℝ → X → X → ℝ) (f : X → Y → ℝ)
    (Δ : ℝ) (y : ℕ → Y) {n i : ℕ} (hi : i < n) (x : X) :
    costToGo μX P f Δ y n i x =
      ∫ x', P Δ x x' * (f x' (y (i + 1)) * costToGo μX P f Δ y n (i + 1) x') ∂μX := by
  have hsub : n - i = (n - (i + 1)) + 1 := by omega
  simp only [costToGo_def, hsub, costToGoAux]

/-- Normalized Bayes marginal smoothing density
$\nu_{i|0:n}(x_i) = \frac{p(y_{i+1:n} \mid x_i)\,\nu_{i|0:i}(x_i)}
{\int_{\mathcal{X}} p(y_{i+1:n} \mid z)\,\nu_{i|0:i}(z)\,\mathrm{d}\mu_{\mathcal{X}}(z)}$. -/
def hmmSmoothDensity [MeasurableSpace X] (μX : Measure X) (P : ℝ → X → X → ℝ) (f : X → Y → ℝ)
    (Δ : ℝ) (ν₀ : X → ℝ) (y : ℕ → Y) (n i : ℕ) (x : X) : ℝ :=
  (costToGo μX P f Δ y n i x * hmmFilterDensity μX P f Δ ν₀ y i x) /
    ∫ z, costToGo μX P f Δ y n i z * hmmFilterDensity μX P f Δ ν₀ y i z ∂μX

/-- Definitional equality for `hmmSmoothDensity`. -/
lemma hmmSmoothDensity_def [MeasurableSpace X] (μX : Measure X) (P : ℝ → X → X → ℝ)
    (f : X → Y → ℝ) (Δ : ℝ) (ν₀ : X → ℝ) (y : ℕ → Y) (n i : ℕ) :
    hmmSmoothDensity μX P f Δ ν₀ y n i = fun x ↦
      (costToGo μX P f Δ y n i x * hmmFilterDensity μX P f Δ ν₀ y i x) /
        ∫ z, costToGo μX P f Δ y n i z * hmmFilterDensity μX P f Δ ν₀ y i z ∂μX := by rfl

/-- Pointwise evaluation of `hmmSmoothDensity`. -/
@[simp, grind =] lemma hmmSmoothDensity_apply [MeasurableSpace X] (μX : Measure X)
    (P : ℝ → X → X → ℝ) (f : X → Y → ℝ) (Δ : ℝ) (ν₀ : X → ℝ) (y : ℕ → Y) (n i : ℕ) (x : X) :
    hmmSmoothDensity μX P f Δ ν₀ y n i x =
      (costToGo μX P f Δ y n i x * hmmFilterDensity μX P f Δ ν₀ y i x) /
        ∫ z, costToGo μX P f Δ y n i z * hmmFilterDensity μX P f Δ ν₀ y i z ∂μX := by rfl

/-- Auxiliary reverse-indexed recursion for the backward dual weights $\overleftarrow{w}^{(j)}$,
where step `0` corresponds to terminal level `j = n + 1`. -/
def backwardWeightsAux [MeasurableSpace X] (μX : Measure X) (f : X → Y → ℝ) (h : X → M → Θ → ℝ)
    (π : X → ℝ) (origin : M) (tMap : Y → M → M) (TMap : Y → Θ → Θ) (ΘFlow : ℝ → Θ → Θ)
    (pDual : ℝ → Θ → M → M → ℝ) (Δ : ℝ) (θ₀ : Θ) (y : ℕ → Y) (n : ℕ) : ℕ → M → ℝ
  | 0 => ({origin} : Set M).indicator 1
  | k + 1 => fun m ↦ ∑' n',
    backwardWeightsAux μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y n k n' *
      componentMarginal μX f h π n' (backwardPredParam TMap ΘFlow Δ θ₀ y n (n - k)) (y (n - k)) *
      pDual Δ (backwardParam TMap ΘFlow Δ θ₀ y n (n - k)) (tMap (y (n - k)) n') m

/-- Backward dual weight sequence $\overleftarrow{w}^{(j)}$ indexed by level $j$, seeded by unit
mass at `origin` when $j = n + 1$ and propagated backward down to $j = 1$. -/
def backwardWeights [MeasurableSpace X] (μX : Measure X) (f : X → Y → ℝ) (h : X → M → Θ → ℝ)
    (π : X → ℝ) (origin : M) (tMap : Y → M → M) (TMap : Y → Θ → Θ) (ΘFlow : ℝ → Θ → Θ)
    (pDual : ℝ → Θ → M → M → ℝ) (Δ : ℝ) (θ₀ : Θ) (y : ℕ → Y) (n j : ℕ) : M → ℝ :=
  backwardWeightsAux μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y n ((n + 1) - j)

/-- Definitional equality for `backwardWeights`. -/
lemma backwardWeights_def [MeasurableSpace X] (μX : Measure X) (f : X → Y → ℝ)
    (h : X → M → Θ → ℝ) (π : X → ℝ) (origin : M) (tMap : Y → M → M) (TMap : Y → Θ → Θ)
    (ΘFlow : ℝ → Θ → Θ) (pDual : ℝ → Θ → M → M → ℝ) (Δ : ℝ) (θ₀ : Θ) (y : ℕ → Y) (n j : ℕ) :
    backwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y n j =
      backwardWeightsAux μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y n ((n + 1) - j) := by rfl

/-- Terminal seed $\overleftarrow{w}^{(n+1)} = \mathbf{1}_{\{\mathbf{0}\}}$ at level `n + 1`. -/
@[simp, grind =] lemma backwardWeights_terminal [MeasurableSpace X] (μX : Measure X)
    (f : X → Y → ℝ) (h : X → M → Θ → ℝ) (π : X → ℝ) (origin : M) (tMap : Y → M → M)
    (TMap : Y → Θ → Θ) (ΘFlow : ℝ → Θ → Θ) (pDual : ℝ → Θ → M → M → ℝ) (Δ : ℝ) (θ₀ : Θ)
    (y : ℕ → Y) (n : ℕ) :
    backwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y n (n + 1) =
      ({origin} : Set M).indicator 1 := by simp [backwardWeights, backwardWeightsAux]

/-- Backward recursion $\overleftarrow{w}_{\mathbf{m}}^{(i+1)} =
\sum_{\mathbf{n}} \overleftarrow{w}_{\mathbf{n}}^{(i+2)}
\mu_{\mathbf{n}, \overleftarrow{\vartheta}_{i+1|i+2:n}}(y_{i+1})
p_{t(y_{i+1}, \mathbf{n}), \mathbf{m}}(\Delta; \overleftarrow{\vartheta}_{i+1|i+1:n})$
for `i < n`. -/
lemma backwardWeights_succ_of_lt [MeasurableSpace X] (μX : Measure X) (f : X → Y → ℝ)
    (h : X → M → Θ → ℝ) (π : X → ℝ) (origin : M) (tMap : Y → M → M) (TMap : Y → Θ → Θ)
    (ΘFlow : ℝ → Θ → Θ) (pDual : ℝ → Θ → M → M → ℝ) (Δ : ℝ) (θ₀ : Θ) (y : ℕ → Y)
    {n i : ℕ} (hi : i < n) (m : M) :
    backwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y n (i + 1) m =
      ∑' n', backwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y n (i + 2) n' *
        componentMarginal μX f h π n' (backwardPredParam TMap ΘFlow Δ θ₀ y n (i + 1))
          (y (i + 1)) *
        pDual Δ (backwardParam TMap ΘFlow Δ θ₀ y n (i + 1)) (tMap (y (i + 1)) n') m := by
  have hk : (n + 1) - (i + 1) = ((n + 1) - (i + 2)) + 1 := by omega
  have hidx : n - ((n + 1) - (i + 2)) = i + 1 := by omega
  rw [backwardWeights_def, hk, backwardWeightsAux]; dsimp only
  simp_rw [hidx, ← backwardWeights_def]

/-- Unnormalized joint smoothing weights $\tilde{w}_{\mathbf{m}, \mathbf{n}}^{(i)}$ on `M × M`.
-/
def smoothingRawWeights [MeasurableSpace X] (μX : Measure X) (f : X → Y → ℝ)
    (h : X → M → Θ → ℝ) (π : X → ℝ) (origin : M) (tMap : Y → M → M) (TMap : Y → Θ → Θ)
    (ΘFlow : ℝ → Θ → Θ) (pDual : ℝ → Θ → M → M → ℝ) (C : M → M → Θ → Θ → ℝ) (Δ : ℝ) (θ₀ : Θ)
    (y : ℕ → Y) (n i : ℕ) (p : M × M) : ℝ :=
  backwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y n (i + 1) p.1 *
    forwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i p.2 *
    C p.1 p.2 (backwardPredParam TMap ΘFlow Δ θ₀ y n i) (forwardParam TMap ΘFlow Δ θ₀ y i)

/-- Definitional equality for `smoothingRawWeights`. -/
lemma smoothingRawWeights_def [MeasurableSpace X] (μX : Measure X) (f : X → Y → ℝ)
    (h : X → M → Θ → ℝ) (π : X → ℝ) (origin : M) (tMap : Y → M → M) (TMap : Y → Θ → Θ)
    (ΘFlow : ℝ → Θ → Θ) (pDual : ℝ → Θ → M → M → ℝ) (C : M → M → Θ → Θ → ℝ) (Δ : ℝ) (θ₀ : Θ)
    (y : ℕ → Y) (n i : ℕ) :
    smoothingRawWeights μX f h π origin tMap TMap ΘFlow pDual C Δ θ₀ y n i = fun p ↦
      backwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y n (i + 1) p.1 *
        forwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i p.2 *
        C p.1 p.2 (backwardPredParam TMap ΘFlow Δ θ₀ y n i)
          (forwardParam TMap ΘFlow Δ θ₀ y i) := by rfl

/-- Pointwise evaluation of `smoothingRawWeights`. -/
@[simp, grind =] lemma smoothingRawWeights_apply [MeasurableSpace X] (μX : Measure X)
    (f : X → Y → ℝ) (h : X → M → Θ → ℝ) (π : X → ℝ) (origin : M) (tMap : Y → M → M)
    (TMap : Y → Θ → Θ) (ΘFlow : ℝ → Θ → Θ) (pDual : ℝ → Θ → M → M → ℝ)
    (C : M → M → Θ → Θ → ℝ) (Δ : ℝ) (θ₀ : Θ) (y : ℕ → Y) (n i : ℕ) (p : M × M) :
    smoothingRawWeights μX f h π origin tMap TMap ΘFlow pDual C Δ θ₀ y n i p =
      backwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y n (i + 1) p.1 *
        forwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i p.2 *
        C p.1 p.2 (backwardPredParam TMap ΘFlow Δ θ₀ y n i)
          (forwardParam TMap ΘFlow Δ θ₀ y i) := by rfl

/-- Normalized joint smoothing weights $w_{\mathbf{m}, \mathbf{n}}^{(i)}$ on `M × M`. -/
def smoothingWeights [MeasurableSpace X] (μX : Measure X) (f : X → Y → ℝ) (h : X → M → Θ → ℝ)
    (π : X → ℝ) (origin : M) (tMap : Y → M → M) (TMap : Y → Θ → Θ) (ΘFlow : ℝ → Θ → Θ)
    (pDual : ℝ → Θ → M → M → ℝ) (C : M → M → Θ → Θ → ℝ) (Δ : ℝ) (θ₀ : Θ) (y : ℕ → Y)
    (n i : ℕ) (p : M × M) : ℝ :=
  smoothingRawWeights μX f h π origin tMap TMap ΘFlow pDual C Δ θ₀ y n i p /
    ∑' q : M × M, smoothingRawWeights μX f h π origin tMap TMap ΘFlow pDual C Δ θ₀ y n i q

/-- Definitional equality for `smoothingWeights`. -/
lemma smoothingWeights_def [MeasurableSpace X] (μX : Measure X) (f : X → Y → ℝ)
    (h : X → M → Θ → ℝ) (π : X → ℝ) (origin : M) (tMap : Y → M → M) (TMap : Y → Θ → Θ)
    (ΘFlow : ℝ → Θ → Θ) (pDual : ℝ → Θ → M → M → ℝ) (C : M → M → Θ → Θ → ℝ) (Δ : ℝ) (θ₀ : Θ)
    (y : ℕ → Y) (n i : ℕ) :
    smoothingWeights μX f h π origin tMap TMap ΘFlow pDual C Δ θ₀ y n i = fun p ↦
      smoothingRawWeights μX f h π origin tMap TMap ΘFlow pDual C Δ θ₀ y n i p /
        ∑' q : M × M,
          smoothingRawWeights μX f h π origin tMap TMap ΘFlow pDual C Δ θ₀ y n i q := by rfl

/-- Pointwise evaluation of `smoothingWeights`. -/
@[simp, grind =] lemma smoothingWeights_apply [MeasurableSpace X] (μX : Measure X)
    (f : X → Y → ℝ) (h : X → M → Θ → ℝ) (π : X → ℝ) (origin : M) (tMap : Y → M → M)
    (TMap : Y → Θ → Θ) (ΘFlow : ℝ → Θ → Θ) (pDual : ℝ → Θ → M → M → ℝ)
    (C : M → M → Θ → Θ → ℝ) (Δ : ℝ) (θ₀ : Θ) (y : ℕ → Y) (n i : ℕ) (p : M × M) :
    smoothingWeights μX f h π origin tMap TMap ΘFlow pDual C Δ θ₀ y n i p =
      smoothingRawWeights μX f h π origin tMap TMap ΘFlow pDual C Δ θ₀ y n i p /
        ∑' q : M × M,
          smoothingRawWeights μX f h π origin tMap TMap ΘFlow pDual C Δ θ₀ y n i q := by rfl

end TrajectoryAndCostToGoDefs

/-! ### Positive-prior support $\sigma$-finiteness, cost-to-go moments, and backward duality -/

section CostToGoAndBackwardDuality

variable {X Y M Θ : Type*} [MeasurableSpace X]
  {μX : Measure X} {dom : Set X} {π : X → ℝ} {P : ℝ → X → X → ℝ}
  {f : X → Y → ℝ} {h : X → M → Θ → ℝ} {origin : M} {tMap : Y → M → M} {TMap : Y → Θ → Θ}
  {ΘFlow : ℝ → Θ → Θ} {pDual : ℝ → Θ → M → M → ℝ}

private lemma ofReal_int_nn {α : Type*} [MeasurableSpace α] {ν : Measure α} {g : α → ℝ}
    (hi : Integrable g ν) (hn : ∀ x, 0 ≤ g x) :
    ENNReal.ofReal (∫ x, g x ∂ν) = ∫⁻ x, ENNReal.ofReal (g x) ∂ν :=
  ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)

private lemma mem_dom_pos (h1 : IsReversibleSignalDensity μX dom π P) {x : X}
    (hx : 0 < π x) : x ∈ dom := by_contra fun hn ↦ hx.ne' (h1.pi_eq_zero_of_notMem x hn)

private lemma pi_zero_npos (h1 : IsReversibleSignalDensity μX dom π P) {x : X}
    (hx : x ∉ {z | 0 < π z}) : π x = 0 := le_antisymm (not_lt.mp hx) (h1.nonneg_pi x)

private lemma summable_tsum_ofReal {α : Type*} {g : α → ℝ} (hn : ∀ a, 0 ≤ g a)
    (hne : ∑' a, ENNReal.ofReal (g a) ≠ ⊤) : Summable g :=
  (funext fun a ↦ ENNReal.toReal_ofReal (hn a) : (fun a ↦ (ENNReal.ofReal (g a)).toReal) = g) ▸
    ENNReal.summable_toReal hne

private lemma tsum_eq_toReal_ofReal {α : Type*} {g : α → ℝ} (hn : ∀ a, 0 ≤ g a) :
    ∑' a, g a = (∑' a, ENNReal.ofReal (g a)).toReal := by
  by_cases hg : Summable g
  · rw [← ENNReal.ofReal_tsum_of_nonneg hn hg, ENNReal.toReal_ofReal (tsum_nonneg hn)]
  · rw [tsum_eq_zero_of_not_summable hg,
      not_ne_iff.mp fun hne ↦ hg (summable_tsum_ofReal hn hne), ENNReal.toReal_top]

private lemma integrable_nn_ne_top {α : Type*} [MeasurableSpace α] {ν : Measure α} {g : α → ℝ}
    (hm : AEMeasurable g ν) (hn : ∀ x, 0 ≤ g x) (hf : ∫⁻ x, ENNReal.ofReal (g x) ∂ν ≠ ⊤) :
    Integrable g ν :=
  (integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal hf).congr
    (Filter.Eventually.of_forall fun x ↦ ENNReal.toReal_ofReal (hn x))

private lemma integral_eq_toReal_ofReal {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {g : α → ℝ} (hm : AEMeasurable g ν) (hn : ∀ x, 0 ≤ g x) :
    ∫ x, g x ∂ν = (∫⁻ x, ENNReal.ofReal (g x) ∂ν).toReal := by
  by_cases hf : ∫⁻ x, ENNReal.ofReal (g x) ∂ν = ⊤
  · rw [hf, ENNReal.toReal_top]
    exact integral_undef fun hi ↦ ENNReal.ofReal_ne_top (hf ▸ ofReal_int_nn hi hn)
  · rw [← ofReal_int_nn (integrable_nn_ne_top hm hn hf) hn,
      ENNReal.toReal_ofReal (integral_nonneg hn)]

private lemma lintegral_restrict_pos_pi (h1 : IsReversibleSignalDensity μX dom π P)
    {F : X → ℝ≥0∞} (hz : ∀ x, π x = 0 → F x = 0) :
    ∫⁻ x, F x ∂(μX.restrict {z | 0 < π z}) = ∫⁻ x, F x ∂μX := by
  rw [← lintegral_indicator (measurableSet_lt measurable_const h1.measurable_pi)]
  exact lintegral_congr fun x ↦ if hx : x ∈ {z | 0 < π z} then Set.indicator_of_mem hx F else
    (Set.indicator_of_notMem hx F).trans (hz x (pi_zero_npos h1 hx)).symm

private lemma lintegral_swap_mul {ν : Measure X} [SigmaFinite ν] {K : X → X → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) {α β : X → ℝ≥0∞} (hα : Measurable α)
    (hβ : Measurable β) : (∫⁻ x, (∫⁻ x', K x x' * α x' ∂ν) * β x ∂ν) =
      ∫⁻ x', α x' * (∫⁻ x, β x * K x x' ∂ν) ∂ν := by
  simp_rw [show ∀ x, (∫⁻ x', K x x' * α x' ∂ν) * β x = ∫⁻ x', (K x x' * α x') * β x ∂ν from
    fun x ↦ (lintegral_mul_const _
      ((hK.comp (measurable_const.prodMk measurable_id)).mul hα)).symm]
  rw [lintegral_lintegral_swap
    ((hK.mul (hα.comp measurable_snd)).mul (hβ.comp measurable_fst)).aemeasurable]
  refine lintegral_congr fun x' ↦ ?_
  simp_rw [show ∀ x, K x x' * α x' * β x = α x' * (β x * K x x') from fun x ↦ by ring]
  exact lintegral_const_mul (α x') (hβ.mul (hK.comp (measurable_id.prodMk measurable_const)))

private lemma measurable_ofReal_mixture [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {w : M → ℝ} (hw_nn : ∀ m, 0 ≤ w m) (θ : Θ) :
    Measurable (fun x ↦ ENNReal.ofReal (dualityMixture h π w θ x)) := by
  rw [show (fun x ↦ ENNReal.ofReal (dualityMixture h π w θ x)) = fun x ↦ ENNReal.ofReal
      (∑' m, ENNReal.ofReal (w m * dualityFamilyDensity h π x m θ)).toReal from funext fun x ↦ by
    rw [dualityMixture_apply, tsum_eq_toReal_ofReal fun m ↦
      mul_nonneg (hw_nn m) (dualityFamilyDensity_nonneg_of_integrable h1 h2 x m θ)]]
  refine (Measurable.tsum fun m ↦ ?_).ennreal_toReal.ennreal_ofReal
  simp_rw [dualityFamilyDensity_apply]
  exact (((h2.measurable_h m θ).mul h1.measurable_pi).const_mul (w m)).ennreal_ofReal

private lemma costToGoAux_nonneg (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {Δ : ℝ} (hΔ : 0 < Δ) (y : ℕ → Y) : ∀ k i x, 0 ≤ costToGoAux μX P f Δ y k i x
  | 0, _, _ => zero_le_one
  | k + 1, i, x => by
    classical
    exact integral_nonneg fun x' ↦ if hx' : x' ∈ dom then mul_nonneg (h1.nonneg_trans Δ hΔ x x')
      (mul_nonneg (h2.nonneg_f x' hx' (y (i + 1))) (costToGoAux_nonneg h1 h2 hΔ y k (i + 1) x'))
      else by simp [h1.trans_eq_zero_of_notMem Δ hΔ x x' hx']

/-- Nonnegativity of `costToGo` everywhere on `X` under `IsIntegrableConjugateDualityFamily`. -/
lemma costToGo_nonneg_of_integrable (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {Δ : ℝ} (hΔ : 0 < Δ) (y : ℕ → Y) (n i : ℕ) (x : X) : 0 ≤ costToGo μX P f Δ y n i x :=
  costToGoAux_nonneg h1 h2 hΔ y (n - i) i x

/-- Nonnegativity of `costToGo` everywhere on `X`. -/
lemma costToGo_nonneg (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    {Δ : ℝ} (hΔ : 0 < Δ) (y : ℕ → Y) (n i : ℕ) (x : X) : 0 ≤ costToGo μX P f Δ y n i x :=
  costToGo_nonneg_of_integrable h1 (h2.toIntegrable h1) hΔ y n i x

/-- $\sigma$-finiteness of the restricted measure $\mu_{\mathcal{X}}\llcorner\{x : 0 < \pi(x)\}$
whenever $\pi$ is integrable. -/
lemma sigmaFinite_restrict_pos_pi (h1 : IsReversibleSignalDensity μX dom π P) :
    SigmaFinite (μX.restrict {x | 0 < π x}) := by
  let S : Set X := {x | 0 < π x}
  have hS : MeasurableSet S := measurableSet_lt measurable_const h1.measurable_pi
  refine ⟨⟨Measure.FiniteSpanningSetsIn.mk (fun k ↦ {x | ((k : ℝ) + 1)⁻¹ ≤ π x} ∪ Sᶜ)
    (fun _ ↦ trivial) (fun k ↦ lt_of_le_of_lt (measure_union_le _ _) ?_) ?_⟩⟩
  · rw [Measure.restrict_apply hS.compl, compl_inter_self, measure_empty, add_zero]
    let c : ℝ≥0∞ := ENNReal.ofReal ((k : ℝ) + 1)⁻¹
    have hm : c * μX {x | c ≤ ENNReal.ofReal (π x)} ≤ 1 :=
      (mul_meas_ge_le_lintegral₀ h1.measurable_pi.ennreal_ofReal.aemeasurable c).trans_eq <| by
        rw [← ofReal_int_nn h1.integrable_pi h1.nonneg_pi, h1.integral_pi, ENNReal.ofReal_one]
    refine (Measure.restrict_le_self (s := S) _).trans_lt <| (measure_mono
      (t := {x | c ≤ ENNReal.ofReal (π x)}) fun _ ↦ ENNReal.ofReal_le_ofReal).trans_lt
      (lt_top_iff_ne_top.mpr fun htop ↦ ?_)
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr (by positivity))).ne',
      top_le_iff] at hm; exact ENNReal.one_ne_top hm
  · ext x; simp only [mem_iUnion, mem_univ, iff_true]
    exact if hx : x ∈ S then let ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < π x from hx)
      ⟨k, Or.inl (by simpa [one_div] using hk.le)⟩ else ⟨0, Or.inr hx⟩

private lemma trans_zero_pos_npos (h1 : IsReversibleSignalDensity μX dom π P) {Δ : ℝ} (hΔ : 0 < Δ)
    {x x' : X} (hx : x ∈ {z | 0 < π z}) (hx' : x' ∉ {z | 0 < π z}) : P Δ x x' = 0 := by
  have hrev := h1.reversible_everywhere hΔ x x'; rw [pi_zero_npos h1 hx', zero_mul] at hrev
  exact (mul_eq_zero.mp hrev).resolve_left (show 0 < π x from hx).ne'

/-- Extended-nonnegative Lebesgue-integral formulation of `costToGoAux` wrt a $\sigma$-finite
measure `μS`. -/
def costToGoLI (μS : Measure X) (P : ℝ → X → X → ℝ) (f : X → Y → ℝ) (Δ : ℝ)
    (y : ℕ → Y) : ℕ → ℕ → X → ℝ≥0∞
  | 0, _, _ => 1
  | k + 1, i, x =>
    ∫⁻ x', ENNReal.ofReal (P Δ x x' * f x' (y (i + 1))) * costToGoLI μS P f Δ y k (i + 1) x' ∂μS

/-- Base case `costToGoLI μS P f Δ y 0 i x = 1`. -/
@[simp] lemma costToGoLI_zero (μS : Measure X) (P : ℝ → X → X → ℝ) (f : X → Y → ℝ) (Δ : ℝ)
    (y : ℕ → Y) (i : ℕ) (x : X) : costToGoLI μS P f Δ y 0 i x = 1 := by rfl

/-- Inductive step of `costToGoLI`. -/
lemma costToGoLI_succ (μS : Measure X) (P : ℝ → X → X → ℝ) (f : X → Y → ℝ) (Δ : ℝ)
    (y : ℕ → Y) (k i : ℕ) (x : X) :
    costToGoLI μS P f Δ y (k + 1) i x =
      ∫⁻ x', ENNReal.ofReal (P Δ x x' * f x' (y (i + 1))) *
        costToGoLI μS P f Δ y k (i + 1) x' ∂μS := by rfl

/-- Measurability of `costToGoLI μS P f Δ y k i` on `X`. -/
lemma measurable_costToGoLI (μS : Measure X) [SigmaFinite μS]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {Δ : ℝ} (hΔ : 0 < Δ) (y : ℕ → Y) : ∀ k i, Measurable (costToGoLI μS P f Δ y k i)
  | 0, _ => measurable_const
  | k + 1, i => (((h1.measurable_trans Δ hΔ).mul ((h2.measurable_f (y (i + 1))).comp
      measurable_snd)).ennreal_ofReal.mul
    ((measurable_costToGoLI μS h1 h2 hΔ y k (i + 1)).comp measurable_snd)).lintegral_prod_right'

private lemma ennreal_mul_le_sq_add (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rw [sq, sq]; rcases le_total a b with h | h
  exacts [le_add_of_le_right (mul_le_mul' h le_rfl), le_add_of_le_left (mul_le_mul' le_rfl h)]

private lemma lintegral_f_pow_pi_lt_top (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1) (y : Y) (k : ℕ) :
    ∫⁻ x, ENNReal.ofReal (f x y) ^ k * ENNReal.ofReal (π x) ∂μX < ⊤ := by
  classical
  have hrep : ∀ k : ℕ, ∃ (c : ℝ) (m : M) (θ : Θ), 0 ≤ c ∧
      ∀ x : X, (if x ∈ dom then f x y else 0) ^ k * π x = c * (h x m θ * π x) := by
    intro k; induction k with
    | zero => exact ⟨1, origin, θ₀, zero_le_one, fun x ↦ by
        by_cases hx : x ∈ dom <;> simp [hθ₀, h1.pi_eq_zero_of_notMem, hx]⟩
    | succ k ih =>
      obtain ⟨c, m, θ, hc, hck⟩ := ih
      refine ⟨c * componentMarginal μX f h π m θ y, tMap y m, TMap y θ,
        mul_nonneg hc (componentMarginal_nonneg_of_integrable h1 h2 m θ y), fun x ↦ ?_⟩
      if hx : x ∈ dom then
        have hconj := h2.conjugate y m θ x hx; rw [← componentMarginal_apply] at hconj
        simp only [hx, ↓reduceIte, pow_succ']; rw [mul_assoc (f x y),
          show f x y ^ k * π x = c * (h x m θ * π x) by simpa [hx] using hck x,
          mul_left_comm (f x y) c, hconj]; ring
      else simp [h1.pi_eq_zero_of_notMem x hx]
  obtain ⟨c, m, θ, hc, hck⟩ := hrep k
  rw [show (fun x ↦ ENNReal.ofReal (f x y) ^ k * ENNReal.ofReal (π x)) =
      fun x ↦ ENNReal.ofReal (c * (h x m θ * π x)) from funext fun x ↦ if hx : x ∈ dom then by
      have hf := h2.nonneg_f x hx y
      rw [← ENNReal.ofReal_pow hf, ← ENNReal.ofReal_mul (pow_nonneg hf k),
        show f x y ^ k * π x = c * (h x m θ * π x) by simpa [hx] using hck x]
    else by simp [h1.pi_eq_zero_of_notMem x hx],
    ← ofReal_int_nn ((h2.integrable_g m θ).const_mul c) fun x ↦ if hx : x ∈ dom then
      mul_nonneg hc (mul_nonneg (h2.nonneg_h x hx m θ) (h1.nonneg_pi x))
      else by simp [h1.pi_eq_zero_of_notMem x hx]]
  exact ENNReal.ofReal_lt_top

private lemma dyadic_pow_lintegral_le (α : Type*) [MeasurableSpace α] :
    ∀ r : ℕ, ∃ C : ℕ, ∀ (ν : Measure α), ν Set.univ = 1 → ∀ {ψ : α → ℝ≥0∞}, Measurable ψ →
      (∫⁻ x', ψ x' ∂ν) ^ (2 ^ r) ≤ (C : ℝ≥0∞) * ∫⁻ x', (ψ x') ^ (2 ^ r) ∂ν
  | 0 => ⟨1, fun _ _ _ _ ↦ by simp⟩
  | r + 1 => by
    obtain ⟨C, hC⟩ := dyadic_pow_lintegral_le α r; refine ⟨2 * C ^ 2, fun ν hν ψ hψ ↦ ?_⟩
    have : IsFiniteMeasure ν := ⟨by rw [hν]; exact ENNReal.one_lt_top⟩
    have hsq : ∀ {φ : α → ℝ≥0∞}, Measurable φ →
        (∫⁻ x', φ x' ∂ν) ^ 2 ≤ 2 * ∫⁻ x', (φ x') ^ 2 ∂ν := fun {φ} hφ ↦ by
      rw [sq, ← lintegral_prod_mul hφ.aemeasurable hφ.aemeasurable]
      refine (lintegral_mono fun p : α × α ↦ ennreal_mul_le_sq_add (φ p.1) (φ p.2)).trans_eq ?_
      have hφ1 : Measurable (fun p : α × α ↦ φ p.1 ^ 2) := (hφ.comp measurable_fst).pow_const 2
      have hφ2 : Measurable (fun p : α × α ↦ φ p.2 ^ 2) := (hφ.comp measurable_snd).pow_const 2
      rw [lintegral_add_left hφ1, lintegral_prod _ hφ1.aemeasurable,
        lintegral_prod _ hφ2.aemeasurable]
      simp [hν, two_mul]
    calc (∫⁻ x', ψ x' ∂ν) ^ (2 ^ (r + 1)) = ((∫⁻ x', ψ x' ∂ν) ^ (2 ^ r)) ^ 2 := by
          rw [pow_succ, pow_mul]
      _ ≤ ((C : ℝ≥0∞) * ∫⁻ x', (ψ x') ^ (2 ^ r) ∂ν) ^ 2 := pow_le_pow_left' (hC ν hν hψ) 2
      _ ≤ (C : ℝ≥0∞) ^ 2 * (2 * ∫⁻ x', ((ψ x') ^ (2 ^ r)) ^ 2 ∂ν) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hsq (hψ.pow_const (2 ^ r))) zero_le
      _ = ((2 * C ^ 2 : ℕ) : ℝ≥0∞) * ∫⁻ x', (ψ x') ^ (2 ^ (r + 1)) ∂ν := by
          push_cast; simp_rw [← pow_mul, ← pow_succ]; ring

private lemma lintegral_costToGoLI_pow_lt_top (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {Δ : ℝ} (hΔ : 0 < Δ) {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1) (y : ℕ → Y) :
    let μS := μX.restrict {x | 0 < π x}
    ∀ k i r : ℕ, ∫⁻ x, costToGoLI μS P f Δ y k i x ^ (2 ^ r) * ENNReal.ofReal (π x) ∂μS < ⊤
  | 0, _, _ => by
    simp only [costToGoLI, one_pow, one_mul]
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt
      (by rw [← ofReal_int_nn h1.integrable_pi h1.nonneg_pi]; exact ENNReal.ofReal_lt_top)
  | k + 1, i, r => by
    set μS := μX.restrict {x | 0 < π x}; have : SigmaFinite μS := sigmaFinite_restrict_pos_pi h1
    obtain ⟨C, hC⟩ := dyadic_pow_lintegral_le X r
    let ψ := fun x' ↦ ENNReal.ofReal (f x' (y (i + 1))) * costToGoLI μS P f Δ y k (i + 1) x'
    have hψ : Measurable ψ :=
      (h2.measurable_f (y (i + 1))).ennreal_ofReal.mul (measurable_costToGoLI μS h1 h2 hΔ y k _)
    have hP_m : ∀ x, Measurable fun x' ↦ ENNReal.ofReal (P Δ x x') := fun x ↦
      ((h1.measurable_trans Δ hΔ).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    have hpoint : ∀ x ∈ {z | 0 < π z}, costToGoLI μS P f Δ y (k + 1) i x ^ (2 ^ r) ≤
        (C : ℝ≥0∞) * ∫⁻ x', ENNReal.ofReal (P Δ x x') * ψ x' ^ (2 ^ r) ∂μS := fun x hx ↦ by
      let νx := μS.withDensity fun x' ↦ ENNReal.ofReal (P Δ x x')
      have hνx : νx Set.univ = 1 := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          lintegral_restrict_pos_pi h1 fun x' hp0 ↦ by
            rw [trans_zero_pos_npos h1 hΔ hx (fun hp ↦ hp.ne' hp0), ENNReal.ofReal_zero],
          ← ofReal_int_nn (h1.integrable_trans Δ hΔ x (mem_dom_pos h1 hx))
            (h1.nonneg_trans Δ hΔ x), h1.integral_trans Δ hΔ x (mem_dom_pos h1 hx),
          ENNReal.ofReal_one]
      rw [show costToGoLI μS P f Δ y (k + 1) i x = ∫⁻ x', ψ x' ∂νx from by
          rw [costToGoLI,
            lintegral_withDensity_eq_lintegral_mul₀ (hP_m x).aemeasurable hψ.aemeasurable]
          exact lintegral_congr fun x' ↦ by
            rw [Pi.mul_apply]; dsimp only [ψ]
            rw [ENNReal.ofReal_mul (h1.nonneg_trans Δ hΔ x x'), mul_assoc],
        show (∫⁻ x', ENNReal.ofReal (P Δ x x') * ψ x' ^ (2 ^ r) ∂μS) = ∫⁻ x', ψ x' ^ (2 ^ r) ∂νx
          from (lintegral_withDensity_eq_lintegral_mul₀ (hP_m x).aemeasurable
            (hψ.pow_const (2 ^ r)).aemeasurable).symm]
      exact hC νx hνx hψ
    have hm_in : Measurable fun x ↦ ∫⁻ x', ENNReal.ofReal (P Δ x x') * ψ x' ^ (2 ^ r) ∂μS :=
      ((h1.measurable_trans Δ hΔ).ennreal_ofReal.mul
        ((hψ.pow_const (2 ^ r)).comp measurable_snd)).lintegral_prod_right'
    have hprod_m : Measurable fun x ↦
        (∫⁻ x', ENNReal.ofReal (P Δ x x') * ψ x' ^ (2 ^ r) ∂μS) * ENNReal.ofReal (π x) :=
      hm_in.mul h1.measurable_pi.ennreal_ofReal
    refine lt_of_le_of_lt ((setLIntegral_mono (hprod_m.const_mul (C : ℝ≥0∞)) fun x hx ↦
        (mul_le_mul_of_nonneg_right (hpoint x hx) zero_le).trans_eq
          (mul_assoc _ _ _)).trans_eq (lintegral_const_mul _ hprod_m))
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top C) ?_)
    rw [show (∫⁻ x in {z | 0 < π z},
          (∫⁻ x', ENNReal.ofReal (P Δ x x') * ψ x' ^ (2 ^ r) ∂μS) * ENNReal.ofReal (π x) ∂μX) =
        ∫⁻ x, (∫⁻ x', ENNReal.ofReal (P Δ x x') * ψ x' ^ (2 ^ r) ∂μS) *
          ENNReal.ofReal (π x) ∂μS from rfl,
      lintegral_swap_mul (ν := μS) (K := fun x x' ↦ ENNReal.ofReal (P Δ x x'))
        (h1.measurable_trans Δ hΔ).ennreal_ofReal (hψ.pow_const (2 ^ r))
        h1.measurable_pi.ennreal_ofReal]
    have hrev_le : ∀ x', (∫⁻ x, ENNReal.ofReal (π x) * ENNReal.ofReal (P Δ x x') ∂μS) ≤
        ENNReal.ofReal (π x') := fun x' ↦ by
      rw [show (fun x ↦ ENNReal.ofReal (π x) * ENNReal.ofReal (P Δ x x')) = fun x ↦
          ENNReal.ofReal (π x' * P Δ x' x) from funext fun x ↦ by
        rw [← ENNReal.ofReal_mul (h1.nonneg_pi x), h1.reversible_everywhere hΔ x x']]
      refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
      if hx' : x' ∈ dom then
        simp_rw [ENNReal.ofReal_mul (h1.nonneg_pi x')]
        rw [lintegral_const_mul _ (hP_m x'), ← ofReal_int_nn (h1.integrable_trans Δ hΔ x' hx')
            (h1.nonneg_trans Δ hΔ x'), h1.integral_trans Δ hΔ x' hx', ENNReal.ofReal_one, mul_one]
      else simp [h1.pi_eq_zero_of_notMem x' hx']
    have hmono2 : (∫⁻ x', ψ x' ^ (2 ^ r) *
        (∫⁻ x, ENNReal.ofReal (π x) * ENNReal.ofReal (P Δ x x') ∂μS) ∂μS) ≤
        (∫⁻ x', ENNReal.ofReal (f x' (y (i + 1))) ^ (2 ^ (r + 1)) * ENNReal.ofReal (π x') ∂μS) +
        ∫⁻ x', costToGoLI μS P f Δ y k (i + 1) x' ^ (2 ^ (r + 1)) * ENNReal.ofReal (π x') ∂μS :=
      (lintegral_mono fun x' ↦ (mul_le_mul_of_nonneg_left (hrev_le x') zero_le).trans (by
        dsimp only [ψ]; rw [mul_pow]
        exact (mul_le_mul_of_nonneg_right ((ennreal_mul_le_sq_add _ _).trans_eq
          (by simp_rw [← pow_mul, ← pow_succ])) zero_le).trans_eq (add_mul _ _ _))).trans_eq
        (lintegral_add_left (((h2.measurable_f (y (i + 1))).ennreal_ofReal.pow_const _).mul
          h1.measurable_pi.ennreal_ofReal) _)
    exact lt_of_le_of_lt hmono2 (ENNReal.add_lt_top.mpr ⟨(lintegral_mono' Measure.restrict_le_self
      le_rfl).trans_lt (lintegral_f_pow_pi_lt_top h1 h2 hθ₀ (y (i + 1)) (2 ^ (r + 1))),
      lintegral_costToGoLI_pow_lt_top h1 h2 hΔ hθ₀ y k (i + 1) (r + 1)⟩)

/-- Almost-everywhere finiteness and exact agreement `costToGoAux = (costToGoLI).toReal` on the
positive-prior locus `{z | 0 < π z}`. -/
lemma costToGoAux_eq_toReal_LI (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {Δ : ℝ} (hΔ : 0 < Δ) {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1) (y : ℕ → Y) :
    let μS := μX.restrict {x | 0 < π x}
    ∀ k i : ℕ, (∀ᵐ x ∂μS, costToGoLI μS P f Δ y k i x < ⊤) ∧ ∀ x ∈ {z | 0 < π z},
      costToGoAux μX P f Δ y k i x = (costToGoLI μS P f Δ y k i x).toReal := by
  classical
  intro μS; have : SigmaFinite μS := sigmaFinite_restrict_pos_pi h1
  have hS : MeasurableSet {z | 0 < π z} := measurableSet_lt measurable_const h1.measurable_pi
  have hae_fin : ∀ k i : ℕ, ∀ᵐ x ∂μS, costToGoLI μS P f Δ y k i x < ⊤ := fun k i ↦ by
    have hfin := lintegral_costToGoLI_pow_lt_top h1 h2 hΔ hθ₀ y k i 0
    simp only [pow_zero, pow_one] at hfin
    filter_upwards [ae_lt_top ((measurable_costToGoLI μS h1 h2 hΔ y k i).mul
      h1.measurable_pi.ennreal_ofReal) hfin.ne, ae_restrict_mem hS] with x hx hx_pos
    by_contra htop; rw [not_lt, top_le_iff] at htop
    have hx' : costToGoLI μS P f Δ y k i x * ENNReal.ofReal (π x) < ⊤ := hx
    rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hx_pos).ne'] at hx'; exact lt_irrefl ⊤ hx'
  intro k; induction k with
  | zero => intro i; exact ⟨hae_fin 0 i, fun _ _ ↦ by simp [costToGoAux, costToGoLI]⟩
  | succ k ih =>
    intro i; refine ⟨hae_fin (k + 1) i, fun x hx ↦ ?_⟩; obtain ⟨hae_k, heq_k⟩ := ih (i + 1)
    rw [costToGoAux, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x' hx' ↦ by
      rw [trans_zero_pos_npos h1 hΔ hx hx', zero_mul],
      integral_congr_ae (by filter_upwards [ae_restrict_mem hS] with x' hx'; rw [heq_k x' hx'])]
    have hmeas : Measurable (fun x' ↦ P Δ x x' * (f x' (y (i + 1)) *
        (costToGoLI μS P f Δ y k (i + 1) x').toReal)) :=
      (((h1.measurable_trans Δ hΔ).comp (measurable_const.prodMk measurable_id)).mul
        ((h2.measurable_f (y (i + 1))).mul
          (measurable_costToGoLI μS h1 h2 hΔ y k (i + 1)).ennreal_toReal))
    have hnn : ∀ x', 0 ≤ P Δ x x' * (f x' (y (i + 1)) *
        (costToGoLI μS P f Δ y k (i + 1) x').toReal) := fun x' ↦
      if hx' : x' ∈ dom then mul_nonneg (h1.nonneg_trans Δ hΔ x x')
        (mul_nonneg (h2.nonneg_f x' hx' (y (i + 1))) ENNReal.toReal_nonneg)
      else by rw [h1.trans_eq_zero_of_notMem Δ hΔ x x' hx', zero_mul]
    rw [integral_eq_toReal_ofReal hmeas.aemeasurable hnn, costToGoLI]
    congr 1; refine lintegral_congr_ae ?_; filter_upwards [hae_k] with x' hx'_lt
    if hx' : x' ∈ dom then
      rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (h1.nonneg_trans Δ hΔ x x')
        (h2.nonneg_f x' hx' (y (i + 1)))), ENNReal.ofReal_toReal hx'_lt.ne]
    else simp [h1.trans_eq_zero_of_notMem Δ hΔ x x' hx']

private lemma lintegral_mixture_mul_kernel [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {w : M → ℝ} (hw_nn : ∀ m, 0 ≤ w m) (hw_sum : Summable w) (θ : Θ)
    {K : X → ℝ} (hK_meas : Measurable K) (hK_nn : ∀ x, x ∈ dom → 0 ≤ K x)
    {R : M → ℝ} (hR : ∀ m, (∫⁻ x, ENNReal.ofReal (dualityFamilyDensity h π x m θ * K x) ∂μX) =
      ENNReal.ofReal (R m)) : (∫⁻ x, ENNReal.ofReal (dualityMixture h π w θ x * K x) ∂μX) =
      ∑' m, ENNReal.ofReal (w m * R m) := by
  have hm : ∀ m, Measurable fun x ↦ ENNReal.ofReal (dualityFamilyDensity h π x m θ * K x) :=
    fun m ↦ by simp_rw [dualityFamilyDensity_apply]
               exact (((h2.measurable_h m θ).mul h1.measurable_pi).mul hK_meas).ennreal_ofReal
  have hcongr : (∫⁻ x, ENNReal.ofReal (dualityMixture h π w θ x * K x) ∂μX) =
      ∫⁻ x, ∑' m, ENNReal.ofReal (w m * (dualityFamilyDensity h π x m θ * K x)) ∂μX := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_summable_dualityMixture_of_integrable h1 h2 hw_nn hw_sum θ] with x hx
    if hx_dom : x ∈ dom then
      rw [dualityMixture_apply, ← tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg (fun m ↦
        mul_nonneg (mul_nonneg (hw_nn m) (dualityFamilyDensity_nonneg_of_integrable h1 h2 x m θ))
          (hK_nn x hx_dom)) (hx.mul_right (K x))]
      exact tsum_congr fun m ↦ by rw [mul_assoc]
    else simp [h1.pi_eq_zero_of_notMem x hx_dom]
  rw [hcongr, lintegral_tsum fun m ↦ ((hm m).const_mul _).aemeasurable.congr
      (Filter.Eventually.of_forall fun _ ↦ (ENNReal.ofReal_mul (hw_nn m)).symm)]
  refine tsum_congr fun m ↦ ?_; simp_rw [ENNReal.ofReal_mul (hw_nn m)]
  rw [lintegral_const_mul _ (hm m), hR m, ← ENNReal.ofReal_mul (hw_nn m)]

private lemma backward_step_cm_summable [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {Δ : ℝ} (hΔ : 0 < Δ) {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1)
    (y : ℕ → Y) {n j : ℕ} {wNext : M → ℝ}
    (hwNext_nn : ∀ m, 0 ≤ wNext m) (hwNext_sum : Summable wNext)
    (hIH : ∀ x : X, costToGo μX P f Δ y n (j + 1) x * π x =
      dualityMixture h π wNext (backwardPredParam TMap ΘFlow Δ θ₀ y n (j + 1)) x) :
    let θPN := backwardPredParam TMap ΘFlow Δ θ₀ y n (j + 1)
    (∀ n', 0 ≤ wNext n' * componentMarginal μX f h π n' θPN (y (j + 1))) ∧
    Summable (fun n' ↦ wNext n' * componentMarginal μX f h π n' θPN (y (j + 1))) := by
  classical
  let θPN := backwardPredParam TMap ΘFlow Δ θ₀ y n (j + 1)
  have hcm_nn : ∀ n', 0 ≤ wNext n' * componentMarginal μX f h π n' θPN (y (j + 1)) := fun n' ↦
    mul_nonneg (hwNext_nn n') (componentMarginal_nonneg_of_integrable h1 h2 n' θPN (y (j + 1)))
  refine ⟨hcm_nn, summable_tsum_ofReal hcm_nn ?_⟩
  have htsum_eq : (∑' n', ENNReal.ofReal (wNext n' *
      componentMarginal μX f h π n' θPN (y (j + 1)))) =
      ∫⁻ x', ENNReal.ofReal (dualityMixture h π wNext θPN x' * f x' (y (j + 1))) ∂μX := by
    refine (lintegral_mixture_mul_kernel h1 h2 hwNext_nn hwNext_sum θPN
      (h2.measurable_f (y (j + 1))) (fun x' hx' ↦ h2.nonneg_f x' hx' (y (j + 1)))
      fun n' ↦ ?_).symm
    have hint_n : Integrable (fun x' ↦ dualityFamilyDensity h π x' n' θPN * f x' (y (j + 1)))
        μX := by
      simpa [dualityFamilyDensity_apply, mul_comm (f _ _), mul_assoc] using
        h2.integrable_f_mul_g (y (j + 1)) n' θPN
    rw [← ofReal_int_nn hint_n (fun x' ↦ if hx' : x' ∈ dom then
        mul_nonneg (dualityFamilyDensity_nonneg_of_integrable h1 h2 x' n' θPN)
          (h2.nonneg_f x' hx' (y (j + 1))) else by simp [h1.pi_eq_zero_of_notMem x' hx']),
      componentMarginal_apply]; simp_rw [dualityFamilyDensity_apply, mul_comm _ (f _ _)]
  rw [htsum_eq]; let μS := μX.restrict {z | 0 < π z}
  have : SigmaFinite μS := sigmaFinite_restrict_pos_pi h1
  obtain ⟨_, heq_L⟩ := costToGoAux_eq_toReal_LI h1 h2 hΔ hθ₀ y (n - (j + 1)) (j + 1)
  have hm1 : Measurable fun x' ↦ ENNReal.ofReal (f x' (y (j + 1))) ^ 2 * ENNReal.ofReal (π x') :=
    ((h2.measurable_f (y (j + 1))).ennreal_ofReal.pow_const 2).mul h1.measurable_pi.ennreal_ofReal
  have hm2 : Measurable (fun x' ↦ costToGoLI μS P f Δ y (n - (j + 1)) (j + 1) x' ^ 2 *
      ENNReal.ofReal (π x')) := ((measurable_costToGoLI μS h1 h2 hΔ y (n - (j + 1))
    (j + 1)).pow_const 2).mul h1.measurable_pi.ennreal_ofReal
  have hle_sum : (∫⁻ x', ENNReal.ofReal (dualityMixture h π wNext θPN x' * f x' (y (j + 1))) ∂μX) ≤
      (∫⁻ x', ENNReal.ofReal (f x' (y (j + 1))) ^ 2 * ENNReal.ofReal (π x') ∂μX) +
      ∫⁻ x', costToGoLI μS P f Δ y (n - (j + 1)) (j + 1) x' ^ 2 * ENNReal.ofReal (π x') ∂μS := by
    rw [← lintegral_restrict_pos_pi h1 fun x' hpi0 ↦ by
      rw [dualityMixture_eq_zero_of_pi_eq_zero h wNext θPN hpi0, zero_mul, ENNReal.ofReal_zero]]
    refine (setLIntegral_mono (hm1.add hm2) fun x' hx' ↦ by
      have hx'_dom : x' ∈ dom := mem_dom_pos h1 hx'
      rw [← hIH x', costToGo, heq_L x' hx', show ((costToGoLI μS P f Δ y (n - (j + 1))
          (j + 1) x').toReal * π x') * f x' (y (j + 1)) = (f x' (y (j + 1)) *
          (costToGoLI μS P f Δ y (n - (j + 1)) (j + 1) x').toReal) * π x' from by ring,
        ENNReal.ofReal_mul (mul_nonneg (h2.nonneg_f x' hx'_dom (y (j + 1))) ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (h2.nonneg_f x' hx'_dom (y (j + 1)))]
      exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ENNReal.ofReal_toReal_le
        zero_le).trans (ennreal_mul_le_sq_add _ _)) zero_le).trans_eq (add_mul _ _ _)).trans ?_
    rw [Pi.add_def, lintegral_add_left hm1]
    exact add_le_add (lintegral_mono' Measure.restrict_le_self le_rfl) le_rfl
  refine (lt_of_le_of_lt hle_sum (ENNReal.add_lt_top.mpr ⟨
    lintegral_f_pow_pi_lt_top h1 h2 hθ₀ (y (j + 1)) 2, ?_⟩)).ne
  simpa using lintegral_costToGoLI_pow_lt_top h1 h2 hΔ hθ₀ y (n - (j + 1)) (j + 1) 1

/-- Nonnegativity, summability, and exact `costToGo * π` duality-mixture identity for
`backwardWeights` across all `i ≤ n` under `IsIntegrableConjugateDualityFamily`. -/
theorem costToGo_mul_pi_eq_dualityMixture_of_integrable [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {Δ : ℝ} (hΔ : 0 < Δ) {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1)
    (y : ℕ → Y) {n i : ℕ} (hi : i ≤ n) :
    let wBack := backwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y n (i + 1)
    (∀ m, 0 ≤ wBack m) ∧ Summable wBack ∧
    ∀ x : X, costToGo μX P f Δ y n i x * π x =
      dualityMixture h π wBack (backwardPredParam TMap ΘFlow Δ θ₀ y n i) x := by
  classical
  suffices hrec : ∀ k ≤ n, let j := n - k
      let wBack := backwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y n (j + 1)
      (∀ m, 0 ≤ wBack m) ∧ Summable wBack ∧
      ∀ x : X, costToGo μX P f Δ y n j x * π x =
        dualityMixture h π wBack (backwardPredParam TMap ΘFlow Δ θ₀ y n j) x by
    simpa [show n - (n - i) = i by omega] using hrec (n - i) (Nat.sub_le n i)
  clear hi i; intro k hk; induction k with
  | zero =>
    dsimp only; rw [Nat.sub_zero, backwardWeights_terminal]
    refine ⟨fun m ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) m,
      summable_of_ne_finset_zero (s := {origin}) fun m hm ↦
        Set.indicator_of_notMem (by simpa using hm) 1, fun x ↦ ?_⟩
    rw [costToGo_self, one_mul, backwardPredParam_self, dualityMixture_origin_eq_pi h1 hθ₀]
  | succ k ih =>
    dsimp only; obtain ⟨hwNext_nn, hwNext_sum, hIH⟩ := ih (Nat.lt_of_succ_le hk).le
    let j := n - (k + 1); have hj_lt : j < n := by omega
    have hj_succ : n - k = j + 1 := by omega
    let wNext := backwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y n (j + 2)
    rw [show backwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y n ((n - k) + 1) = wNext
      from by rw [hj_succ]] at hwNext_nn hwNext_sum hIH; rw [hj_succ] at hIH
    obtain ⟨hcm_nn, hcm_sum⟩ :=
      backward_step_cm_summable h1 h2 hΔ hθ₀ y hwNext_nn hwNext_sum hIH
    let θPN := backwardPredParam TMap ΘFlow Δ θ₀ y n (j + 1)
    let θUN := backwardParam TMap ΘFlow Δ θ₀ y n (j + 1)
    let wCur := backwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y n (j + 1)
    let mN := fun n' ↦ tMap (y (j + 1)) n'
    have hwCur_eq : ∀ m, wCur m = ∑' n', wNext n' *
        componentMarginal μX f h π n' θPN (y (j + 1)) * pDual Δ θUN (mN n') m := fun m ↦ by
      simpa [wCur, wNext, θPN, θUN, mN] using
        backwardWeights_succ_of_lt μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y hj_lt m
    have hwCur_nn : ∀ m, 0 ≤ wCur m := fun m ↦ (hwCur_eq m).symm ▸ tsum_nonneg fun n' ↦
      mul_nonneg (hcm_nn n') (h3.nonneg_pDual Δ hΔ.le θUN (mN n') m)
    have hinner_sum_m : ∀ m, Summable (fun n' ↦ wNext n' *
        componentMarginal μX f h π n' θPN (y (j + 1)) * pDual Δ θUN (mN n') m) := fun m ↦
      Summable.of_nonneg_of_le (fun n' ↦ mul_nonneg (hcm_nn n')
        (h3.nonneg_pDual Δ hΔ.le θUN (mN n') m)) (fun n' ↦ mul_le_of_le_one_right (hcm_nn n') (by
          rw [← h3.tsum_pDual Δ hΔ.le θUN (mN n')]
          exact (h3.summable_pDual Δ hΔ.le θUN (mN n')).le_tsum m
            fun l _ ↦ h3.nonneg_pDual Δ hΔ.le θUN (mN n') l)) hcm_sum
    have hwCur_sum : Summable wCur := by
      refine summable_tsum_ofReal hwCur_nn ?_
      simp_rw [show ∀ m, ENNReal.ofReal (wCur m) = ∑' n', ENNReal.ofReal (wNext n' *
          componentMarginal μX f h π n' θPN (y (j + 1)) * pDual Δ θUN (mN n') m) from fun m ↦
        (hwCur_eq m).symm ▸ ENNReal.ofReal_tsum_of_nonneg (fun n' ↦ mul_nonneg (hcm_nn n')
          (h3.nonneg_pDual Δ hΔ.le θUN (mN n') m)) (hinner_sum_m m)]
      rw [tsum_comm, tsum_congr fun n' ↦ by
          rw [tsum_congr (fun m ↦ ENNReal.ofReal_mul (hcm_nn n')), ENNReal.tsum_mul_left,
            ← ENNReal.ofReal_tsum_of_nonneg (h3.nonneg_pDual Δ hΔ.le θUN (mN n'))
              (h3.summable_pDual Δ hΔ.le θUN (mN n')),
            h3.tsum_pDual Δ hΔ.le θUN (mN n'), ENNReal.ofReal_one, mul_one],
        ← ENNReal.ofReal_tsum_of_nonneg hcm_nn hcm_sum]; exact ENNReal.ofReal_ne_top
    refine ⟨hwCur_nn, hwCur_sum, fun x ↦ ?_⟩
    have hθUN : θUN = TMap (y (j + 1)) θPN := backwardParam_apply TMap ΘFlow Δ θ₀ y hj_lt
    have hθPj : backwardPredParam TMap ΘFlow Δ θ₀ y n j = ΘFlow Δ θUN :=
      backwardPredParam_of_lt TMap ΘFlow Δ θ₀ y hj_lt
    have hP_m : Measurable (fun x' ↦ P Δ x' x) :=
      (h1.measurable_trans Δ hΔ).comp (measurable_id.prodMk measurable_const)
    have hae_m : AEMeasurable (fun x' ↦
        (f x' (y (j + 1)) * dualityMixture h π wNext θPN x') * P Δ x' x) μX :=
      ((h2.measurable_f (y (j + 1))).aemeasurable.mul (integrable_dualityMixture_of_integrable h1
        h2 hwNext_nn hwNext_sum θPN).aemeasurable).mul hP_m.aemeasurable
    have hnn_int : ∀ x', 0 ≤ (f x' (y (j + 1)) * dualityMixture h π wNext θPN x') * P Δ x' x :=
      fun x' ↦ if hx' : x' ∈ dom then mul_nonneg (mul_nonneg (h2.nonneg_f x' hx' (y (j + 1)))
        (dualityMixture_nonneg_of_integrable h1 h2 hwNext_nn θPN x')) (h1.nonneg_trans Δ hΔ x' x)
      else by rw [dualityMixture_eq_zero_of_notMem h1 h wNext θPN hx', mul_zero, zero_mul]
    rw [costToGo_of_lt μX P f Δ y hj_lt x, mul_comm _ (π x), ← integral_const_mul,
      show (fun x' ↦ π x * (P Δ x x' * (f x' (y (j + 1)) * costToGo μX P f Δ y n (j + 1) x'))) =
        fun x' ↦ (f x' (y (j + 1)) * dualityMixture h π wNext θPN x') * P Δ x' x from funext
        fun x' ↦ by rw [← mul_assoc (π x), h1.reversible_everywhere hΔ x x', ← hIH x']; ring,
      integral_eq_toReal_ofReal hae_m hnn_int, dualityMixture_apply, tsum_eq_toReal_ofReal fun m ↦
        mul_nonneg (hwCur_nn m) (dualityFamilyDensity_nonneg_of_integrable h1 h2 x m
          (backwardPredParam TMap ΘFlow Δ θ₀ y n j))]
    congr 1
    have hL_split : (∫⁻ x', ENNReal.ofReal
        ((f x' (y (j + 1)) * dualityMixture h π wNext θPN x') * P Δ x' x) ∂μX) =
        ∑' n', ENNReal.ofReal (wNext n' * (componentMarginal μX f h π n' θPN (y (j + 1)) *
          propOp μX P Δ (fun z ↦ dualityFamilyDensity h π z (mN n') θUN) x)) := by
      rw [show (fun x' ↦ ENNReal.ofReal ((f x' (y (j + 1)) *
          dualityMixture h π wNext θPN x') * P Δ x' x)) = fun x' ↦ ENNReal.ofReal
          (dualityMixture h π wNext θPN x' * (f x' (y (j + 1)) * P Δ x' x)) from
          funext fun _ ↦ by ring_nf]
      refine lintegral_mixture_mul_kernel h1 h2 hwNext_nn hwNext_sum θPN
        ((h2.measurable_f (y (j + 1))).mul hP_m)
        (fun x' hx' ↦ mul_nonneg (h2.nonneg_f x' hx' (y (j + 1))) (h1.nonneg_trans Δ hΔ x' x))
        fun n' ↦ ?_
      have hint_p : Integrable (fun x' ↦ dualityFamilyDensity h π x' (mN n') θUN * P Δ x' x) μX :=
        if hx_dom : x ∈ dom then by
          rw [show (fun x' ↦ dualityFamilyDensity h π x' (mN n') θUN * P Δ x' x) =
              fun x' ↦ π x * (h x' (mN n') θUN * P Δ x x') from funext fun x' ↦ by
            rw [dualityFamilyDensity_apply, mul_assoc, h1.reversible_everywhere hΔ x' x]; ring]
          exact (h3.integrable_h_mul_trans Δ hΔ x hx_dom (mN n') θUN).const_mul (π x)
        else by
          rw [show (fun x' ↦ dualityFamilyDensity h π x' (mN n') θUN * P Δ x' x) = fun _ ↦ 0 from
            funext fun x' ↦ by rw [h1.trans_eq_zero_of_notMem Δ hΔ x' x hx_dom, mul_zero]]
          exact integrable_zero X ℝ μX
      have hcongr_n : ∀ x', dualityFamilyDensity h π x' n' θPN * (f x' (y (j + 1)) * P Δ x' x) =
          componentMarginal μX f h π n' θPN (y (j + 1)) *
            (dualityFamilyDensity h π x' (tMap (y (j + 1)) n') θUN * P Δ x' x) := fun x' ↦ by
        have hconj := mul_dualityFamilyDensity_eq_of_integrable h1 h2 (y (j + 1)) n' θPN x'
        rw [← hθUN] at hconj
        calc dualityFamilyDensity h π x' n' θPN * (f x' (y (j + 1)) * P Δ x' x)
            = (f x' (y (j + 1)) * dualityFamilyDensity h π x' n' θPN) * P Δ x' x := by ring
          _ = _ := by rw [hconj]; ring
      dsimp only [Pi.mul_apply]
      rw [lintegral_congr fun x' ↦ congrArg ENNReal.ofReal (hcongr_n x'),
        ← ofReal_int_nn (hint_p.const_mul _) (fun x' ↦ mul_nonneg
          (componentMarginal_nonneg_of_integrable h1 h2 n' θPN (y (j + 1)))
          (mul_nonneg (dualityFamilyDensity_nonneg_of_integrable h1 h2 x' (mN n') θUN)
            (h1.nonneg_trans Δ hΔ x' x))), integral_const_mul, ← propOp_apply]
    have hterm : ∀ n', ENNReal.ofReal (wNext n' * (componentMarginal μX f h π n' θPN (y (j + 1)) *
        propOp μX P Δ (fun z ↦ dualityFamilyDensity h π z (mN n') θUN) x)) = ∑' m, ENNReal.ofReal
          (wNext n' * componentMarginal μX f h π n' θPN (y (j + 1)) * pDual Δ θUN (mN n') m *
            dualityFamilyDensity h π x m (ΘFlow Δ θUN)) := fun n' ↦ by
      rw [propOp_dualityFamilyDensity h1 h3 hΔ (mN n') θUN x, ← mul_assoc,
        ENNReal.ofReal_mul (hcm_nn n'), ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg
          (h3.nonneg_pDual Δ hΔ.le θUN (mN n') m) (dualityFamilyDensity_nonneg_of_integrable h1
          h2 x m (ΘFlow Δ θUN))) (if hx_dom : x ∈ dom then by
            simp_rw [dualityFamilyDensity_apply, ← mul_assoc]
            exact (h3.summable_pDual_mul_h Δ hΔ x hx_dom (mN n') θUN).mul_right (π x)
          else by simp [h1.pi_eq_zero_of_notMem x hx_dom]), ← ENNReal.tsum_mul_left]
      exact tsum_congr fun m ↦ by
        rw [← ENNReal.ofReal_mul (hcm_nn n')]; simp only [mul_assoc]; rfl
    rw [hL_split, tsum_congr hterm, tsum_comm]
    refine tsum_congr fun m ↦ ?_; rw [hθPj, hwCur_eq m, ← tsum_mul_right]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun n' ↦ mul_nonneg (mul_nonneg (hcm_nn n')
        (h3.nonneg_pDual Δ hΔ.le θUN (mN n') m))
        (dualityFamilyDensity_nonneg_of_integrable h1 h2 x m (ΘFlow Δ θUN)))
      ((hinner_sum_m m).mul_right (dualityFamilyDensity h π x m (ΘFlow Δ θUN)))).symm

/-- Nonnegativity, summability, and exact `costToGo * π` duality-mixture identity for
`backwardWeights` across all `i ≤ n`. -/
theorem costToGo_mul_pi_eq_dualityMixture [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {Δ : ℝ} (hΔ : 0 < Δ) {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1)
    (y : ℕ → Y) {n i : ℕ} (hi : i ≤ n) :
    let wBack := backwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y n (i + 1)
    (∀ m, 0 ≤ wBack m) ∧ Summable wBack ∧
    ∀ x : X, costToGo μX P f Δ y n i x * π x =
      dualityMixture h π wBack (backwardPredParam TMap ΘFlow Δ θ₀ y n i) x :=
  costToGo_mul_pi_eq_dualityMixture_of_integrable h1 (h2.toIntegrable h1) h3 hΔ hθ₀ y hi

/-- Pointwise cost-to-go expansion $p(y_{i+1:n} \mid x) =
\sum_{\mathbf{m} \in \mathcal{M}} \overleftarrow{w}_{\mathbf{m}}^{(i+1)}
h(x, \mathbf{m}, \overleftarrow{\vartheta}_{i|i+1:n})$ whenever $\pi(x) \ne 0$, under
`IsIntegrableConjugateDualityFamily`. -/
theorem costToGo_eq_tsum_backwardWeights_of_integrable [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {Δ : ℝ} (hΔ : 0 < Δ) {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1)
    (y : ℕ → Y) {n i : ℕ} (hi : i < n) {x : X} (hπx : π x ≠ 0) :
    costToGo μX P f Δ y n i x =
      ∑' m, backwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y n (i + 1) m *
        h x m (backwardPredParam TMap ΘFlow Δ θ₀ y n i) := by
  obtain ⟨_, _, hmix⟩ := costToGo_mul_pi_eq_dualityMixture_of_integrable h1 h2 h3 hΔ hθ₀ y hi.le
  refine mul_right_cancel₀ hπx ?_; rw [hmix x, dualityMixture_apply, ← tsum_mul_right]
  exact tsum_congr fun m ↦ by rw [dualityFamilyDensity_apply, mul_assoc]

/-- Pointwise cost-to-go expansion $p(y_{i+1:n} \mid x) =
\sum_{\mathbf{m} \in \mathcal{M}} \overleftarrow{w}_{\mathbf{m}}^{(i+1)}
h(x, \mathbf{m}, \overleftarrow{\vartheta}_{i|i+1:n})$ whenever $\pi(x) \ne 0$. -/
theorem costToGo_eq_tsum_backwardWeights [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {Δ : ℝ} (hΔ : 0 < Δ) {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1)
    (y : ℕ → Y) {n i : ℕ} (hi : i < n) {x : X} (hπx : π x ≠ 0) :
    costToGo μX P f Δ y n i x =
      ∑' m, backwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y n (i + 1) m *
        h x m (backwardPredParam TMap ΘFlow Δ θ₀ y n i) :=
  costToGo_eq_tsum_backwardWeights_of_integrable h1 (h2.toIntegrable h1) h3 hΔ hθ₀ y hi hπx

/-! ### Smoothing normalizing constant without global $\sigma$-finiteness -/

/-- Exact factorization of the smoothing normalizing denominator into the product of future
predictive marginal likelihoods $\prod_{k=i+1}^n \mu_{\nu_{k|0:k-1}}(y_k)$ (hence strictly
positive), proved without requiring `[SigmaFinite μX]`. -/
theorem integral_costToGo_mul_hmmFilterDensity_of_integrable [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {Δ : ℝ} (hΔ : 0 < Δ) {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1)
    (y : ℕ → Y) {n i : ℕ} (hi : i ≤ n)
    (hmarg : ∀ k ≤ n, 0 < marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)) :
    Integrable (fun z ↦ costToGo μX P f Δ y n i z * hmmFilterDensity μX P f Δ π y i z) μX ∧
    (∫ z, costToGo μX P f Δ y n i z * hmmFilterDensity μX P f Δ π y i z ∂μX =
      ∏ k ∈ Finset.Ico (i + 1) (n + 1),
        marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)) ∧
    0 < ∫ z, costToGo μX P f Δ y n i z * hmmFilterDensity μX P f Δ π y i z ∂μX := by
  let μS := μX.restrict {z | 0 < π z}; have : SigmaFinite μS := sigmaFinite_restrict_pos_pi h1
  have hS : MeasurableSet {z | 0 < π z} := measurableSet_lt measurable_const h1.measurable_pi
  have hres : ∀ m ≤ n, (∫⁻ z, ENNReal.ofReal
        (costToGo μX P f Δ y n m z * hmmFilterDensity μX P f Δ π y m z) ∂μX) =
      ∫⁻ z, costToGoLI μS P f Δ y (n - m) m z *
        ENNReal.ofReal (hmmFilterDensity μX P f Δ π y m z) ∂μS := fun m hm ↦ by
    obtain ⟨_, _, _, _, _, _, _, hFm⟩ := hmmFilterDensity_eq_dualityMixture_of_integrable
      h1 h2 h3 hΔ hθ₀ y m fun k hk ↦ hmarg k (hk.trans hm)
    obtain ⟨hae_Lm, heq_Lm⟩ := costToGoAux_eq_toReal_LI h1 h2 hΔ hθ₀ y (n - m) m
    rw [← lintegral_restrict_pos_pi h1 fun z hpi0 ↦ by
      rw [hFm z, dualityMixture_eq_zero_of_pi_eq_zero h _ _ hpi0, mul_zero, ENNReal.ofReal_zero]]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_Lm, ae_restrict_mem hS] with z hz_fin hz_pos
    rw [costToGo, heq_Lm z hz_pos, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hz_fin.ne]
  have hL_rec : ∀ r ≤ n, let j := n - r
      ∫⁻ z, ENNReal.ofReal (costToGo μX P f Δ y n j z * hmmFilterDensity μX P f Δ π y j z) ∂μX =
        ENNReal.ofReal (∏ k ∈ Finset.Ico (j + 1) (n + 1),
          marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)) := by
    intro r hr; induction r with
    | zero =>
      dsimp only; rw [Nat.sub_zero, Finset.Ico_self, Finset.prod_empty]
      simp_rw [costToGo_self, one_mul]
      obtain ⟨_, _, _, _, hwF_nn, hwF_sum, hwF_one, hF_eq⟩ :=
        hmmFilterDensity_eq_dualityMixture_of_integrable h1 h2 h3 hΔ hθ₀ y n hmarg
      simp_rw [hF_eq]
      rw [← ofReal_int_nn (integrable_dualityMixture_of_integrable h1 h2 hwF_nn hwF_sum _)
        (dualityMixture_nonneg_of_integrable h1 h2 hwF_nn _),
        integral_dualityMixture_of_integrable h1 h2 hwF_nn hwF_sum hwF_one]
    | succ r ihr =>
      dsimp only; have ih_val := ihr (Nat.lt_of_succ_le hr).le; dsimp only at ih_val
      let j := n - (r + 1); have hj_lt : j < n := by omega
      rw [show n - r = j + 1 by omega] at ih_val
      obtain ⟨_, _, _, _, hwFj_nn, hwFj_sum, _, hFj_eq⟩ :=
        hmmFilterDensity_eq_dualityMixture_of_integrable h1 h2 h3 hΔ hθ₀ y j
          fun k hk ↦ hmarg k (hk.trans hj_lt.le)
      obtain ⟨_, _, _, _, hwFj1_nn, _, _, hFj1_eq⟩ :=
        hmmFilterDensity_eq_dualityMixture_of_integrable h1 h2 h3 hΔ hθ₀ y (j + 1)
          fun k hk ↦ hmarg k (hk.trans hj_lt)
      rw [hres j hj_lt.le, show n - j = (n - (j + 1)) + 1 by omega]; simp_rw [costToGoLI]
      let ψ : X → ℝ≥0∞ := fun x' ↦
        ENNReal.ofReal (f x' (y (j + 1))) * costToGoLI μS P f Δ y (n - (j + 1)) (j + 1) x'
      have hψ : Measurable ψ := ((h2.measurable_f (y (j + 1))).ennreal_ofReal).mul
        (measurable_costToGoLI μS h1 h2 hΔ y (n - (j + 1)) (j + 1))
      have hF_m : Measurable fun z ↦ ENNReal.ofReal (hmmFilterDensity μX P f Δ π y j z) := by
        simp_rw [hFj_eq]; exact measurable_ofReal_mixture h1 h2 hwFj_nn _
      have hF1_m :
          Measurable fun x' ↦ ENNReal.ofReal (hmmFilterDensity μX P f Δ π y (j + 1) x') := by
        simp_rw [hFj1_eq]; exact measurable_ofReal_mixture h1 h2 hwFj1_nn _
      simp_rw [show ∀ z, (∫⁻ x', ENNReal.ofReal (P Δ z x' * f x' (y (j + 1))) *
          costToGoLI μS P f Δ y (n - (j + 1)) (j + 1) x' ∂μS) =
          ∫⁻ x', ENNReal.ofReal (P Δ z x') * ψ x' ∂μS from fun z ↦ lintegral_congr fun x' ↦ by
        dsimp only [ψ]; rw [ENNReal.ofReal_mul (h1.nonneg_trans Δ hΔ z x'), mul_assoc]]
      rw [lintegral_swap_mul (ν := μS) (K := fun z x' ↦ ENNReal.ofReal (P Δ z x'))
        (h1.measurable_trans Δ hΔ).ennreal_ofReal hψ hF_m]
      have hZj1_pos :
          0 < marginalLikelihood μX f (hmmPredDensity μX P f Δ π y (j + 1)) (y (j + 1)) :=
        hmarg (j + 1) hj_lt
      have hae_x' : (∫⁻ x', ψ x' * (∫⁻ z, ENNReal.ofReal (hmmFilterDensity μX P f Δ π y j z) *
            ENNReal.ofReal (P Δ z x') ∂μS) ∂μS) =
          ∫⁻ x', ENNReal.ofReal
              (marginalLikelihood μX f (hmmPredDensity μX P f Δ π y (j + 1)) (y (j + 1))) *
            (costToGoLI μS P f Δ y (n - (j + 1)) (j + 1) x' *
              ENNReal.ofReal (hmmFilterDensity μX P f Δ π y (j + 1) x')) ∂μS := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (s := {z | 0 < π z})
            (ae_summable_and_integrable_propOp_dualityMixture_of_integrable h1 h2 h3 hΔ hwFj_nn
              hwFj_sum (forwardParam TMap ΘFlow Δ θ₀ y j)),
          ae_restrict_mem hS] with x' ⟨_, hint_x'⟩ hx'_pos
        have hx'_dom : x' ∈ dom := mem_dom_pos h1 hx'_pos
        rw [← (funext hFj_eq : hmmFilterDensity μX P f Δ π y j = _)] at hint_x'
        have hfull : (∫⁻ z, ENNReal.ofReal (hmmFilterDensity μX P f Δ π y j z) *
              ENNReal.ofReal (P Δ z x') ∂μS) =
            ENNReal.ofReal (hmmPredDensity μX P f Δ π y (j + 1) x') := by
          rw [show (fun z ↦ ENNReal.ofReal (hmmFilterDensity μX P f Δ π y j z) *
              ENNReal.ofReal (P Δ z x')) = fun z ↦
              ENNReal.ofReal (hmmFilterDensity μX P f Δ π y j z * P Δ z x') from funext fun z ↦
              (ENNReal.ofReal_mul (by
                rw [hFj_eq z]; exact dualityMixture_nonneg_of_integrable h1 h2 hwFj_nn _ z)).symm,
            lintegral_restrict_pos_pi h1 fun z hpi0 ↦ by
              rw [hFj_eq z, dualityMixture_eq_zero_of_pi_eq_zero h _ _ hpi0, zero_mul,
                ENNReal.ofReal_zero],
            ← ofReal_int_nn hint_x' (fun z ↦ mul_nonneg (by
                rw [hFj_eq z]; exact dualityMixture_nonneg_of_integrable h1 h2 hwFj_nn _ z)
              (h1.nonneg_trans Δ hΔ z x')), ← propOp_apply, ← hmmPredDensity_succ]
        have hf_mul_pred : f x' (y (j + 1)) * hmmPredDensity μX P f Δ π y (j + 1) x' =
            marginalLikelihood μX f (hmmPredDensity μX P f Δ π y (j + 1)) (y (j + 1)) *
              hmmFilterDensity μX P f Δ π y (j + 1) x' := by
          rw [hmmFilterDensity_eq_updateOp, updateOp_apply, mul_div_cancel₀ _ hZj1_pos.ne']
        rw [hfull]; dsimp only [ψ]
        calc _ = costToGoLI μS P f Δ y (n - (j + 1)) (j + 1) x' *
              (ENNReal.ofReal (f x' (y (j + 1))) *
                ENNReal.ofReal (hmmPredDensity μX P f Δ π y (j + 1) x')) := by ring
          _ = _ := by rw [← ENNReal.ofReal_mul (h2.nonneg_f x' hx'_dom (y (j + 1))), hf_mul_pred,
              ENNReal.ofReal_mul hZj1_pos.le]; ring
      have hprod_m : Measurable fun x' ↦
          costToGoLI μS P f Δ y (n - (j + 1)) (j + 1) x' *
            ENNReal.ofReal (hmmFilterDensity μX P f Δ π y (j + 1) x') :=
        (measurable_costToGoLI μS h1 h2 hΔ y (n - (j + 1)) (j + 1)).mul hF1_m
      rw [hae_x', lintegral_const_mul _ hprod_m, ← hres (j + 1) hj_lt, ih_val,
        ← ENNReal.ofReal_mul hZj1_pos.le]
      congr 1; have hconsec := Finset.prod_Ico_consecutive
        (fun k ↦ marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k))
        (Nat.le_succ (j + 1)) (show j + 2 ≤ n + 1 by omega)
      rwa [Nat.Ico_succ_singleton, Finset.prod_singleton] at hconsec
  have hL_i : ∫⁻ z, ENNReal.ofReal
        (costToGo μX P f Δ y n i z * hmmFilterDensity μX P f Δ π y i z) ∂μX =
      ENNReal.ofReal (∏ k ∈ Finset.Ico (i + 1) (n + 1),
        marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)) := by
    simpa [show n - (n - i) = i by omega] using hL_rec (n - i) (Nat.sub_le n i)
  obtain ⟨_, _, _, _, hwFi_nn, hwFi_sum, _, hFi_eq⟩ :=
    hmmFilterDensity_eq_dualityMixture_of_integrable h1 h2 h3 hΔ hθ₀ y i fun k hk ↦
      hmarg k (hk.trans hi)
  obtain ⟨_, heq_Li⟩ := costToGoAux_eq_toReal_LI h1 h2 hΔ hθ₀ y (n - i) i
  have hae_m : AEMeasurable
      (fun z ↦ costToGo μX P f Δ y n i z * hmmFilterDensity μX P f Δ π y i z) μX := by
    rw [show (fun z ↦ costToGo μX P f Δ y n i z * hmmFilterDensity μX P f Δ π y i z) = fun z ↦
        (costToGoLI μS P f Δ y (n - i) i z).toReal * dualityMixture h π
          (forwardWeights μX f h π origin tMap TMap ΘFlow pDual Δ θ₀ y i)
          (forwardParam TMap ΘFlow Δ θ₀ y i) z from funext fun z ↦ by
      rw [hFi_eq z]
      if hz : z ∈ {z | 0 < π z} then rw [costToGo, heq_Li z hz]
      else rw [dualityMixture_eq_zero_of_pi_eq_zero h _ _ (pi_zero_npos h1 hz),
        mul_zero, mul_zero]]
    exact (measurable_costToGoLI μS h1 h2 hΔ y (n - i) i).ennreal_toReal.aemeasurable.mul
      (integrable_dualityMixture_of_integrable h1 h2 hwFi_nn hwFi_sum _).aemeasurable
  have hnn : ∀ z, 0 ≤ costToGo μX P f Δ y n i z * hmmFilterDensity μX P f Δ π y i z := fun z ↦ by
    rw [hFi_eq z]; exact mul_nonneg (costToGo_nonneg_of_integrable h1 h2 hΔ y n i z)
      (dualityMixture_nonneg_of_integrable h1 h2 hwFi_nn _ z)
  have hprod_pos : 0 < ∏ k ∈ Finset.Ico (i + 1) (n + 1),
      marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k) :=
    Finset.prod_pos fun k hk ↦ hmarg k (by rw [Finset.mem_Ico] at hk; omega)
  have hint_eq : ∫ z, costToGo μX P f Δ y n i z * hmmFilterDensity μX P f Δ π y i z ∂μX =
      ∏ k ∈ Finset.Ico (i + 1) (n + 1),
        marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k) := by
    rw [integral_eq_toReal_ofReal hae_m hnn, hL_i, ENNReal.toReal_ofReal hprod_pos.le]
  exact ⟨integrable_nn_ne_top hae_m hnn (hL_i ▸ ENNReal.ofReal_ne_top), hint_eq,
    hint_eq ▸ hprod_pos⟩

/-- Exact factorization of the smoothing normalizing denominator into the product of future
predictive marginal likelihoods $\prod_{k=i+1}^n \mu_{\nu_{k|0:k-1}}(y_k)$ (hence strictly
positive), proved without requiring `[SigmaFinite μX]`. -/
theorem integral_costToGo_mul_hmmFilterDensity [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {Δ : ℝ} (hΔ : 0 < Δ) {θ₀ : Θ} (hθ₀ : ∀ x ∈ dom, h x origin θ₀ = 1)
    (y : ℕ → Y) {n i : ℕ} (hi : i ≤ n)
    (hmarg : ∀ k ≤ n, 0 < marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)) :
    Integrable (fun z ↦ costToGo μX P f Δ y n i z * hmmFilterDensity μX P f Δ π y i z) μX ∧
    (∫ z, costToGo μX P f Δ y n i z * hmmFilterDensity μX P f Δ π y i z ∂μX =
      ∏ k ∈ Finset.Ico (i + 1) (n + 1),
        marginalLikelihood μX f (hmmPredDensity μX P f Δ π y k) (y k)) ∧
    0 < ∫ z, costToGo μX P f Δ y n i z * hmmFilterDensity μX P f Δ π y i z ∂μX :=
  integral_costToGo_mul_hmmFilterDensity_of_integrable h1 (h2.toIntegrable h1) h3 hΔ hθ₀ y hi
    hmarg

end CostToGoAndBackwardDuality

end Papers.arxiv_2310_00599

end
