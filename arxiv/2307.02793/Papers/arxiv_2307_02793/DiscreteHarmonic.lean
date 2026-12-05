module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioia Carinci, Chiara Franceschini, Davide
   Gabrielli, Cristian Giardinà, Dimitrios Tsagkarogiannis, "Solvable stationary non equilibrium
   states", arXiv:2307.02793 (v2), https://arxiv.org/abs/2307.02793. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.OrderSimplex
public import Mathlib.Probability.Distributions.Geometric

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Discrete Harmonic Model (s = 1/2): Generators, Stationarity, and Invariant Measure

This module formalizes the definitions and adjoint stationarity characterization from Sections 2
and 3 of Carinci, Franceschini, Gabrielli, Giardinà, and Tsagkarogiannis (arXiv:2307.02793v2)
for the one-dimensional boundary-driven discrete harmonic model ($s = 1/2$) on $N \ge 1$ sites
with reservoir parameters $0 < \beta_A < \beta_B < 1$.

## Main definitions and results

- `Papers.arxiv_2307_02793.siteDelta`: unit particle configuration $\delta_x$.
- `Papers.arxiv_2307_02793.discreteBulkGenerator`,
  `Papers.arxiv_2307_02793.discreteBoundGenerator`,
  `Papers.arxiv_2307_02793.discreteGenerator`, and
  `Papers.arxiv_2307_02793.discreteGenerator_one_eq`: Markov generator
  $L_N = L_N^{\mathrm{bulk}} + L_N^{\mathrm{bound}}$ and its $N = 1$ specialization $L_1$.
- `Papers.arxiv_2307_02793.IsDiscreteStationary`,
  `Papers.arxiv_2307_02793.isDiscreteStationary_one_iff`,
  `Papers.arxiv_2307_02793.tsum_mul_discreteGenerator_eq_zero`, and
  `Papers.arxiv_2307_02793.isDiscreteStationary_of_tsum_mul_discreteGenerator_eq_zero`:
  pointwise stationarity condition and equivalence with $\sum_\eta \mu(\eta) L_N f(\eta) = 0$
  for finitely supported $f$.
- `Papers.arxiv_2307_02793.reservoirDensity` and
  `Papers.arxiv_2307_02793.geometricMeanWeight`: reservoir densities $\rho(\beta)$ and
  geometric weights $\mathcal{G}_m$ linked to `ProbabilityTheory.geometricMeasure`.
- `Papers.arxiv_2307_02793.prodGeometricWeight`,
  `Papers.arxiv_2307_02793.discreteInvariantWeight`,
  `Papers.arxiv_2307_02793.discreteInvariantMeasure`, and
  `Papers.arxiv_2307_02793.isProbabilityMeasure_discreteInvariantMeasure`: inhomogeneous product
  geometric weights, ordered-simplex mixture weight $\mu_N^{\rho_A,\rho_B}$, and invariant
  probability measure.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_02793

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

/-! ## Section 1: Configurations, Generators, and Stationarity -/

/-- Unit particle configuration $\delta_x : \mathrm{Fin}\,N \to \mathbb{N}$ supported at `x`. -/
def siteDelta {N : ℕ} (x : Fin N) : Fin N → ℕ :=
  Pi.single x 1

/-- Definitional characterization of `siteDelta`. -/
theorem siteDelta_def {N : ℕ} (x : Fin N) : siteDelta x = Pi.single x 1 := by
  rw [siteDelta]

@[simp]
theorem siteDelta_apply_self {N : ℕ} (x : Fin N) : siteDelta x x = 1 := by
  rw [siteDelta_def, Pi.single_eq_same]

@[simp]
theorem siteDelta_apply_ne {N : ℕ} {x y : Fin N} (h : y ≠ x) : siteDelta x y = 0 := by
  rw [siteDelta_def, Pi.single_eq_of_ne h]

private lemma add_smul_siteDelta_apply {N : ℕ} (η : Fin N → ℕ) (x i : Fin N) (k : ℕ) :
    (η + k • siteDelta x) i = if i = x then η i + k else η i := by
  by_cases h : i = x <;> simp [siteDelta_def, h]

private lemma sub_smul_siteDelta_apply {N : ℕ} (η : Fin N → ℕ) (x i : Fin N) (k : ℕ) :
    (η - k • siteDelta x) i = if i = x then η i - k else η i := by
  by_cases h : i = x <;> simp [siteDelta_def, h]

private lemma add_sub_siteDelta_apply {N : ℕ} (η : Fin N → ℕ) {x y : Fin N} (hxy : x ≠ y)
    (k : ℕ) (i : Fin N) :
    (η + k • siteDelta x - k • siteDelta y) i =
      if i = y then η i - k else if i = x then η i + k else η i := by
  by_cases hiy : i = y
  · subst hiy
    simp [siteDelta_def, hxy]
  · by_cases hix : i = x
    · subst hix
      simp [siteDelta_def, hiy]
    · simp [siteDelta_def, hix, hiy]

private lemma sub_add_siteDelta_eq {N : ℕ} (η : Fin N → ℕ) {x y : Fin N} (hxy : x ≠ y)
    (k : ℕ) :
    (fun i ↦ if i = x then η i - k else if i = y then η i + k else η i) =
      η - k • siteDelta x + k • siteDelta y := by
  ext i
  by_cases hix : i = x
  · subst hix
    simp [siteDelta_def, hxy]
  · by_cases hiy : i = y
    · subst hiy
      simp [siteDelta_def, hix]
    · simp [siteDelta_def, hix, hiy]

/-- Bulk part $L_N^{\mathrm{bulk}}$ of the discrete harmonic generator. -/
def discreteBulkGenerator (N : ℕ) (f : (Fin N → ℕ) → ℝ) (η : Fin N → ℕ) : ℝ :=
  ∑ x : Fin N, ∑ y : Fin N,
    if x.val + 1 = y.val ∨ y.val + 1 = x.val then
      ∑ k ∈ Finset.Icc 1 (η x), (1 / (k : ℝ)) *
        (f (fun i ↦ if i = x then η i - k else if i = y then η i + k else η i) - f η)
    else 0

/-- Definitional characterization of `discreteBulkGenerator`. -/
theorem discreteBulkGenerator_def (N : ℕ) (f : (Fin N → ℕ) → ℝ) (η : Fin N → ℕ) :
    discreteBulkGenerator N f η =
      ∑ x : Fin N, ∑ y : Fin N,
        if x.val + 1 = y.val ∨ y.val + 1 = x.val then
          ∑ k ∈ Finset.Icc 1 (η x), (1 / (k : ℝ)) *
            (f (fun i ↦ if i = x then η i - k else if i = y then η i + k else η i) - f η)
        else 0 := by
  rw [discreteBulkGenerator]

@[simp]
theorem discreteBulkGenerator_one (f : (Fin 1 → ℕ) → ℝ) (η : Fin 1 → ℕ) :
    discreteBulkGenerator 1 f η = 0 := by
  simp [discreteBulkGenerator_def]

/-- Boundary part $L_N^{\mathrm{bound}}$ of the discrete harmonic generator. Requires `0 < N`
so that boundary sites `⟨0, hN⟩` and `⟨N - 1, _⟩` exist. -/
def discreteBoundGenerator (N : ℕ) (hN : 0 < N) (βA βB : ℝ)
    (f : (Fin N → ℕ) → ℝ) (η : Fin N → ℕ) : ℝ :=
  let x₀ : Fin N := ⟨0, hN⟩
  let xN : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  (∑ k ∈ Finset.Icc 1 (η x₀), (1 / (k : ℝ)) * (f (η - k • siteDelta x₀) - f η)) +
  (∑' k : ℕ, (βA ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (f (η + (k + 1) • siteDelta x₀) - f η)) +
  (∑ k ∈ Finset.Icc 1 (η xN), (1 / (k : ℝ)) * (f (η - k • siteDelta xN) - f η)) +
  (∑' k : ℕ, (βB ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (f (η + (k + 1) • siteDelta xN) - f η))

/-- Definitional characterization of `discreteBoundGenerator`. -/
theorem discreteBoundGenerator_def (N : ℕ) (hN : 0 < N) (βA βB : ℝ)
    (f : (Fin N → ℕ) → ℝ) (η : Fin N → ℕ) :
    discreteBoundGenerator N hN βA βB f η =
      let x₀ : Fin N := ⟨0, hN⟩
      let xN : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
      (∑ k ∈ Finset.Icc 1 (η x₀), (1 / (k : ℝ)) * (f (η - k • siteDelta x₀) - f η)) +
      (∑' k : ℕ, (βA ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) *
        (f (η + (k + 1) • siteDelta x₀) - f η)) +
      (∑ k ∈ Finset.Icc 1 (η xN), (1 / (k : ℝ)) * (f (η - k • siteDelta xN) - f η)) +
      (∑' k : ℕ, (βB ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) *
        (f (η + (k + 1) • siteDelta xN) - f η)) := by
  rw [discreteBoundGenerator]

/-- Full Markov generator $L_N = L_N^{\mathrm{bulk}} + L_N^{\mathrm{bound}}$. -/
def discreteGenerator (N : ℕ) (hN : 0 < N) (βA βB : ℝ)
    (f : (Fin N → ℕ) → ℝ) (η : Fin N → ℕ) : ℝ :=
  discreteBulkGenerator N f η + discreteBoundGenerator N hN βA βB f η

/-- Definitional characterization of `discreteGenerator`. -/
theorem discreteGenerator_def (N : ℕ) (hN : 0 < N) (βA βB : ℝ)
    (f : (Fin N → ℕ) → ℝ) (η : Fin N → ℕ) :
    discreteGenerator N hN βA βB f η =
      discreteBulkGenerator N f η + discreteBoundGenerator N hN βA βB f η := by
  rw [discreteGenerator]

/-- Summability of the logarithmic series $\sum_{k=0}^\infty \beta^{k+1} / (k+1)$ for
$|\beta| < 1$. -/
theorem summable_pow_succ_div_of_abs_lt_one {β : ℝ} (hβ : |β| < 1) :
    Summable fun k : ℕ ↦ β ^ (k + 1) / ((k + 1 : ℕ) : ℝ) :=
  ((Real.hasSum_pow_div_log_of_abs_lt_one hβ).congr_fun fun k ↦ by push_cast; rfl).summable

private lemma summable_bound_inject {N : ℕ} {β : ℝ} (hβ : |β| < 1)
    {f : (Fin N → ℕ) → ℝ} (hf : ∃ C : ℝ, ∀ ζ, |f ζ| ≤ C) (x : Fin N) (η : Fin N → ℕ) :
    Summable fun k : ℕ ↦
      (β ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (f (η + (k + 1) • siteDelta x) - f η) := by
  rcases hf with ⟨C, hC⟩
  have hmaj : Summable fun k : ℕ ↦ (2 * C) * (|β| ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) :=
    (summable_pow_succ_div_of_abs_lt_one (by simpa using hβ)).mul_left (2 * C)
  refine Summable.of_norm_bounded hmaj fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
  have hdiff : |f (η + (k + 1) • siteDelta x) - f η| ≤ 2 * C := by
    calc
      |f (η + (k + 1) • siteDelta x) - f η|
          ≤ |f (η + (k + 1) • siteDelta x)| + |f η| := abs_sub _ _
      _ ≤ C + C := add_le_add (hC _) (hC _)
      _ = 2 * C := by ring
  calc
    (|β| ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * |f (η + (k + 1) • siteDelta x) - f η|
        ≤ (|β| ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (2 * C) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = 2 * C * (|β| ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by ring

/-- Specialization of `discreteGenerator` at $N = 1$ for bounded `f` and `|βA| < 1`,
`|βB| < 1`. -/
theorem discreteGenerator_one_eq {βA βB : ℝ} (hβA : |βA| < 1) (hβB : |βB| < 1)
    {f : (Fin 1 → ℕ) → ℝ} (hf : ∃ C : ℝ, ∀ ζ, |f ζ| ≤ C) (η : Fin 1 → ℕ) :
    discreteGenerator 1 Nat.one_pos βA βB f η =
      (∑ k ∈ Finset.Icc 1 (η 0), (2 / (k : ℝ)) * (f (η - k • siteDelta 0) - f η)) +
        ∑' k : ℕ, ((βA ^ (k + 1) + βB ^ (k + 1)) / ((k + 1 : ℕ) : ℝ)) *
          (f (η + (k + 1) • siteDelta 0) - f η) := by
  have hsA := summable_bound_inject hβA hf (0 : Fin 1) η
  have hsB := summable_bound_inject hβB hf (0 : Fin 1) η
  rw [discreteGenerator_def, discreteBulkGenerator_one, zero_add, discreteBoundGenerator_def]
  change
    (∑ k ∈ Finset.Icc 1 (η 0), (1 / (k : ℝ)) * (f (η - k • siteDelta 0) - f η)) +
    (∑' k : ℕ, (βA ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (f (η + (k + 1) • siteDelta 0) - f η)) +
    (∑ k ∈ Finset.Icc 1 (η 0), (1 / (k : ℝ)) * (f (η - k • siteDelta 0) - f η)) +
    (∑' k : ℕ, (βB ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (f (η + (k + 1) • siteDelta 0) - f η)) =
    (∑ k ∈ Finset.Icc 1 (η 0), (2 / (k : ℝ)) * (f (η - k • siteDelta 0) - f η)) +
    ∑' k : ℕ, ((βA ^ (k + 1) + βB ^ (k + 1)) / ((k + 1 : ℕ) : ℝ)) *
      (f (η + (k + 1) • siteDelta 0) - f η)
  have hsum_exit :
      (∑ k ∈ Finset.Icc 1 (η 0), (1 / (k : ℝ)) * (f (η - k • siteDelta 0) - f η)) +
        (∑ k ∈ Finset.Icc 1 (η 0), (1 / (k : ℝ)) * (f (η - k • siteDelta 0) - f η)) =
      ∑ k ∈ Finset.Icc 1 (η 0), (2 / (k : ℝ)) * (f (η - k • siteDelta 0) - f η) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum_inj :
      (∑' k : ℕ, (βA ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (f (η + (k + 1) • siteDelta 0) - f η)) +
        (∑' k : ℕ, (βB ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) *
          (f (η + (k + 1) • siteDelta 0) - f η)) =
      ∑' k : ℕ, ((βA ^ (k + 1) + βB ^ (k + 1)) / ((k + 1 : ℕ) : ℝ)) *
        (f (η + (k + 1) • siteDelta 0) - f η) := by
    rw [← hsA.tsum_add hsB]
    exact tsum_congr fun k ↦ by ring
  linarith

/-- Pointwise stationarity condition for a weight function `μ : (Fin N → ℕ) → ℝ` on
$N \ge 1$ sites with boundary parameters `βA, βB`. -/
def IsDiscreteStationary (N : ℕ) (hN : 0 < N) (βA βB : ℝ) (μ : (Fin N → ℕ) → ℝ) : Prop :=
  let x₀ : Fin N := ⟨0, hN⟩
  let xN : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  ∀ η : Fin N → ℕ,
    μ η * ((∑' k : ℕ, βA ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) +
        (∑ x : Fin N, ∑ k ∈ Finset.Icc 1 (η x), (2 : ℝ) / (k : ℝ)) +
        (∑' k : ℕ, βB ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) =
      (∑ k ∈ Finset.Icc 1 (η x₀), μ (η - k • siteDelta x₀) * (βA ^ k / (k : ℝ))) +
      (∑' k : ℕ, μ (η + (k + 1) • siteDelta x₀) * (1 / ((k + 1 : ℕ) : ℝ))) +
      (∑ x : Fin (N - 1), ∑ k ∈ Finset.Icc 1 (η ⟨x.val + 1, by omega⟩),
        μ (η + k • siteDelta ⟨x.val, by omega⟩ - k • siteDelta ⟨x.val + 1, by omega⟩) *
          (1 / (k : ℝ))) +
      (∑ x : Fin (N - 1), ∑ k ∈ Finset.Icc 1 (η ⟨x.val, by omega⟩),
        μ (η + k • siteDelta ⟨x.val + 1, by omega⟩ - k • siteDelta ⟨x.val, by omega⟩) *
          (1 / (k : ℝ))) +
      (∑ k ∈ Finset.Icc 1 (η xN), μ (η - k • siteDelta xN) * (βB ^ k / (k : ℝ))) +
      (∑' k : ℕ, μ (η + (k + 1) • siteDelta xN) * (1 / ((k + 1 : ℕ) : ℝ)))

/-- Definitional characterization of `IsDiscreteStationary`. -/
theorem isDiscreteStationary_def (N : ℕ) (hN : 0 < N) (βA βB : ℝ)
    (μ : (Fin N → ℕ) → ℝ) :
    IsDiscreteStationary N hN βA βB μ ↔
      let x₀ : Fin N := ⟨0, hN⟩
      let xN : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
      ∀ η : Fin N → ℕ,
        μ η * ((∑' k : ℕ, βA ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) +
            (∑ x : Fin N, ∑ k ∈ Finset.Icc 1 (η x), (2 : ℝ) / (k : ℝ)) +
            (∑' k : ℕ, βB ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) =
          (∑ k ∈ Finset.Icc 1 (η x₀), μ (η - k • siteDelta x₀) * (βA ^ k / (k : ℝ))) +
          (∑' k : ℕ, μ (η + (k + 1) • siteDelta x₀) * (1 / ((k + 1 : ℕ) : ℝ))) +
          (∑ x : Fin (N - 1), ∑ k ∈ Finset.Icc 1 (η ⟨x.val + 1, by omega⟩),
            μ (η + k • siteDelta ⟨x.val, by omega⟩ - k • siteDelta ⟨x.val + 1, by omega⟩) *
              (1 / (k : ℝ))) +
          (∑ x : Fin (N - 1), ∑ k ∈ Finset.Icc 1 (η ⟨x.val, by omega⟩),
            μ (η + k • siteDelta ⟨x.val + 1, by omega⟩ - k • siteDelta ⟨x.val, by omega⟩) *
              (1 / (k : ℝ))) +
          (∑ k ∈ Finset.Icc 1 (η xN), μ (η - k • siteDelta xN) * (βB ^ k / (k : ℝ))) +
          (∑' k : ℕ, μ (η + (k + 1) • siteDelta xN) * (1 / ((k + 1 : ℕ) : ℝ))) := by
  rw [IsDiscreteStationary]

/-- Equivalence between `IsDiscreteStationary` at $N = 1$ and the single-site stationarity
equation under summability of the boundary series. -/
theorem isDiscreteStationary_one_iff {βA βB : ℝ} (hβA : |βA| < 1) (hβB : |βB| < 1)
    {μ : (Fin 1 → ℕ) → ℝ}
    (hμ : ∀ η : Fin 1 → ℕ,
      Summable fun k : ℕ ↦ μ (η + (k + 1) • siteDelta 0) * (1 / ((k + 1 : ℕ) : ℝ))) :
    IsDiscreteStationary 1 Nat.one_pos βA βB μ ↔
      ∀ η : Fin 1 → ℕ,
        μ η * ((∑' k : ℕ, (βA ^ (k + 1) + βB ^ (k + 1)) / ((k + 1 : ℕ) : ℝ)) +
            ∑ k ∈ Finset.Icc 1 (η 0), (2 : ℝ) / (k : ℝ)) =
          (∑' k : ℕ, μ (η + (k + 1) • siteDelta 0) * ((2 : ℝ) / ((k + 1 : ℕ) : ℝ))) +
            ∑ k ∈ Finset.Icc 1 (η 0),
              μ (η - k • siteDelta 0) * ((βA ^ k + βB ^ k) / (k : ℝ)) := by
  have hsA := summable_pow_succ_div_of_abs_lt_one hβA
  have hsB := summable_pow_succ_div_of_abs_lt_one hβB
  have hsum_AB :
      (∑' k : ℕ, βA ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) +
        (∑' k : ℕ, βB ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) =
      ∑' k : ℕ, (βA ^ (k + 1) + βB ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) := by
    rw [← hsA.tsum_add hsB]
    exact tsum_congr fun k ↦ by ring
  rw [isDiscreteStationary_def]
  refine forall_congr' fun η ↦ ?_
  have hz1 : ∀ g : Fin (1 - 1) → ℝ, (∑ x : Fin (1 - 1), g x) = 0 := fun g ↦
    Finset.sum_eq_zero fun x _ ↦ Fin.elim0 (Fin.cast (Nat.sub_self 1) x)
  have hsite : (∑ x : Fin 1, ∑ k ∈ Finset.Icc 1 (η x), (2 : ℝ) / (k : ℝ)) =
      ∑ k ∈ Finset.Icc 1 (η 0), (2 : ℝ) / (k : ℝ) :=
    Fin.sum_univ_one _
  have hμsum :
      (∑' k : ℕ, μ (η + (k + 1) • siteDelta 0) * (1 / ((k + 1 : ℕ) : ℝ))) +
        (∑' k : ℕ, μ (η + (k + 1) • siteDelta 0) * (1 / ((k + 1 : ℕ) : ℝ))) =
      ∑' k : ℕ, μ (η + (k + 1) • siteDelta 0) * ((2 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    rw [← (hμ η).tsum_add (hμ η)]
    exact tsum_congr fun k ↦ by ring
  have hcreate :
      (∑ k ∈ Finset.Icc 1 (η 0), μ (η - k • siteDelta 0) * (βA ^ k / (k : ℝ))) +
        (∑ k ∈ Finset.Icc 1 (η 0), μ (η - k • siteDelta 0) * (βB ^ k / (k : ℝ))) =
      ∑ k ∈ Finset.Icc 1 (η 0),
        μ (η - k • siteDelta 0) * ((βA ^ k + βB ^ k) / (k : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  change (μ η * ((∑' k : ℕ, βA ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) +
      (∑ x : Fin 1, ∑ k ∈ Finset.Icc 1 (η x), (2 : ℝ) / (k : ℝ)) +
      (∑' k : ℕ, βB ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) =
    (∑ k ∈ Finset.Icc 1 (η 0), μ (η - k • siteDelta 0) * (βA ^ k / (k : ℝ))) +
    (∑' k : ℕ, μ (η + (k + 1) • siteDelta 0) * (1 / ((k + 1 : ℕ) : ℝ))) +
    (∑ x : Fin (1 - 1), ∑ k ∈ Finset.Icc 1 (η ⟨x.val + 1, by omega⟩),
      μ (η + k • siteDelta ⟨x.val, by omega⟩ - k • siteDelta ⟨x.val + 1, by omega⟩) *
        (1 / (k : ℝ))) +
    (∑ x : Fin (1 - 1), ∑ k ∈ Finset.Icc 1 (η ⟨x.val, by omega⟩),
      μ (η + k • siteDelta ⟨x.val + 1, by omega⟩ - k • siteDelta ⟨x.val, by omega⟩) *
        (1 / (k : ℝ))) +
    (∑ k ∈ Finset.Icc 1 (η 0), μ (η - k • siteDelta 0) * (βB ^ k / (k : ℝ))) +
    (∑' k : ℕ, μ (η + (k + 1) • siteDelta 0) * (1 / ((k + 1 : ℕ) : ℝ)))) ↔ _
  have hlhs :
      μ η * ((∑' k : ℕ, βA ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) +
        (∑ k ∈ Finset.Icc 1 (η 0), (2 : ℝ) / (k : ℝ)) +
        (∑' k : ℕ, βB ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) =
      μ η * ((∑' k : ℕ, (βA ^ (k + 1) + βB ^ (k + 1)) / ((k + 1 : ℕ) : ℝ)) +
        ∑ k ∈ Finset.Icc 1 (η 0), (2 : ℝ) / (k : ℝ)) := by
    linear_combination μ η * hsum_AB
  rw [hz1, hz1, hsite, hlhs]
  constructor <;> intro h <;> linarith

private lemma summable_abs_shift {N : ℕ} {μ : (Fin N → ℕ) → ℝ}
    (hμ : Summable fun η ↦ |μ η|) (x : Fin N) (ζ : Fin N → ℕ) :
    Summable fun k : ℕ ↦ μ (ζ + (k + 1) • siteDelta x) * (1 / ((k + 1 : ℕ) : ℝ)) := by
  let e : ℕ → Fin N → ℕ := fun k ↦ ζ + (k + 1) • siteDelta x
  have he : Function.Injective e := fun k₁ k₂ h ↦ by
    have hi := congr_fun h x
    simp only [e, add_smul_siteDelta_apply, ↓reduceIte] at hi
    omega
  refine Summable.of_norm_bounded (hμ.comp_injective he) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_one, Nat.abs_cast]
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  simpa [e] using mul_le_of_le_one_right (abs_nonneg _) (div_le_one_of_le₀ hk1 (by positivity))

private lemma hasSum_exit_ind {N : ℕ} {μ : (Fin N → ℕ) → ℝ}
    (hμ : Summable fun η ↦ |μ η|) (x : Fin N) (ζ : Fin N → ℕ) :
    HasSum (fun η : Fin N → ℕ ↦
        ∑ k ∈ Finset.Icc 1 (η x), (1 / (k : ℝ)) * (μ η * if η - k • siteDelta x = ζ then 1 else 0))
      (∑' k : ℕ, μ (ζ + (k + 1) • siteDelta x) * (1 / ((k + 1 : ℕ) : ℝ))) := by
  let e : ℕ → Fin N → ℕ := fun k ↦ ζ + (k + 1) • siteDelta x
  have he : Function.Injective e := fun k₁ k₂ h ↦ by
    have hi := congr_fun h x
    simp only [e, add_smul_siteDelta_apply, ↓reduceIte] at hi
    omega
  rw [← Function.Injective.hasSum_iff he (fun η hη ↦ by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [ite_eq_right_iff.mpr (fun hsub ↦ by
      have hjpos : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjle : j ≤ η x := (Finset.mem_Icc.mp hj).2
      exfalso
      apply hη
      refine ⟨j - 1, ?_⟩
      ext i
      have hi := congr_fun hsub i
      by_cases hix : i = x
      · subst hix
        simp only [sub_smul_siteDelta_apply, ↓reduceIte] at hi
        simp only [e, add_smul_siteDelta_apply, ↓reduceIte]
        omega
      · simp only [sub_smul_siteDelta_apply, hix, ↓reduceIte] at hi
        simp only [e, add_smul_siteDelta_apply, hix, ↓reduceIte]
        exact hi.symm), mul_zero, mul_zero])]
  refine (summable_abs_shift hμ x ζ).hasSum.congr_fun fun k ↦ ?_
  have hkx : (e k) x = ζ x + (k + 1) := by simp [e]
  change (∑ j ∈ Finset.Icc 1 ((e k) x),
      (1 / (j : ℝ)) * (μ (e k) * if e k - j • siteDelta x = ζ then 1 else 0)) =
    μ (e k) * (1 / ((k + 1 : ℕ) : ℝ))
  rw [Finset.sum_eq_single (k + 1)]
  · have heq' : e k - (k + 1) • siteDelta x = ζ := by
      ext i
      by_cases hix : i = x <;> simp [e, hix]
    simp only [heq', ↓reduceIte]
    ring
  · intro j hj hjk
    rw [ite_eq_right_iff.mpr (fun hsub ↦ by
      have hjx := congr_fun hsub x
      simp only [e, sub_smul_siteDelta_apply, add_smul_siteDelta_apply, ↓reduceIte] at hjx
      have hjb := Finset.mem_Icc.mp hj
      exfalso; omega), mul_zero, mul_zero]
  · intro hnot
    exact absurd (by simp [hkx] : k + 1 ∈ Finset.Icc 1 ((e k) x)) hnot

private lemma hasSum_create_ind {N : ℕ} (μ : (Fin N → ℕ) → ℝ) (β : ℝ)
    (x : Fin N) (ζ : Fin N → ℕ) :
    HasSum (fun η : Fin N → ℕ ↦
        ∑' k : ℕ, (β ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) *
          (μ η * if η + (k + 1) • siteDelta x = ζ then 1 else 0))
      (∑ k ∈ Finset.Icc 1 (ζ x), μ (ζ - k • siteDelta x) * (β ^ k / (k : ℝ))) := by
  let e : ℕ → Fin N → ℕ := fun k ↦ ζ - (k + 1) • siteDelta x
  have hin : ∀ k ∈ Finset.range (ζ x), e k + (k + 1) • siteDelta x = ζ := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    ext i
    by_cases hix : i = x
    · subst hix
      simp only [e, add_smul_siteDelta_apply, sub_smul_siteDelta_apply, ↓reduceIte]
      omega
    · simp [e, hix]
  have heval : ∀ η : Fin N → ℕ,
      (∑' k : ℕ, (β ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) *
        (μ η * if η + (k + 1) • siteDelta x = ζ then 1 else 0)) =
      ∑ k ∈ Finset.range (ζ x),
        if η = e k then μ (e k) * (β ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) else 0 := by
    intro η
    rw [tsum_eq_sum (s := Finset.range (ζ x)) fun k hk ↦ ?_]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      by_cases hη : η = e k
      · subst hη; simp only [hin k hk, ↓reduceIte, mul_one]; ring
      · have hne : η + (k + 1) • siteDelta x ≠ ζ := fun h ↦ hη (by
          ext i
          have hi := congr_fun h i
          by_cases hix : i = x
          · subst hix
            simp only [add_smul_siteDelta_apply, ↓reduceIte] at hi
            simp only [e, sub_smul_siteDelta_apply, ↓reduceIte]
            omega
          · simpa [e, add_smul_siteDelta_apply, sub_smul_siteDelta_apply, hix] using hi)
        simp only [hη, hne, ↓reduceIte, mul_zero]
    · rw [Finset.mem_range, not_lt] at hk
      rw [ite_eq_right_iff.mpr (fun h ↦ by
        have hx := congr_fun h x
        simp only [add_smul_siteDelta_apply, ↓reduceIte] at hx
        exfalso; omega), mul_zero, mul_zero]
  simp_rw [heval]
  have hsum_range := hasSum_sum (s := Finset.range (ζ x)) fun k _ ↦
    hasSum_ite_eq (e k) (μ (e k) * (β ^ (k + 1) / ((k + 1 : ℕ) : ℝ)))
  have hbij : (∑ k ∈ Finset.range (ζ x), μ (e k) * (β ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) =
      ∑ k ∈ Finset.Icc 1 (ζ x), μ (ζ - k • siteDelta x) * (β ^ k / (k : ℝ)) := by
    refine Finset.sum_bij' (fun k _ ↦ k + 1) (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩
    · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega)
    · intro k _; omega
    · intro k hk; have := Finset.mem_Icc.mp hk; omega
    · intro k _; rfl
  rwa [← hbij]

private lemma hasSum_hop_ind {N : ℕ} (μ : (Fin N → ℕ) → ℝ)
    {x y : Fin N} (hxy : x ≠ y) (ζ : Fin N → ℕ) :
    HasSum (fun η : Fin N → ℕ ↦
        ∑ k ∈ Finset.Icc 1 (η x), (1 / (k : ℝ)) *
          (μ η * if η - k • siteDelta x + k • siteDelta y = ζ then 1 else 0))
      (∑ k ∈ Finset.Icc 1 (ζ y), μ (ζ + k • siteDelta x - k • siteDelta y) * (1 / (k : ℝ))) := by
  let e : ℕ → Fin N → ℕ := fun k ↦ ζ + k • siteDelta x - k • siteDelta y
  have he_apply : ∀ k i, e k i = if i = y then ζ i - k else if i = x then ζ i + k else ζ i :=
    fun k i ↦ add_sub_siteDelta_apply ζ hxy k i
  have heval : ∀ η : Fin N → ℕ,
      (∑ k ∈ Finset.Icc 1 (η x), (1 / (k : ℝ)) *
        (μ η * if η - k • siteDelta x + k • siteDelta y = ζ then 1 else 0)) =
      ∑ k ∈ Finset.Icc 1 (ζ y), if η = e k then μ (e k) * (1 / (k : ℝ)) else 0 := by
    intro η
    by_cases hcond : ∃ k ∈ Finset.Icc 1 (η x), η - k • siteDelta x + k • siteDelta y = ζ
    · rcases hcond with ⟨k₀, hk₀, rfl⟩
      have hk₀m := Finset.mem_Icc.mp hk₀
      have he_eq : e k₀ = η := by
        ext i
        rw [he_apply, ← sub_add_siteDelta_eq η hxy k₀]
        by_cases hiy : i = y
        · subst hiy; simp [hxy.symm]
        · by_cases hix : i = x
          · subst hix; simp only [hiy, ↓reduceIte]; omega
          · simp [hix, hiy]
      rw [Finset.sum_eq_single k₀, Finset.sum_eq_single k₀]
      · simp [he_eq]; ring
      · intro k hk hne
        rw [ite_eq_right_iff.mpr fun hηe ↦ by
          have hy := congr_fun hηe y
          rw [he_apply, ← sub_add_siteDelta_eq η hxy k₀] at hy
          simp only [↓reduceIte, hxy.symm] at hy
          have hkm := Finset.mem_Icc.mp hk
          rw [← sub_add_siteDelta_eq η hxy k₀] at hkm
          simp only [↓reduceIte, hxy.symm] at hkm
          exfalso; omega]
      · intro hnot; exact absurd (by simp [hk₀m.1] : k₀ ∈ Finset.Icc 1 _) hnot
      · intro k hk hne
        rw [ite_eq_right_iff.mpr (fun hsum ↦ by
          have hy := congr_fun hsum y
          rw [← sub_add_siteDelta_eq η hxy k, ← sub_add_siteDelta_eq η hxy k₀] at hy
          simp only [hxy.symm, ↓reduceIte] at hy
          exfalso; omega), mul_zero, mul_zero]
      · intro hnot; exact absurd hk₀ hnot
    · have hL : (∑ k ∈ Finset.Icc 1 (η x), (1 / (k : ℝ)) *
          (μ η * if η - k • siteDelta x + k • siteDelta y = ζ then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd ⟨k, hk, h⟩ hcond), mul_zero, mul_zero]
      have hR : (∑ k ∈ Finset.Icc 1 (ζ y), if η = e k then μ (e k) * (1 / (k : ℝ)) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [ite_eq_right_iff.mpr]
          intro hη
          exfalso
          apply hcond
          have hkm := Finset.mem_Icc.mp hk
          refine ⟨k, Finset.mem_Icc.mpr ⟨hkm.1, ?_⟩, ?_⟩
          · have hx := congr_fun hη x
            rw [he_apply] at hx
            simp only [hxy, ↓reduceIte] at hx
            omega
          · ext i
            have hi := congr_fun hη i
            rw [he_apply] at hi
            rw [← sub_add_siteDelta_eq η hxy k]
            by_cases hix : i = x
            · subst hix; simp only [hxy, ↓reduceIte] at hi ⊢; omega
            · by_cases hiy : i = y
              · subst hiy; simp only [↓reduceIte, hix] at hi ⊢; omega
              · simp only [hiy, hix, ↓reduceIte] at hi ⊢; exact hi
      rw [hL, hR]
  simp_rw [heval]
  exact hasSum_sum (s := Finset.Icc 1 (ζ y)) fun k _ ↦ hasSum_ite_eq (e k) (μ (e k) * (1 / (k : ℝ)))

private lemma exit_count_eq_two {N : ℕ} (hN : 0 < N) (z : Fin N) :
    (if z = ⟨0, hN⟩ then (1 : ℝ) else 0) +
      (if z = ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ then 1 else 0) +
      ∑ y : Fin N, (if z.val + 1 = y.val ∨ y.val + 1 = z.val then (1 : ℝ) else 0) = 2 := by
  have hzlt : z.val < N := z.isLt
  have hsum :
      (∑ y : Fin N, (if z.val + 1 = y.val ∨ y.val + 1 = z.val then (1 : ℝ) else 0)) =
        (if z.val + 1 < N then 1 else 0) + (if 0 < z.val then 1 else 0) := by
    have hsplit : ∀ y : Fin N,
        (if z.val + 1 = y.val ∨ y.val + 1 = z.val then (1 : ℝ) else 0) =
          (if z.val + 1 = y.val then 1 else 0) + (if y.val + 1 = z.val then 1 else 0) := fun y ↦ by
      split_ifs <;> first | omega | norm_num
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : (∑ y : Fin N, if z.val + 1 = y.val then (1 : ℝ) else 0) =
        if z.val + 1 < N then 1 else 0 := by
      split_ifs with hlt
      · rw [Finset.sum_eq_single ⟨z.val + 1, hlt⟩]
        · simp
        · intro y _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hne
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    have h2 : (∑ y : Fin N, if y.val + 1 = z.val then (1 : ℝ) else 0) =
        if 0 < z.val then 1 else 0 := by
      split_ifs with hpos
      · rw [Finset.sum_eq_single ⟨z.val - 1, by omega⟩]
        · simp [show z.val - 1 + 1 = z.val by omega]
        · intro y _ hne
          exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) hne
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    rw [h1, h2]
  rw [hsum]
  have hNpos : 0 < N := hN
  by_cases h0 : z.val = 0 <;> by_cases hlast : z.val = N - 1 <;>
    simp only [Fin.ext_iff, h0, hlast, ↓reduceIte, zero_add, add_zero] <;>
    split_ifs <;> first | omega | norm_num

private lemma decomp_mul_discreteGenerator_ind {N : ℕ} (hN : 0 < N) {βA βB : ℝ}
    (hβA : |βA| < 1) (hβB : |βB| < 1) (μ : (Fin N → ℕ) → ℝ) (ζ η : Fin N → ℕ) :
    let x₀ : Fin N := ⟨0, hN⟩
    let xN : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
    let ind : (Fin N → ℕ) → ℝ := fun ξ ↦ if ξ = ζ then 1 else 0
    μ η * discreteGenerator N hN βA βB ind η =
      (∑ x : Fin N, ∑ y : Fin N,
        if x.val + 1 = y.val ∨ y.val + 1 = x.val then
          ∑ k ∈ Finset.Icc 1 (η x), (1 / (k : ℝ)) *
            (μ η * ind (η - k • siteDelta x + k • siteDelta y)) else 0) +
      (∑ k ∈ Finset.Icc 1 (η x₀), (1 / (k : ℝ)) * (μ η * ind (η - k • siteDelta x₀))) +
      (∑' k : ℕ, (βA ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (μ η * ind (η + (k + 1) • siteDelta x₀))) +
      (∑ k ∈ Finset.Icc 1 (η xN), (1 / (k : ℝ)) * (μ η * ind (η - k • siteDelta xN))) +
      (∑' k : ℕ, (βB ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (μ η * ind (η + (k + 1) • siteDelta xN))) -
      if η = ζ then μ ζ * ((∑' k : ℕ, βA ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) +
        (∑ x : Fin N, ∑ k ∈ Finset.Icc 1 (ζ x), (2 : ℝ) / (k : ℝ)) +
        (∑' k : ℕ, βB ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) else 0 := by
  intro x₀ xN ind
  rw [discreteGenerator_def, discreteBulkGenerator_def, discreteBoundGenerator_def]
  have hsub_inj : ∀ (β : ℝ) (hβ : |β| < 1) (z : Fin N),
      (∑' k : ℕ, (β ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (ind (η + (k + 1) • siteDelta z) - ind η)) =
      (∑' k : ℕ, (β ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * ind (η + (k + 1) • siteDelta z)) -
      ind η * ∑' k : ℕ, β ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
    intro β hβ z
    have hs1 : Summable fun k : ℕ ↦
        (β ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * ind (η + (k + 1) • siteDelta z) :=
      summable_of_ne_finset_zero (s := Finset.range (ζ z)) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        exact mul_eq_zero_of_right _ (ite_eq_right_iff.mpr fun h ↦ by
          have hx := congr_fun h z
          simp only [add_smul_siteDelta_apply, ↓reduceIte] at hx
          exfalso; omega)
    have hs2 := (summable_pow_succ_div_of_abs_lt_one hβ).mul_right (ind η)
    have heq : (fun k : ℕ ↦ (β ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) *
          (ind (η + (k + 1) • siteDelta z) - ind η)) =
        fun k ↦ (β ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * ind (η + (k + 1) • siteDelta z) -
          (β ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * ind η := by ext k; ring
    rw [heq, hs1.tsum_sub hs2, tsum_mul_right, mul_comm _ (ind η)]
  have hsplit_bulk :
      (∑ x : Fin N, ∑ y : Fin N, if x.val + 1 = y.val ∨ y.val + 1 = x.val then
        ∑ k ∈ Finset.Icc 1 (η x), (1 / (k : ℝ)) *
          (ind (fun i ↦ if i = x then η i - k else if i = y then η i + k else η i) - ind η)
      else 0) =
      (∑ x : Fin N, ∑ y : Fin N, if x.val + 1 = y.val ∨ y.val + 1 = x.val then
        ∑ k ∈ Finset.Icc 1 (η x), (1 / (k : ℝ)) * ind (η - k • siteDelta x + k • siteDelta y)
      else 0) -
      ind η * ∑ x : Fin N, ∑ y : Fin N,
        if x.val + 1 = y.val ∨ y.val + 1 = x.val then
          ∑ k ∈ Finset.Icc 1 (η x), (1 / (k : ℝ))
        else 0 := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with hxy
    · have hne : x ≠ y := by intro h; subst h; omega
      have hterm : (fun k : ℕ ↦ (1 / (k : ℝ)) *
          (ind (fun i ↦ if i = x then η i - k else if i = y then η i + k else η i) - ind η)) =
          fun k : ℕ ↦ (1 / (k : ℝ)) * ind (η - k • siteDelta x + k • siteDelta y) -
            ind η * (1 / (k : ℝ)) := by
        ext k; rw [sub_add_siteDelta_eq η hne k]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    · ring
  have hexit_z : ∀ z : Fin N,
      (∑ k ∈ Finset.Icc 1 (η z), (1 / (k : ℝ)) * (ind (η - k • siteDelta z) - ind η)) =
        (∑ k ∈ Finset.Icc 1 (η z), (1 / (k : ℝ)) * ind (η - k • siteDelta z)) -
        ind η * ∑ k ∈ Finset.Icc 1 (η z), (1 / (k : ℝ)) := fun z ↦ by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hexit_all :
      (∑ x : Fin N, ∑ y : Fin N, if x.val + 1 = y.val ∨ y.val + 1 = x.val then
        ∑ k ∈ Finset.Icc 1 (η x), (1 / (k : ℝ)) else 0) +
        (∑ k ∈ Finset.Icc 1 (η x₀), (1 / (k : ℝ))) +
        (∑ k ∈ Finset.Icc 1 (η xN), (1 / (k : ℝ))) =
      ∑ x : Fin N, ∑ k ∈ Finset.Icc 1 (η x), (2 : ℝ) / (k : ℝ) := by
    have h1 : ∀ z : Fin N,
        (∑ y : Fin N, if z.val + 1 = y.val ∨ y.val + 1 = z.val then
          ∑ k ∈ Finset.Icc 1 (η z), (1 / (k : ℝ)) else 0) =
        (∑ y : Fin N, if z.val + 1 = y.val ∨ y.val + 1 = z.val then (1 : ℝ) else 0) *
          ∑ k ∈ Finset.Icc 1 (η z), (1 / (k : ℝ)) := fun z ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
    have h2 : (∑ k ∈ Finset.Icc 1 (η x₀), (1 / (k : ℝ))) =
        ∑ z : Fin N, (if z = x₀ then (1 : ℝ) else 0) * ∑ k ∈ Finset.Icc 1 (η z), (1 / (k : ℝ)) := by
      simp [Finset.sum_ite_eq']
    have h3 : (∑ k ∈ Finset.Icc 1 (η xN), (1 / (k : ℝ))) =
        ∑ z : Fin N, (if z = xN then (1 : ℝ) else 0) * ∑ k ∈ Finset.Icc 1 (η z), (1 / (k : ℝ)) := by
      simp [Finset.sum_ite_eq']
    simp_rw [h1]; rw [h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hc := exit_count_eq_two hN z
    have hmul : ((if z = x₀ then (1 : ℝ) else 0) + (if z = xN then 1 else 0) +
        ∑ y : Fin N, if z.val + 1 = y.val ∨ y.val + 1 = z.val then (1 : ℝ) else 0) *
        ∑ k ∈ Finset.Icc 1 (η z), (1 / (k : ℝ)) =
        ∑ k ∈ Finset.Icc 1 (η z), (2 : ℝ) / (k : ℝ) := by
      rw [hc, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  change μ η * (
      (∑ x : Fin N, ∑ y : Fin N, if x.val + 1 = y.val ∨ y.val + 1 = x.val then
        ∑ k ∈ Finset.Icc 1 (η x), (1 / (k : ℝ)) *
          (ind (fun i ↦ if i = x then η i - k else if i = y then η i + k else η i) - ind η)
      else 0) +
      ((∑ k ∈ Finset.Icc 1 (η x₀), (1 / (k : ℝ)) * (ind (η - k • siteDelta x₀) - ind η)) +
      (∑' k : ℕ, (βA ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (ind (η + (k + 1) • siteDelta x₀) - ind η)) +
      (∑ k ∈ Finset.Icc 1 (η xN), (1 / (k : ℝ)) * (ind (η - k • siteDelta xN) - ind η)) +
      (∑' k : ℕ,
        (βB ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (ind (η + (k + 1) • siteDelta xN) - ind η)))) = _
  rw [hsplit_bulk, hexit_z x₀, hexit_z xN, hsub_inj βA hβA x₀, hsub_inj βB hβB xN]
  have hmul_b : μ η * (∑ x : Fin N, ∑ y : Fin N, if x.val + 1 = y.val ∨ y.val + 1 = x.val then
      ∑ k ∈ Finset.Icc 1 (η x), (1 / (k : ℝ)) * ind (η - k • siteDelta x + k • siteDelta y)
      else 0) =
      ∑ x : Fin N, ∑ y : Fin N, if x.val + 1 = y.val ∨ y.val + 1 = x.val then
        ∑ k ∈ Finset.Icc 1 (η x),
          (1 / (k : ℝ)) * (μ η * ind (η - k • siteDelta x + k • siteDelta y))
      else 0 := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs
    · simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    · ring
  have hmul_e : ∀ z : Fin N,
      μ η * ∑ k ∈ Finset.Icc 1 (η z), (1 / (k : ℝ)) * ind (η - k • siteDelta z) =
      ∑ k ∈ Finset.Icc 1 (η z), (1 / (k : ℝ)) * (μ η * ind (η - k • siteDelta z)) := fun z ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hmul_i : ∀ (β : ℝ) (z : Fin N),
      μ η * ∑' k : ℕ, (β ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * ind (η + (k + 1) • siteDelta z) =
      ∑' k : ℕ, (β ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (μ η * ind (η + (k + 1) • siteDelta z)) :=
    fun β z ↦ by rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by ring
  have hneg_ite :
      μ η * (ind η * ((∑' k : ℕ, βA ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) +
        (∑ x : Fin N, ∑ k ∈ Finset.Icc 1 (η x), (2 : ℝ) / (k : ℝ)) +
        (∑' k : ℕ, βB ^ (k + 1) / ((k + 1 : ℕ) : ℝ)))) =
      if η = ζ then μ ζ * ((∑' k : ℕ, βA ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) +
        (∑ x : Fin N, ∑ k ∈ Finset.Icc 1 (ζ x), (2 : ℝ) / (k : ℝ)) +
        (∑' k : ℕ, βB ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) else 0 := by
    by_cases hη : η = ζ
    · subst hη; simp [ind]
    · simp [ind, hη]
  rw [← hexit_all] at hneg_ite
  rw [mul_add, mul_add, mul_add, mul_add, mul_sub, mul_sub, mul_sub, mul_sub, mul_sub,
    hmul_b, hmul_e x₀, hmul_e xN, hmul_i βA x₀, hmul_i βB xN]
  linear_combination -hneg_ite

private lemma sum_adjacent_filter_eq {N : ℕ} (F : Fin N → Fin N → ℝ) :
    (∑ x : Fin N, if hx : x.val + 1 < N then F x ⟨x.val + 1, hx⟩ else 0) =
      ∑ x : Fin (N - 1), F ⟨x.val, by omega⟩ ⟨x.val + 1, by omega⟩ := by
  have hfilt : (∑ x : Fin N, if hx : x.val + 1 < N then F x ⟨x.val + 1, hx⟩ else 0) =
      ∑ x ∈ (Finset.univ : Finset (Fin N)).filter (fun x ↦ x.val + 1 < N),
        if hx : x.val + 1 < N then F x ⟨x.val + 1, hx⟩ else 0 := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦ ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact dite_eq_right fun h ↦ absurd h hx
  rw [hfilt]
  refine Finset.sum_bij'
    (fun a ha ↦ ⟨a.val, by have := (Finset.mem_filter.mp ha).2; omega⟩)
    (fun b _ ↦ ⟨b.val, by have := b.isLt; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := b.isLt; omega⟩)
    (fun a _ ↦ by ext; rfl)
    (fun b _ ↦ by ext; rfl)
    (fun a ha ↦ by
      have hlt : a.val + 1 < N := (Finset.mem_filter.mp ha).2
      simp only [hlt, ↓reduceDIte])

private lemma hasSum_bulk_right_ind {N : ℕ} (μ : (Fin N → ℕ) → ℝ) (ζ : Fin N → ℕ) :
    let ind : (Fin N → ℕ) → ℝ := fun η ↦ if η = ζ then 1 else 0
    HasSum (fun η : Fin N → ℕ ↦ ∑ x : Fin N, ∑ y : Fin N,
        if x.val + 1 = y.val then
          ∑ k ∈ Finset.Icc 1 (η x), (1 / (k : ℝ)) *
            (μ η * ind (η - k • siteDelta x + k • siteDelta y)) else 0)
      (∑ x : Fin (N - 1), ∑ k ∈ Finset.Icc 1 (ζ ⟨x.val + 1, by omega⟩),
        μ (ζ + k • siteDelta ⟨x.val, by omega⟩ - k • siteDelta ⟨x.val + 1, by omega⟩) *
          (1 / (k : ℝ))) := by
  intro ind
  have hsum :
      HasSum (fun η : Fin N → ℕ ↦ ∑ x : Fin (N - 1),
          ∑ k ∈ Finset.Icc 1 (η ⟨x.val, by omega⟩), (1 / (k : ℝ)) *
            (μ η * ind (η - k • siteDelta ⟨x.val, by omega⟩ +
              k • siteDelta ⟨x.val + 1, by omega⟩)))
        (∑ x : Fin (N - 1), ∑ k ∈ Finset.Icc 1 (ζ ⟨x.val + 1, by omega⟩),
          μ (ζ + k • siteDelta ⟨x.val, by omega⟩ - k • siteDelta ⟨x.val + 1, by omega⟩) *
            (1 / (k : ℝ))) :=
    hasSum_sum fun (x : Fin (N - 1)) _ ↦
      hasSum_hop_ind μ (by intro h; have := congr_arg Fin.val h; dsimp at this; omega) ζ
  refine hsum.congr_fun fun η ↦ ?_
  have hrow : ∀ x : Fin N,
      (∑ y : Fin N, if x.val + 1 = y.val then ∑ k ∈ Finset.Icc 1 (η x),
        (1 / (k : ℝ)) * (μ η * ind (η - k • siteDelta x + k • siteDelta y)) else 0) =
      if hx : x.val + 1 < N then ∑ k ∈ Finset.Icc 1 (η x), (1 / (k : ℝ)) *
        (μ η * ind (η - k • siteDelta x + k • siteDelta ⟨x.val + 1, hx⟩)) else 0 := fun x ↦ by
    split_ifs with hx
    · rw [Finset.sum_eq_single ⟨x.val + 1, hx⟩]
      · simp
      · intro y _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hne
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  simp_rw [hrow]
  exact sum_adjacent_filter_eq fun x y ↦ ∑ k ∈ Finset.Icc 1 (η x), (1 / (k : ℝ)) *
    (μ η * ind (η - k • siteDelta x + k • siteDelta y))

private lemma hasSum_bulk_left_ind {N : ℕ} (μ : (Fin N → ℕ) → ℝ) (ζ : Fin N → ℕ) :
    let ind : (Fin N → ℕ) → ℝ := fun η ↦ if η = ζ then 1 else 0
    HasSum (fun η : Fin N → ℕ ↦ ∑ x : Fin N, ∑ y : Fin N,
        if y.val + 1 = x.val then
          ∑ k ∈ Finset.Icc 1 (η x), (1 / (k : ℝ)) *
            (μ η * ind (η - k • siteDelta x + k • siteDelta y)) else 0)
      (∑ x : Fin (N - 1), ∑ k ∈ Finset.Icc 1 (ζ ⟨x.val, by omega⟩),
        μ (ζ + k • siteDelta ⟨x.val + 1, by omega⟩ - k • siteDelta ⟨x.val, by omega⟩) *
          (1 / (k : ℝ))) := by
  intro ind
  have hsum :
      HasSum (fun η : Fin N → ℕ ↦ ∑ x : Fin (N - 1),
          ∑ k ∈ Finset.Icc 1 (η ⟨x.val + 1, by omega⟩), (1 / (k : ℝ)) *
            (μ η * ind (η - k • siteDelta ⟨x.val + 1, by omega⟩ +
              k • siteDelta ⟨x.val, by omega⟩)))
        (∑ x : Fin (N - 1), ∑ k ∈ Finset.Icc 1 (ζ ⟨x.val, by omega⟩),
          μ (ζ + k • siteDelta ⟨x.val + 1, by omega⟩ - k • siteDelta ⟨x.val, by omega⟩) *
            (1 / (k : ℝ))) :=
    hasSum_sum fun (x : Fin (N - 1)) _ ↦
      hasSum_hop_ind μ (by intro h; have := congr_arg Fin.val h; dsimp at this; omega) ζ
  refine hsum.congr_fun fun η ↦ ?_
  rw [Finset.sum_comm]
  have hrow : ∀ y : Fin N,
      (∑ x : Fin N, if y.val + 1 = x.val then ∑ k ∈ Finset.Icc 1 (η x),
        (1 / (k : ℝ)) * (μ η * ind (η - k • siteDelta x + k • siteDelta y)) else 0) =
      if hy : y.val + 1 < N then ∑ k ∈ Finset.Icc 1 (η ⟨y.val + 1, hy⟩), (1 / (k : ℝ)) *
        (μ η * ind (η - k • siteDelta ⟨y.val + 1, hy⟩ + k • siteDelta y)) else 0 := fun y ↦ by
    split_ifs with hy
    · rw [Finset.sum_eq_single ⟨y.val + 1, hy⟩]
      · simp
      · intro x _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hne
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  simp_rw [hrow]
  exact sum_adjacent_filter_eq fun y x ↦ ∑ k ∈ Finset.Icc 1 (η x), (1 / (k : ℝ)) *
    (μ η * ind (η - k • siteDelta x + k • siteDelta y))

private lemma hasSum_mul_discreteGenerator_ind {N : ℕ} (hN : 0 < N) {βA βB : ℝ}
    (hβA : |βA| < 1) (hβB : |βB| < 1) {μ : (Fin N → ℕ) → ℝ}
    (hμ : Summable fun η ↦ |μ η|) (ζ : Fin N → ℕ) :
    let x₀ : Fin N := ⟨0, hN⟩
    let xN : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
    let ind : (Fin N → ℕ) → ℝ := fun η ↦ if η = ζ then 1 else 0
    HasSum (fun η : Fin N → ℕ ↦ μ η * discreteGenerator N hN βA βB ind η) (
      ((∑ k ∈ Finset.Icc 1 (ζ x₀), μ (ζ - k • siteDelta x₀) * (βA ^ k / (k : ℝ))) +
      (∑' k : ℕ, μ (ζ + (k + 1) • siteDelta x₀) * (1 / ((k + 1 : ℕ) : ℝ))) +
      (∑ x : Fin (N - 1), ∑ k ∈ Finset.Icc 1 (ζ ⟨x.val + 1, by omega⟩),
        μ (ζ + k • siteDelta ⟨x.val, by omega⟩ - k • siteDelta ⟨x.val + 1, by omega⟩) *
          (1 / (k : ℝ))) +
      (∑ x : Fin (N - 1), ∑ k ∈ Finset.Icc 1 (ζ ⟨x.val, by omega⟩),
        μ (ζ + k • siteDelta ⟨x.val + 1, by omega⟩ - k • siteDelta ⟨x.val, by omega⟩) *
          (1 / (k : ℝ))) +
      (∑ k ∈ Finset.Icc 1 (ζ xN), μ (ζ - k • siteDelta xN) * (βB ^ k / (k : ℝ))) +
      (∑' k : ℕ, μ (ζ + (k + 1) • siteDelta xN) * (1 / ((k + 1 : ℕ) : ℝ)))) -
      μ ζ * ((∑' k : ℕ, βA ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) +
        (∑ x : Fin N, ∑ k ∈ Finset.Icc 1 (ζ x), (2 : ℝ) / (k : ℝ)) +
        (∑' k : ℕ, βB ^ (k + 1) / ((k + 1 : ℕ) : ℝ)))) := by
  intro x₀ xN ind
  have hs_bulk : HasSum (fun η : Fin N → ℕ ↦ ∑ x : Fin N, ∑ y : Fin N,
        if x.val + 1 = y.val ∨ y.val + 1 = x.val then
          ∑ k ∈ Finset.Icc 1 (η x), (1 / (k : ℝ)) *
            (μ η * ind (η - k • siteDelta x + k • siteDelta y)) else 0)
      ((∑ x : Fin (N - 1), ∑ k ∈ Finset.Icc 1 (ζ ⟨x.val + 1, by omega⟩),
        μ (ζ + k • siteDelta ⟨x.val, by omega⟩ - k • siteDelta ⟨x.val + 1, by omega⟩) *
          (1 / (k : ℝ))) +
      (∑ x : Fin (N - 1), ∑ k ∈ Finset.Icc 1 (ζ ⟨x.val, by omega⟩),
        μ (ζ + k • siteDelta ⟨x.val + 1, by omega⟩ - k • siteDelta ⟨x.val, by omega⟩) *
          (1 / (k : ℝ)))) := by
    refine ((hasSum_bulk_right_ind μ ζ).add (hasSum_bulk_left_ind μ ζ)).congr_fun fun η ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [ind]
    by_cases h1 : x.val + 1 = y.val <;> by_cases h2 : y.val + 1 = x.val
    · omega
    · simp only [h1, h2, true_or, ↓reduceIte, add_zero]
    · simp only [h1, h2, or_true, ↓reduceIte, zero_add]
    · simp only [h1, h2, or_self, ↓reduceIte, add_zero]
  have hs_all := ((((hs_bulk.add (hasSum_exit_ind hμ x₀ ζ)).add
    (hasSum_create_ind μ βA x₀ ζ)).add (hasSum_exit_ind hμ xN ζ)).add
    (hasSum_create_ind μ βB xN ζ)).sub (hasSum_ite_eq ζ
      (μ ζ * ((∑' k : ℕ, βA ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) +
        (∑ x : Fin N, ∑ k ∈ Finset.Icc 1 (ζ x), (2 : ℝ) / (k : ℝ)) +
        (∑' k : ℕ, βB ^ (k + 1) / ((k + 1 : ℕ) : ℝ)))))
  have hrhs_eq :
      (((∑ x : Fin (N - 1), ∑ k ∈ Finset.Icc 1 (ζ ⟨x.val + 1, by omega⟩),
          μ (ζ + k • siteDelta ⟨x.val, by omega⟩ - k • siteDelta ⟨x.val + 1, by omega⟩) *
            (1 / (k : ℝ))) +
        (∑ x : Fin (N - 1), ∑ k ∈ Finset.Icc 1 (ζ ⟨x.val, by omega⟩),
          μ (ζ + k • siteDelta ⟨x.val + 1, by omega⟩ - k • siteDelta ⟨x.val, by omega⟩) *
            (1 / (k : ℝ)))) +
        (∑' k : ℕ, μ (ζ + (k + 1) • siteDelta x₀) * (1 / ((k + 1 : ℕ) : ℝ))) +
        (∑ k ∈ Finset.Icc 1 (ζ x₀), μ (ζ - k • siteDelta x₀) * (βA ^ k / (k : ℝ))) +
        (∑' k : ℕ, μ (ζ + (k + 1) • siteDelta xN) * (1 / ((k + 1 : ℕ) : ℝ))) +
        (∑ k ∈ Finset.Icc 1 (ζ xN), μ (ζ - k • siteDelta xN) * (βB ^ k / (k : ℝ)))) -
        μ ζ * ((∑' k : ℕ, βA ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) +
          (∑ x : Fin N, ∑ k ∈ Finset.Icc 1 (ζ x), (2 : ℝ) / (k : ℝ)) +
          (∑' k : ℕ, βB ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) =
      ((∑ k ∈ Finset.Icc 1 (ζ x₀), μ (ζ - k • siteDelta x₀) * (βA ^ k / (k : ℝ))) +
        (∑' k : ℕ, μ (ζ + (k + 1) • siteDelta x₀) * (1 / ((k + 1 : ℕ) : ℝ))) +
        (∑ x : Fin (N - 1), ∑ k ∈ Finset.Icc 1 (ζ ⟨x.val + 1, by omega⟩),
          μ (ζ + k • siteDelta ⟨x.val, by omega⟩ - k • siteDelta ⟨x.val + 1, by omega⟩) *
            (1 / (k : ℝ))) +
        (∑ x : Fin (N - 1), ∑ k ∈ Finset.Icc 1 (ζ ⟨x.val, by omega⟩),
          μ (ζ + k • siteDelta ⟨x.val + 1, by omega⟩ - k • siteDelta ⟨x.val, by omega⟩) *
            (1 / (k : ℝ))) +
        (∑ k ∈ Finset.Icc 1 (ζ xN), μ (ζ - k • siteDelta xN) * (βB ^ k / (k : ℝ))) +
        (∑' k : ℕ, μ (ζ + (k + 1) • siteDelta xN) * (1 / ((k + 1 : ℕ) : ℝ)))) -
        μ ζ * ((∑' k : ℕ, βA ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) +
          (∑ x : Fin N, ∑ k ∈ Finset.Icc 1 (ζ x), (2 : ℝ) / (k : ℝ)) +
          (∑' k : ℕ, βB ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) := by ring
  rw [hrhs_eq] at hs_all
  refine hs_all.congr_fun fun η ↦ ?_
  dsimp only [ind]
  exact decomp_mul_discreteGenerator_ind hN hβA hβB μ ζ η

private lemma discreteGenerator_linear_finset {N : ℕ} (hN : 0 < N) {βA βB : ℝ}
    (hβA : |βA| < 1) (hβB : |βB| < 1) (S : Finset (Fin N → ℕ)) (f : (Fin N → ℕ) → ℝ)
    (hf : ∀ η ∉ S, f η = 0) (η : Fin N → ℕ) :
    discreteGenerator N hN βA βB f η =
      ∑ ζ ∈ S, f ζ * discreteGenerator N hN βA βB (fun ξ ↦ if ξ = ζ then 1 else 0) η := by
  let x₀ : Fin N := ⟨0, hN⟩
  let xN : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  have hf_eq : ∀ ξ : Fin N → ℕ, f ξ = ∑ ζ ∈ S, f ζ * (if ξ = ζ then 1 else 0) := fun ξ ↦ by
    by_cases hξ : ξ ∈ S
    · rw [Finset.sum_eq_single ξ]
      · simp
      · intro ζ _ hne; simp [hne.symm]
      · intro hnot; exact absurd hξ hnot
    · rw [hf ξ hξ, Finset.sum_eq_zero]
      intro ζ hζ; simp [show ξ ≠ ζ from fun h ↦ hξ (h ▸ hζ)]
  have hlin_inj : ∀ (β : ℝ) (hβ : |β| < 1) (z : Fin N),
      (∑' k : ℕ, (β ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (f (η + (k + 1) • siteDelta z) - f η)) =
      ∑ ζ ∈ S, f ζ * ∑' k : ℕ, (β ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) *
        ((if η + (k + 1) • siteDelta z = ζ then (1 : ℝ) else 0) - if η = ζ then 1 else 0) := by
    intro β hβ z
    have hbd : ∀ ζ : Fin N → ℕ, ∃ C, ∀ ξ : Fin N → ℕ, |if ξ = ζ then (1 : ℝ) else 0| ≤ C :=
      fun _ ↦ ⟨1, fun _ ↦ by split_ifs <;> norm_num⟩
    have hs_ζ : ∀ ζ ∈ S, Summable fun k : ℕ ↦ f ζ * ((β ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) *
        ((if η + (k + 1) • siteDelta z = ζ then (1 : ℝ) else 0) - if η = ζ then 1 else 0)) :=
      fun ζ _ ↦ (summable_bound_inject hβ (hbd ζ) z η).mul_left (f ζ)
    have hswap : (∑ ζ ∈ S, f ζ * ∑' k : ℕ, (β ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) *
          ((if η + (k + 1) • siteDelta z = ζ then (1 : ℝ) else 0) - if η = ζ then 1 else 0)) =
        ∑' k : ℕ, ∑ ζ ∈ S, f ζ * ((β ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) *
          ((if η + (k + 1) • siteDelta z = ζ then (1 : ℝ) else 0) - if η = ζ then 1 else 0)) := by
      simp_rw [← tsum_mul_left]
      exact (Summable.tsum_finsetSum hs_ζ).symm
    rw [hswap]
    refine tsum_congr fun k ↦ ?_
    rw [hf_eq (η + (k + 1) • siteDelta z), hf_eq η, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ζ _ ↦ by ring
  simp_rw [discreteGenerator_def, discreteBulkGenerator_def, discreteBoundGenerator_def]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have h1 :
      (∑ x : Fin N, ∑ y : Fin N, if x.val + 1 = y.val ∨ y.val + 1 = x.val then
        ∑ k ∈ Finset.Icc 1 (η x), (1 / (k : ℝ)) *
          (f (fun i ↦ if i = x then η i - k else if i = y then η i + k else η i) - f η) else 0) =
      ∑ ζ ∈ S, ∑ x : Fin N, ∑ y : Fin N, f ζ *
        if x.val + 1 = y.val ∨ y.val + 1 = x.val then
          ∑ k ∈ Finset.Icc 1 (η x), (1 / (k : ℝ)) *
            ((if (fun i ↦ if i = x then η i - k else if i = y then η i + k else η i) = ζ
              then (1 : ℝ) else 0) - if η = ζ then 1 else 0) else 0 := by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with hxy
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hf_eq, hf_eq η, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ζ _ ↦ by ring
    · simp
  have h2 : ∀ z : Fin N,
      (∑ k ∈ Finset.Icc 1 (η z), (1 / (k : ℝ)) * (f (η - k • siteDelta z) - f η)) =
      ∑ ζ ∈ S, ∑ k ∈ Finset.Icc 1 (η z), f ζ *
        ((1 / (k : ℝ)) * ((if η - k • siteDelta z = ζ then (1 : ℝ) else 0) -
          if η = ζ then 1 else 0)) := fun z ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hf_eq, hf_eq η, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ζ _ ↦ by ring
  rw [h1, h2 x₀, h2 xN, hlin_inj βA hβA x₀, hlin_inj βB hβB xN]
  have hbulk_sum :
      (∑ ζ ∈ S, ∑ x : Fin N, ∑ y : Fin N, f ζ *
        if x.val + 1 = y.val ∨ y.val + 1 = x.val then
          ∑ k ∈ Finset.Icc 1 (η x), (1 / (k : ℝ)) *
            ((if (fun i ↦ if i = x then η i - k else if i = y then η i + k else η i) = ζ
              then (1 : ℝ) else 0) - if η = ζ then 1 else 0) else 0) =
      ∑ ζ ∈ S, f ζ * ∑ x : Fin N, ∑ y : Fin N,
        if x.val + 1 = y.val ∨ y.val + 1 = x.val then
          ∑ k ∈ Finset.Icc 1 (η x), (1 / (k : ℝ)) *
            ((if (fun i ↦ if i = x then η i - k else if i = y then η i + k else η i) = ζ
              then (1 : ℝ) else 0) - if η = ζ then 1 else 0) else 0 := by
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    simp_rw [← Finset.mul_sum]
  have h2_sum : ∀ z : Fin N,
      (∑ ζ ∈ S, ∑ k ∈ Finset.Icc 1 (η z), f ζ *
        ((1 / (k : ℝ)) * ((if η - k • siteDelta z = ζ then (1 : ℝ) else 0) -
          if η = ζ then 1 else 0))) =
      ∑ ζ ∈ S, f ζ * ∑ k ∈ Finset.Icc 1 (η z),
        (1 / (k : ℝ)) * ((if η - k • siteDelta z = ζ then (1 : ℝ) else 0) -
          if η = ζ then 1 else 0) := fun z ↦
    Finset.sum_congr rfl fun ζ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hbulk_sum, h2_sum x₀, h2_sum xN]

/-- Generator-expectation invariance (adjoint characterization): if `μ` is absolutely summable
and satisfies `IsDiscreteStationary N hN βA βB μ`, then `∑' η, μ η * discreteGenerator ... f η = 0`
for every finitely supported function `f`. -/
theorem tsum_mul_discreteGenerator_eq_zero {N : ℕ} (hN : 0 < N) {βA βB : ℝ}
    (hβA : |βA| < 1) (hβB : |βB| < 1) {μ : (Fin N → ℕ) → ℝ}
    (hμ : Summable fun η ↦ |μ η|) (hstat : IsDiscreteStationary N hN βA βB μ)
    {f : (Fin N → ℕ) → ℝ} (hf : (Function.support f).Finite) :
    ∑' η : Fin N → ℕ, μ η * discreteGenerator N hN βA βB f η = 0 := by
  let S : Finset (Fin N → ℕ) := hf.toFinset
  have hS : ∀ η ∉ S, f η = 0 := fun η h ↦ by
    by_contra hne
    exact h (hf.mem_toFinset.mpr hne)
  have hlin : (fun η : Fin N → ℕ ↦ μ η * discreteGenerator N hN βA βB f η) =
      fun η ↦ ∑ ζ ∈ S, f ζ * (μ η * discreteGenerator N hN βA βB
        (fun ξ ↦ if ξ = ζ then 1 else 0) η) := by
    ext η
    rw [discreteGenerator_linear_finset hN hβA hβB S f hS η, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ζ _ ↦ by ring
  have hzero : ∀ ζ ∈ S,
      HasSum (fun η : Fin N → ℕ ↦ f ζ * (μ η * discreteGenerator N hN βA βB
        (fun ξ ↦ if ξ = ζ then 1 else 0) η)) 0 := by
    intro ζ _
    have h1 := (hasSum_mul_discreteGenerator_ind hN hβA hβB hμ ζ).mul_left (f ζ)
    have hst := hstat ζ
    rwa [sub_eq_zero.mpr hst.symm, mul_zero] at h1
  rw [hlin]
  exact (hasSum_sum hzero).tsum_eq.trans Finset.sum_const_zero

/-- Converse adjoint characterization: if `∑' η, μ η * discreteGenerator ... f η = 0` for all
finitely supported `f`, then `μ` satisfies `IsDiscreteStationary`. -/
theorem isDiscreteStationary_of_tsum_mul_discreteGenerator_eq_zero {N : ℕ} (hN : 0 < N)
    {βA βB : ℝ} (hβA : |βA| < 1) (hβB : |βB| < 1) {μ : (Fin N → ℕ) → ℝ}
    (hμ : Summable fun η ↦ |μ η|)
    (hadj : ∀ f : (Fin N → ℕ) → ℝ, (Function.support f).Finite →
      ∑' η : Fin N → ℕ, μ η * discreteGenerator N hN βA βB f η = 0) :
    IsDiscreteStationary N hN βA βB μ := by
  intro ζ
  let ind : (Fin N → ℕ) → ℝ := fun η ↦ if η = ζ then 1 else 0
  have hfin : (Function.support ind).Finite :=
    (Set.finite_singleton ζ).subset fun η hη ↦ by
      by_contra h
      exact hη (by simp [ind, show η ≠ ζ from h])
  have hzero := hadj ind hfin
  rw [(hasSum_mul_discreteGenerator_ind hN hβA hβB hμ ζ).tsum_eq] at hzero
  linarith

/-! ## Section 2: Geometric Weights, Reservoir Densities, and Invariant Measure -/

/-- Effective reservoir mean density $\rho(\beta) = \beta / (1 - \beta)$ associated to boundary
parameter $\beta \in (0, 1)$. -/
def reservoirDensity (β : ℝ) : ℝ :=
  β / (1 - β)

/-- Definitional characterization of `reservoirDensity`. -/
@[simp]
theorem reservoirDensity_apply (β : ℝ) : reservoirDensity β = β / (1 - β) := by
  rw [reservoirDensity]

/-- Positivity of `reservoirDensity β` for `0 < β < 1`. -/
theorem reservoirDensity_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) : 0 < reservoirDensity β :=
  div_pos hβ0 (sub_pos.mpr hβ1)

/-- Strict monotonicity of `reservoirDensity` on `(-∞, 1)`. -/
theorem reservoirDensity_lt_of_lt {βA βB : ℝ} (hβAB : βA < βB) (hβB : βB < 1) :
    reservoirDensity βA < reservoirDensity βB := by
  have h1A : 0 < 1 - βA := sub_pos.mpr (hβAB.trans hβB)
  have h1B : 0 < 1 - βB := sub_pos.mpr hβB
  rw [reservoirDensity_apply, reservoirDensity_apply, div_lt_div_iff₀ h1A h1B]
  nlinarith

/-- Inverse relation `reservoirDensity β / (1 + reservoirDensity β) = β` for `β < 1`. -/
theorem reservoirDensity_div_one_add {β : ℝ} (hβ : β < 1) :
    reservoirDensity β / (1 + reservoirDensity β) = β := by
  have h1 : 1 - β ≠ 0 := (sub_pos.mpr hβ).ne'
  rw [reservoirDensity_apply]
  field_simp [h1]
  ring

/-- Normalization identity `1 / (1 + reservoirDensity β) = 1 - β` for `β < 1`. -/
theorem one_div_one_add_reservoirDensity {β : ℝ} (hβ : β < 1) :
    1 / (1 + reservoirDensity β) = 1 - β := by
  have h1 : 1 - β ≠ 0 := (sub_pos.mpr hβ).ne'
  rw [reservoirDensity_apply]
  field_simp [h1]
  ring

/-- Geometric weight $\mathcal{G}_m(k) = \frac{1}{1+m}\left(\frac{m}{1+m}\right)^k$ of mean $m$
at $k \in \mathbb{N}$. -/
def geometricMeanWeight (m : ℝ) (k : ℕ) : ℝ :=
  (1 / (1 + m)) * (m / (1 + m)) ^ k

/-- Definitional characterization of `geometricMeanWeight`. -/
theorem geometricMeanWeight_def (m : ℝ) (k : ℕ) :
    geometricMeanWeight m k = (1 / (1 + m)) * (m / (1 + m)) ^ k := by
  rw [geometricMeanWeight]

@[simp]
theorem geometricMeanWeight_apply (m : ℝ) (k : ℕ) :
    geometricMeanWeight m k = (1 / (1 + m)) * (m / (1 + m)) ^ k := by
  rw [geometricMeanWeight_def]

/-- Nonnegativity of `geometricMeanWeight m k` for `0 ≤ m`. -/
theorem geometricMeanWeight_nonneg {m : ℝ} (hm : 0 ≤ m) (k : ℕ) :
    0 ≤ geometricMeanWeight m k := by
  rw [geometricMeanWeight_def]
  positivity

/-- Uniform geometric domination bound `geometricMeanWeight m k ≤ (ρB / (1 + ρB)) ^ k`. -/
theorem geometricMeanWeight_le_pow {m ρB : ℝ} (hm0 : 0 ≤ m) (hmB : m ≤ ρB) (k : ℕ) :
    geometricMeanWeight m k ≤ (ρB / (1 + ρB)) ^ k := by
  have h1m : 0 < 1 + m := by positivity
  have h1B : 0 < 1 + ρB := by linarith
  have h1 : 1 / (1 + m) ≤ 1 := div_le_one_of_le₀ (by linarith) h1m.le
  have hratio : m / (1 + m) ≤ ρB / (1 + ρB) := by
    rw [div_le_div_iff₀ h1m h1B]
    nlinarith
  have hpow : (m / (1 + m)) ^ k ≤ (ρB / (1 + ρB)) ^ k :=
    pow_le_pow_left₀ (by positivity) hratio k
  calc
    geometricMeanWeight m k = (1 / (1 + m)) * (m / (1 + m)) ^ k := geometricMeanWeight_def m k
    _ ≤ 1 * (ρB / (1 + ρB)) ^ k :=
      mul_le_mul h1 hpow (by positivity) zero_le_one
    _ = (ρB / (1 + ρB)) ^ k := one_mul _

/-- Continuity of `m ↦ geometricMeanWeight m k` on `[0, ∞)`. -/
theorem continuousOn_geometricMeanWeight (k : ℕ) :
    ContinuousOn (fun m : ℝ ↦ geometricMeanWeight m k) (Set.Ici 0) := by
  have hne : ∀ m ∈ Set.Ici (0 : ℝ), (1 + m) ≠ 0 := fun m hm ↦ by linarith [Set.mem_Ici.mp hm]
  exact ((continuousOn_const.div (continuousOn_const.add continuousOn_id) hne).mul
    (((continuousOn_id.div (continuousOn_const.add continuousOn_id) hne)).pow k))

/-- Link between `geometricMeanWeight m k` and Mathlib's `ProbabilityTheory.geometricMeasure`. -/
theorem geometricMeanWeight_eq_geometricMeasure_real {m : ℝ} (hm : 0 ≤ m) (k : ℕ) :
    geometricMeanWeight m k =
      (ProbabilityTheory.geometricMeasure
        ⟨1 / (1 + m), ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩).real
        {k} := by
  let p : unitInterval :=
    ⟨1 / (1 + m), ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩
  have hp : p ≠ 0 := fun h ↦ absurd (congr_arg Subtype.val h) (by dsimp [p]; positivity)
  rw [ProbabilityTheory.geometricMeasure_real_singleton hp k]
  have h1m : 1 + m ≠ 0 := by linarith
  have hsub : 1 - (p : ℝ) = m / (1 + m) := by
    change 1 - 1 / (1 + m) = m / (1 + m)
    field_simp [h1m]
    ring
  rw [hsub, geometricMeanWeight_def]
  change (1 / (1 + m)) * (m / (1 + m)) ^ k = (m / (1 + m)) ^ k * (1 / (1 + m))
  ring

/-- `HasSum` normalization `∑ k, geometricMeanWeight m k = 1` for `0 ≤ m`. -/
theorem hasSum_geometricMeanWeight {m : ℝ} (hm : 0 ≤ m) :
    HasSum (geometricMeanWeight m) 1 := by
  let p : unitInterval :=
    ⟨1 / (1 + m), ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩
  have hp : p ≠ 0 := fun h ↦ absurd (congr_arg Subtype.val h) (by dsimp [p]; positivity)
  have hs := ProbabilityTheory.hasSum_one_geometricMeasure hp
  refine hs.congr_fun fun k ↦ ?_
  have h1m : 1 + m ≠ 0 := by linarith
  have hsub : 1 - (p : ℝ) = m / (1 + m) := by
    change 1 - 1 / (1 + m) = m / (1 + m)
    field_simp [h1m]
    ring
  rw [hsub, geometricMeanWeight_def]
  change (1 / (1 + m)) * (m / (1 + m)) ^ k = (m / (1 + m)) ^ k * (1 / (1 + m))
  ring

/-- Sum normalization `∑' k, geometricMeanWeight m k = 1` for `0 ≤ m`. -/
theorem tsum_geometricMeanWeight {m : ℝ} (hm : 0 ≤ m) :
    ∑' k : ℕ, geometricMeanWeight m k = 1 :=
  (hasSum_geometricMeanWeight hm).tsum_eq

/-- Inhomogeneous product geometric weight $\mathcal{G}_{\underline m}(\eta) =
\prod_{x=1}^N \mathcal{G}_{m_x}(\eta_x)$. -/
def prodGeometricWeight {N : ℕ} (m : Fin N → ℝ) (η : Fin N → ℕ) : ℝ :=
  ∏ x : Fin N, geometricMeanWeight (m x) (η x)

/-- Definitional characterization of `prodGeometricWeight`. -/
theorem prodGeometricWeight_def {N : ℕ} (m : Fin N → ℝ) (η : Fin N → ℕ) :
    prodGeometricWeight m η = ∏ x : Fin N, geometricMeanWeight (m x) (η x) := by
  rw [prodGeometricWeight]

@[simp]
theorem prodGeometricWeight_apply {N : ℕ} (m : Fin N → ℝ) (η : Fin N → ℕ) :
    prodGeometricWeight m η = ∏ x : Fin N, geometricMeanWeight (m x) (η x) := by
  rw [prodGeometricWeight_def]

/-- Nonnegativity of `prodGeometricWeight m η` when `∀ x, 0 ≤ m x`. -/
theorem prodGeometricWeight_nonneg {N : ℕ} {m : Fin N → ℝ} (hm : ∀ x, 0 ≤ m x) (η : Fin N → ℕ) :
    0 ≤ prodGeometricWeight m η :=
  Finset.prod_nonneg fun x _ ↦ geometricMeanWeight_nonneg (hm x) (η x)

/-- Product geometric domination bound for `0 ≤ m x ≤ ρB`. -/
theorem prodGeometricWeight_le_prod_pow {N : ℕ} {m : Fin N → ℝ} {ρB : ℝ}
    (hm0 : ∀ x, 0 ≤ m x) (hmB : ∀ x, m x ≤ ρB) (η : Fin N → ℕ) :
    prodGeometricWeight m η ≤ ∏ x : Fin N, (ρB / (1 + ρB)) ^ η x :=
  Finset.prod_le_prod₀ (fun x _ ↦ geometricMeanWeight_nonneg (hm0 x) (η x))
    fun x _ ↦ geometricMeanWeight_le_pow (hm0 x) (hmB x) (η x)

/-- Continuity of `m ↦ prodGeometricWeight m η` on `[0, ∞)^N`. -/
theorem continuousOn_prodGeometricWeight {N : ℕ} (η : Fin N → ℕ) :
    ContinuousOn (fun m : Fin N → ℝ ↦ prodGeometricWeight m η)
      (Set.pi Set.univ fun _ : Fin N ↦ Set.Ici 0) := by
  refine continuousOn_finsetProd Finset.univ fun x _ ↦ ?_
  exact (continuousOn_geometricMeanWeight (η x)).comp (continuous_apply x).continuousOn
    fun m hm ↦ hm x (Set.mem_univ x)

private lemma summable_pi_prod_of_summable {N : ℕ} {f : Fin N → ℕ → ℝ}
    (hf : ∀ x, Summable fun n ↦ |f x n|) :
    Summable (fun η : Fin N → ℕ ↦ ∏ x : Fin N, f x (η x)) ∧
    ∑' η : Fin N → ℕ, (∏ x : Fin N, f x (η x)) = ∏ x : Fin N, ∑' n : ℕ, f x n := by
  induction N with
  | zero =>
    have h1 : (fun η : Fin 0 → ℕ ↦ ∏ x : Fin 0, f x (η x)) = fun _ ↦ 1 := by
      ext η; simp
    rw [h1]
    refine ⟨Summable.of_finite, ?_⟩
    simp
  | succ N ih =>
    let e : (ℕ × (Fin N → ℕ)) ≃ (Fin (N + 1) → ℕ) := Fin.consEquiv (fun _ ↦ ℕ)
    let g : Fin N → ℕ → ℝ := fun j ↦ f j.succ
    have hg : ∀ j, Summable fun n ↦ |g j n| := fun j ↦ hf j.succ
    obtain ⟨ih_sum, ih_eq⟩ := ih hg
    have hnorm0 : Summable fun n : ℕ ↦ ‖f 0 n‖ := by simpa [Real.norm_eq_abs] using hf 0
    have hnorm_tail : Summable fun η' : Fin N → ℕ ↦ ‖∏ j : Fin N, g j (η' j)‖ := by
      have hprod_abs : (fun η' : Fin N → ℕ ↦ ‖∏ j : Fin N, g j (η' j)‖) =
          fun η' ↦ ∏ j : Fin N, |g j (η' j)| := by
        ext η'
        rw [Real.norm_eq_abs, Finset.abs_prod]
      rw [hprod_abs]
      exact (ih (f := fun j n ↦ |g j n|) (fun j ↦ by simpa using hg j)).1
    have hprod_sum : Summable fun p : ℕ × (Fin N → ℕ) ↦ f 0 p.1 * ∏ j : Fin N, g j (p.2 j) :=
      summable_mul_of_summable_norm hnorm0 hnorm_tail
    have hcomp : ((fun η : Fin (N + 1) → ℕ ↦ ∏ x : Fin (N + 1), f x (η x)) ∘ ⇑e) =
        fun p : ℕ × (Fin N → ℕ) ↦ f 0 p.1 * ∏ j : Fin N, g j (p.2 j) := by
      ext ⟨k₀, k'⟩
      rw [Function.comp_apply, Fin.prod_univ_succ]
      rfl
    have hS : Summable fun η : Fin (N + 1) → ℕ ↦ ∏ x : Fin (N + 1), f x (η x) := by
      rw [← e.summable_iff, hcomp]
      exact hprod_sum
    refine ⟨hS, ?_⟩
    rw [← e.tsum_eq]
    have htsum_eq :
        (∑' c : ℕ × (Fin N → ℕ), ∏ x : Fin (N + 1), f x (e c x)) =
          ∑' p : ℕ × (Fin N → ℕ), f 0 p.1 * ∏ j : Fin N, g j (p.2 j) :=
      tsum_congr fun p ↦ congr_fun hcomp p
    rw [htsum_eq, ← tsum_mul_tsum_of_summable_norm hnorm0 hnorm_tail, ih_eq, Fin.prod_univ_succ]

/-- `HasSum` normalization `∑ η, prodGeometricWeight m η = 1` when `∀ x, 0 ≤ m x`. -/
theorem hasSum_prodGeometricWeight {N : ℕ} {m : Fin N → ℝ} (hm : ∀ x, 0 ≤ m x) :
    HasSum (prodGeometricWeight m) 1 := by
  obtain ⟨hs, heq⟩ := summable_pi_prod_of_summable (f := fun x k ↦ geometricMeanWeight (m x) k)
    fun x ↦ (hasSum_geometricMeanWeight (hm x)).summable.congr fun k ↦
      (abs_of_nonneg (geometricMeanWeight_nonneg (hm x) k)).symm
  have heq1 : ∑' η : Fin N → ℕ, prodGeometricWeight m η = 1 := by
    change ∑' η : Fin N → ℕ, (∏ x : Fin N, geometricMeanWeight (m x) (η x)) = 1
    rw [heq]
    refine Finset.prod_eq_one fun x _ ↦ tsum_geometricMeanWeight (hm x)
  rw [← heq1]
  exact hs.hasSum

/-- Sum normalization `∑' η, prodGeometricWeight m η = 1` when `∀ x, 0 ≤ m x`. -/
theorem tsum_prodGeometricWeight {N : ℕ} {m : Fin N → ℝ} (hm : ∀ x, 0 ≤ m x) :
    ∑' η : Fin N → ℕ, prodGeometricWeight m η = 1 :=
  (hasSum_prodGeometricWeight hm).tsum_eq

/-- Ordered-simplex mixture weight $\mu_N^{\rho_A,\rho_B}(\eta)$. -/
def discreteInvariantWeight (N : ℕ) (ρA ρB : ℝ) (η : Fin N → ℕ) : ℝ :=
  (MeasureTheory.volume.real (MeasureTheory.orderSimplex N ρA ρB))⁻¹ *
    ∫ m in MeasureTheory.orderSimplex N ρA ρB, prodGeometricWeight m η

/-- Definitional characterization of `discreteInvariantWeight`. -/
theorem discreteInvariantWeight_def (N : ℕ) (ρA ρB : ℝ) (η : Fin N → ℕ) :
    discreteInvariantWeight N ρA ρB η =
      (MeasureTheory.volume.real (MeasureTheory.orderSimplex N ρA ρB))⁻¹ *
        ∫ m in MeasureTheory.orderSimplex N ρA ρB, prodGeometricWeight m η := by
  rw [discreteInvariantWeight]

/-- Nonnegativity of `discreteInvariantWeight N ρA ρB η` for `0 ≤ ρA`. -/
theorem discreteInvariantWeight_nonneg (N : ℕ) {ρA ρB : ℝ} (hρA : 0 ≤ ρA) (η : Fin N → ℕ) :
    0 ≤ discreteInvariantWeight N ρA ρB η := by
  rw [discreteInvariantWeight_def]
  refine mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) ?_
  refine setIntegral_nonneg (measurableSet_orderSimplex N ρA ρB) fun m hm ↦ ?_
  exact prodGeometricWeight_nonneg (fun x ↦ hρA.trans (hm.2 x).1) η

/-- Integrability of `m ↦ prodGeometricWeight m η` on `orderSimplex N ρA ρB` for `0 ≤ ρA`. -/
theorem integrableOn_prodGeometricWeight (N : ℕ) {ρA ρB : ℝ} (hρA : 0 ≤ ρA)
    (η : Fin N → ℕ) :
    IntegrableOn (fun m : Fin N → ℝ ↦ prodGeometricWeight m η)
      (orderSimplex N ρA ρB) volume :=
  (continuousOn_prodGeometricWeight η).mono (fun _ hm x _ ↦ hρA.trans (hm.2 x).1)
    |>.integrableOn_compact (isCompact_orderSimplex N ρA ρB)

/-- `HasSum` normalization `∑ η, discreteInvariantWeight N ρA ρB η = 1` for `0 ≤ ρA < ρB`. -/
theorem hasSum_discreteInvariantWeight (N : ℕ) {ρA ρB : ℝ} (hρA : 0 ≤ ρA) (hρAB : ρA < ρB) :
    HasSum (discreteInvariantWeight N ρA ρB) 1 := by
  let βB : ℝ := ρB / (1 + ρB)
  have hβB0 : 0 ≤ βB := div_nonneg (hρA.trans hρAB.le) (by linarith)
  have hβB1 : βB < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hvol_pos : 0 < volume.real (orderSimplex N ρA ρB) := by
    rw [volume_real_orderSimplex N hρAB.le]
    exact div_pos (pow_pos (sub_pos.mpr hρAB) N) (Nat.cast_pos.mpr (Nat.factorial_pos N))
  have hF_int : ∀ η : Fin N → ℕ,
      Integrable (fun m ↦ prodGeometricWeight m η) (volume.restrict (orderSimplex N ρA ρB)) :=
    fun η ↦ integrableOn_prodGeometricWeight N hρA η
  have hmaj_sum : Summable fun η : Fin N → ℕ ↦
      volume.real (orderSimplex N ρA ρB) * ∏ x : Fin N, βB ^ η x :=
    (summable_pi_prod_of_summable (f := fun (_ : Fin N) k ↦ βB ^ k) fun _ ↦
      (hasSum_geometric_of_abs_lt_one (by simpa [abs_of_nonneg hβB0] using hβB1)).summable.congr
        fun k ↦ (abs_of_nonneg (pow_nonneg hβB0 k)).symm).1.mul_left _
  have hnorm_le : ∀ η : Fin N → ℕ,
      ∫ m in orderSimplex N ρA ρB, ‖prodGeometricWeight m η‖ ≤
        volume.real (orderSimplex N ρA ρB) * ∏ x : Fin N, βB ^ η x := by
    intro η
    have hle : ∀ m ∈ orderSimplex N ρA ρB,
        ‖prodGeometricWeight m η‖ ≤ ∏ x : Fin N, βB ^ η x := by
      intro m hm
      rw [Real.norm_eq_abs, abs_of_nonneg (prodGeometricWeight_nonneg
        (fun x ↦ hρA.trans (hm.2 x).1) η)]
      exact prodGeometricWeight_le_prod_pow (fun x ↦ hρA.trans (hm.2 x).1)
        (fun x ↦ (hm.2 x).2) η
    calc
      ∫ m in orderSimplex N ρA ρB, ‖prodGeometricWeight m η‖
          ≤ ∫ _ in orderSimplex N ρA ρB, ∏ x : Fin N, βB ^ η x :=
            setIntegral_mono_on ((hF_int η).norm)
              (integrableOn_const (hs := (isCompact_orderSimplex N ρA ρB).measure_lt_top.ne))
              (measurableSet_orderSimplex N ρA ρB) hle
      _ = volume.real (orderSimplex N ρA ρB) * ∏ x : Fin N, βB ^ η x := by
            simp [smul_eq_mul]
  have hF_sum : Summable fun η : Fin N → ℕ ↦
      ∫ m in orderSimplex N ρA ρB, ‖prodGeometricWeight m η‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_le hmaj_sum
  have hswap := (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
  have hsum_all : Summable (discreteInvariantWeight N ρA ρB) := by
    refine Summable.of_nonneg_of_le (fun η ↦ discreteInvariantWeight_nonneg N hρA η)
      (fun η ↦ ?_) (hmaj_sum.mul_left (volume.real (orderSimplex N ρA ρB))⁻¹)
    rw [discreteInvariantWeight_def]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hvol_pos.le)
    exact (integral_mono (hF_int η) (hF_int η).norm fun m ↦ le_abs_self _).trans (hnorm_le η)
  have hts : ∑' η : Fin N → ℕ, discreteInvariantWeight N ρA ρB η = 1 := by
    simp_rw [discreteInvariantWeight_def]
    rw [tsum_mul_left, ← hswap]
    have hin :
        (∫ m in orderSimplex N ρA ρB, ∑' η : Fin N → ℕ, prodGeometricWeight m η) =
        ∫ _ in orderSimplex N ρA ρB, (1 : ℝ) := by
      refine setIntegral_congr_fun (measurableSet_orderSimplex N ρA ρB) fun m hm ↦ ?_
      exact tsum_prodGeometricWeight fun x ↦ hρA.trans (hm.2 x).1
    rw [hin]
    simp [hvol_pos.ne']
  rw [← hts]
  exact hsum_all.hasSum

/-- Sum normalization `∑' η, discreteInvariantWeight N ρA ρB η = 1` for `0 ≤ ρA < ρB`. -/
theorem tsum_discreteInvariantWeight (N : ℕ) {ρA ρB : ℝ} (hρA : 0 ≤ ρA) (hρAB : ρA < ρB) :
    ∑' η : Fin N → ℕ, discreteInvariantWeight N ρA ρB η = 1 :=
  (hasSum_discreteInvariantWeight N hρA hρAB).tsum_eq

/-- Discrete invariant measure $\mu_N^{\rho_A,\rho_B}$ as a `Measure (Fin N → ℕ)`. -/
def discreteInvariantMeasure (N : ℕ) (ρA ρB : ℝ) : Measure (Fin N → ℕ) :=
  Measure.sum fun η ↦ ENNReal.ofReal (discreteInvariantWeight N ρA ρB η) • Measure.dirac η

/-- Definitional formula for `discreteInvariantMeasure`. -/
theorem discreteInvariantMeasure_def (N : ℕ) (ρA ρB : ℝ) :
    discreteInvariantMeasure N ρA ρB =
      Measure.sum fun η ↦ ENNReal.ofReal (discreteInvariantWeight N ρA ρB η) • Measure.dirac η := by
  rw [discreteInvariantMeasure]

/-- Singleton `ENNReal` mass of `discreteInvariantMeasure N ρA ρB` at configuration `η`. -/
theorem discreteInvariantMeasure_singleton (N : ℕ) (ρA ρB : ℝ) (η : Fin N → ℕ) :
    discreteInvariantMeasure N ρA ρB {η} = ENNReal.ofReal (discreteInvariantWeight N ρA ρB η) := by
  rw [discreteInvariantMeasure_def, Measure.sum_apply _ (MeasurableSet.singleton η)]
  rw [tsum_eq_single η]
  · simp [Measure.dirac_apply' _ (MeasurableSet.singleton η)]
  · intro ζ hζ
    simp [Measure.dirac_apply' _ (MeasurableSet.singleton η), hζ.symm]

/-- Singleton real mass of `discreteInvariantMeasure N ρA ρB` equals `discreteInvariantWeight`. -/
theorem discreteInvariantMeasure_real_singleton (N : ℕ) {ρA : ℝ} (hρA : 0 ≤ ρA) (ρB : ℝ)
    (η : Fin N → ℕ) :
    (discreteInvariantMeasure N ρA ρB).real {η} = discreteInvariantWeight N ρA ρB η := by
  rw [measureReal_def, discreteInvariantMeasure_singleton,
    ENNReal.toReal_ofReal (discreteInvariantWeight_nonneg N hρA η)]

/-- Probability measure instance verification for `discreteInvariantMeasure` when `0 ≤ ρA < ρB`. -/
theorem isProbabilityMeasure_discreteInvariantMeasure (N : ℕ) {ρA ρB : ℝ} (hρA : 0 ≤ ρA)
    (hρAB : ρA < ρB) :
    IsProbabilityMeasure (discreteInvariantMeasure N ρA ρB) := by
  refine ⟨?_⟩
  rw [discreteInvariantMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun η ↦ discreteInvariantWeight_nonneg N hρA η)
    (hasSum_discreteInvariantWeight N hρA hρAB).summable,
    tsum_discreteInvariantWeight N hρA hρAB, ENNReal.ofReal_one]

end Papers.arxiv_2307_02793
