module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Bakaryan, Yuliang Gu, Naira
   Hovakimyan, Tarek Abdelzaher, Christian Lebiere, "Multi-population opinion dynamics model",
   arXiv:2311.16986 (v1), https://arxiv.org/abs/2311.16986v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16986.IdentityInvariant
public import Papers.arxiv_2311_16986.IsolatedMultiPopulation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Multi-Identity Multi-Population Dynamics and Group-Identity Dominance

This module formalizes Section 6 (`\label{sec:5}`, Multi-Identity Multi-Population Model and
Example 6.1, Group-Identity Dominance on Opinion Evolution) of Tigran Bakaryan, Yuliang Gu,
Naira Hovakimyan, Tarek Abdelzaher, and Christian Lebiere, *Multi-population opinion dynamics
model* (`arXiv:2311.16986v1`), under standard Lean axioms.

## Main declarations

- **Multi-identity partitions, aggregated interaction kernel $K(\mathcal{M})$, and well-posedness**:
  - `Papers.arxiv_2311_16986.pairwiseDisjoint_multiIdentitySubpop`,
    `Papers.arxiv_2311_16986.biUnion_multiIdentitySubpop`,
    `Papers.arxiv_2311_16986.sum_card_multiIdentitySubpop`: partition disjointness and covering
    identities across multiple group-affiliation divisions $P_r$.
  - `Papers.arxiv_2311_16986.multiIdentityPopWeight`,
    `Papers.arxiv_2311_16986.multiIdentityNorm`,
    `Papers.arxiv_2311_16986.multiIdentityField`,
    `Papers.arxiv_2311_16986.multiIdentityField_eq_sum_affiliations`,
    `Papers.arxiv_2311_16986.multiIdentityField_smul_gamma`: multi-identity population weight
    $K(\mathcal{M})$, normalization $Z_M$, vector field, affiliation-sum decomposition, and
    invariance under positive rescaling of $\gamma$.
  - `Papers.arxiv_2311_16986.identityInvariantAffiliation`,
    `Papers.arxiv_2311_16986.timeVariantLawAffiliation`,
    `Papers.arxiv_2311_16986.timeVariantIsolatedAffiliation`: identity-invariant and
    time-variant per-affiliation kernel constructors and single-affiliation reductions.
  - `Papers.arxiv_2311_16986.multiIdentity_wellPosed`,
    `Papers.arxiv_2311_16986.multiIdentity_autonomous_wellPosed`,
    `Papers.arxiv_2311_16986.multiIdentity_mixed_wellPosed`: global non-autonomous, autonomous,
    and mixed (identity-invariant plus isolated empirical time-variant) Filippov well-posedness
    and $\Omega^N$ invariance.
- **Group-identity dominance on opinion evolution**:
  - `Papers.arxiv_2311_16986.ideologyGroup`,
    `Papers.arxiv_2311_16986.twoAffiliationWeights`,
    `Papers.arxiv_2311_16986.tendsto_multiIdentityField_convex_dominance`,
    `Papers.arxiv_2311_16986.tendsto_multiIdentityField_ratio_dominance`,
    `Papers.arxiv_2311_16986.groupIdentityDominance_example`: ideological sign partitioning
    ($X_0^i > 0$), dominance limits as $\gamma \to 1$ or $\gamma \to \infty$, and closed-form
    $N = 4$ global trajectory transition from neutral consensus ($\gamma = 0$) to ideological
    polarization ($\gamma = 1$).

## Source correspondence

- `Multi-population-v2.tex`, Section 1 (unnumbered multi-identity
  equation on lines 292--296) and Section 6 (`\label{sec:5}`, lines 1080--1107):
  `pairwiseDisjoint_multiIdentitySubpop`, `biUnion_multiIdentitySubpop`,
  `sum_card_multiIdentitySubpop`, `multiIdentityPopWeight`, `multiIdentityNorm`,
  `multiIdentityField`, `multiIdentityField_eq_sum_affiliations`,
  `identityInvariantAffiliation`, `timeVariantLawAffiliation`,
  `timeVariantIsolatedAffiliation`, `multiIdentity_wellPosed`,
  `multiIdentity_autonomous_wellPosed`, `multiIdentity_mixed_wellPosed`.
- Section 6, Example 6.1 (Group-Identity Dominance on Opinion Evolution, lines 1111--1147):
  `ideologyGroup`, `twoAffiliationWeights`, `tendsto_multiIdentityField_convex_dominance`,
  `tendsto_multiIdentityField_ratio_dominance`, `groupIdentityDominance_example`.

## Formalization Notes

None.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_16986

/-! ## 1. Multi-Identity Partitions, Aggregated Kernel $K(\mathcal{M})$, and Well-Posedness -/

section MultiIdentityModel

/-- For each affiliation index `r : Fin R`, the sub-populations `subpopMembers (grp r) k`
(`k : Fin (P r)`) are pairwise disjoint (`Λ_r^k ∩ Λ_r^j = ∅` for `k ≠ j`). -/
theorem pairwiseDisjoint_multiIdentitySubpop {R N : ℕ} {P : Fin R → ℕ}
    (grp : ∀ r : Fin R, Fin N → Fin (P r)) (r : Fin R) :
    ((Finset.univ : Finset (Fin (P r))) : Set (Fin (P r))).PairwiseDisjoint
      (subpopMembers (grp r)) :=
  fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hj₁ hj₂ ↦
    hne ((mem_subpopMembers_iff.mp hj₁).symm.trans (mem_subpopMembers_iff.mp hj₂))

/-- For each affiliation index `r : Fin R`, the disjoint union `⋃_{k=1}^{P_r} Λ_r^k` covers the
entire agent set `Finset.univ`. -/
theorem biUnion_multiIdentitySubpop {R N : ℕ} {P : Fin R → ℕ}
    (grp : ∀ r : Fin R, Fin N → Fin (P r)) (r : Fin R) :
    Finset.univ.biUnion (subpopMembers (grp r)) = Finset.univ := by
  ext i
  simp [mem_subpopMembers_iff]

/-- For each affiliation index `r : Fin R`, the sub-population sizes sum to `N`. -/
theorem sum_card_multiIdentitySubpop {R N : ℕ} {P : Fin R → ℕ}
    (grp : ∀ r : Fin R, Fin N → Fin (P r)) (r : Fin R) :
    ∑ k : Fin (P r), (subpopMembers (grp r) k).card = N :=
  card_subpopMembers_sum (grp r)

/-- Aggregated multi-identity population interaction weight
$K(\mathcal{M})(t, X, i, j) = \sum_{r} \gamma_r Q_r(t, X, i, j)$. -/
def multiIdentityPopWeight {R N : ℕ} (γ : Fin R → ℝ)
    (Q : Fin R → ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (t : ℝ) (X : Fin N → ℝ) (i j : Fin N) : ℝ :=
  ∑ r : Fin R, γ r * Q r t X i j

/-- Definitional unfolding of `multiIdentityPopWeight`. -/
theorem multiIdentityPopWeight_def {R N : ℕ} (γ : Fin R → ℝ)
    (Q : Fin R → ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (t : ℝ) (X : Fin N → ℝ) (i j : Fin N) :
    multiIdentityPopWeight γ Q t X i j = ∑ r : Fin R, γ r * Q r t X i j := by
  rfl

/-- Nonnegativity of `multiIdentityPopWeight` when all affiliation weights `γ r` and kernel terms
`Q r t X i j` are nonnegative. -/
theorem multiIdentityPopWeight_nonneg {R N : ℕ} {γ : Fin R → ℝ}
    {Q : Fin R → ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ}
    {t : ℝ} {X : Fin N → ℝ} {i j : Fin N}
    (hγ : ∀ r, 0 ≤ γ r) (hQ : ∀ r, 0 ≤ Q r t X i j) :
    0 ≤ multiIdentityPopWeight γ Q t X i j :=
  Finset.sum_nonneg fun r _ ↦ mul_nonneg (hγ r) (hQ r)

/-- Normalization factor
$Z_M = \sum_{j=1}^N K(\mathcal{M})(t, X, i, j)\,\kappa_d(X^i, X^j, \varepsilon_i)$
of the multi-identity multi-population model. -/
def multiIdentityNorm {R N : ℕ} (γ : Fin R → ℝ)
    (Q : Fin R → ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (t : ℝ) (X : Fin N → ℝ) (i : Fin N) : ℝ :=
  nonautConsensusNorm
    (fun s Z k j ↦ multiIdentityPopWeight γ Q s Z k j * κ_d (Z k) (Z j) (ε k)) t X i

/-- Non-autonomous vector field of the multi-identity multi-population opinion dynamics model. -/
noncomputable def multiIdentityField {R N : ℕ} (γ : Fin R → ℝ)
    (Q : Fin R → ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (α ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (t : ℝ) (X : Fin N → ℝ) : Fin N → ℝ :=
  nonautConsensusField α (fun _ _ ↦ 1)
    (fun s Z k j ↦ multiIdentityPopWeight γ Q s Z k j * κ_d (Z k) (Z j) (ε k)) t X

/-- Definitional unfolding of `multiIdentityNorm`. -/
theorem multiIdentityNorm_def {R N : ℕ} (γ : Fin R → ℝ)
    (Q : Fin R → ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (t : ℝ) (X : Fin N → ℝ) (i : Fin N) :
    multiIdentityNorm γ Q ε κ_d t X i =
      ∑ j : Fin N, multiIdentityPopWeight γ Q t X i j * κ_d (X i) (X j) (ε i) := by
  rw [multiIdentityNorm, nonautConsensusNorm_def]

/-- Definitional unfolding of `multiIdentityField`. -/
theorem multiIdentityField_def {R N : ℕ} (γ : Fin R → ℝ)
    (Q : Fin R → ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (α ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (t : ℝ) (X : Fin N → ℝ) (i : Fin N) :
    multiIdentityField γ Q α ε κ_d t X i =
      -α i * X i + (α i / multiIdentityNorm γ Q ε κ_d t X i) *
        ∑ j : Fin N, multiIdentityPopWeight γ Q t X i j * κ_d (X i) (X j) (ε i) * X j := by
  simp [multiIdentityField, multiIdentityNorm, nonautConsensusField_def]

/-- **Affiliation-sum decomposition of the multi-identity vector field.**
Interchanging the agent sum $\sum_{j=1}^N$ and the partition sum $\sum_{r=0}^M$ expresses the
interaction drift as a $\gamma_r$-weighted sum of per-affiliation interaction terms. -/
theorem multiIdentityField_eq_sum_affiliations {R N : ℕ} (γ : Fin R → ℝ)
    (Q : Fin R → ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (α ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (t : ℝ) (X : Fin N → ℝ) (i : Fin N) :
    multiIdentityField γ Q α ε κ_d t X i =
      -α i * X i + (α i / multiIdentityNorm γ Q ε κ_d t X i) *
        ∑ r : Fin R, γ r * ∑ j : Fin N, Q r t X i j * κ_d (X i) (X j) (ε i) * X j := by
  rw [multiIdentityField_def]
  congr 2
  calc
    ∑ j : Fin N, multiIdentityPopWeight γ Q t X i j * κ_d (X i) (X j) (ε i) * X j
        = ∑ j : Fin N, ∑ r : Fin R, γ r * (Q r t X i j * κ_d (X i) (X j) (ε i) * X j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [multiIdentityPopWeight_def, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ ↦ by ring
    _ = ∑ r : Fin R, ∑ j : Fin N, γ r * (Q r t X i j * κ_d (X i) (X j) (ε i) * X j) :=
          Finset.sum_comm
    _ = ∑ r : Fin R, γ r * ∑ j : Fin N, Q r t X i j * κ_d (X i) (X j) (ε i) * X j := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]

/-- **Scale invariance of `multiIdentityField` under positive rescaling of `γ`.**
Multiplying all affiliation coefficients `γ r` by a nonzero scalar `c ≠ 0` leaves
`multiIdentityField` unchanged because `c` cancels between the numerator and `Z_M`. -/
theorem multiIdentityField_smul_gamma {R N : ℕ} {c : ℝ} (hc : c ≠ 0) (γ : Fin R → ℝ)
    (Q : Fin R → ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (α ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (X : Fin N → ℝ) :
    multiIdentityField (c • γ) Q α ε κ_d t X = multiIdentityField γ Q α ε κ_d t X := by
  ext i
  have hwt : ∀ j : Fin N,
      multiIdentityPopWeight (c • γ) Q t X i j = c * multiIdentityPopWeight γ Q t X i j :=
    fun j ↦ by
      simp only [multiIdentityPopWeight_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hnorm : multiIdentityNorm (c • γ) Q ε κ_d t X i =
      c * multiIdentityNorm γ Q ε κ_d t X i := by
    simp only [multiIdentityNorm_def, hwt, Finset.mul_sum, mul_assoc]
  have hnum :
      ∑ j : Fin N, multiIdentityPopWeight (c • γ) Q t X i j * κ_d (X i) (X j) (ε i) * X j =
        c * ∑ j : Fin N, multiIdentityPopWeight γ Q t X i j * κ_d (X i) (X j) (ε i) * X j := by
    simp only [hwt, Finset.mul_sum, mul_assoc]
  rw [multiIdentityField_def, multiIdentityField_def, hnorm, hnum]
  congr 1
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_left_comm (α i) c, mul_div_mul_left _ _ hc]

/-- Identity-invariant per-affiliation population kernel
$Q_r(t, i, j) = \beta_r(t)\, K_d^r(W_p(\mu_0^{\Lambda_r(i)}, \mu_0^{\Lambda_r(j)}), \sigma_i^r)$.
-/
noncomputable def identityInvariantAffiliation (p : ℝ≥0∞) {N P_r : ℕ} (grp_r : Fin N → Fin P_r)
    (μ₀ : Fin P_r → Measure ℝ) (β_r : ℝ → ℝ) (K_d : ℝ → ℝ → ℝ) (σ_r : Fin N → ℝ)
    (t : ℝ) (_X : Fin N → ℝ) (i j : Fin N) : ℝ :=
  β_r t * popSimilarityKernel p K_d (μ₀ (grp_r i)) (μ₀ (grp_r j)) (σ_r i)

/-- Definitional unfolding of `identityInvariantAffiliation`. -/
theorem identityInvariantAffiliation_def (p : ℝ≥0∞) {N P_r : ℕ} (grp_r : Fin N → Fin P_r)
    (μ₀ : Fin P_r → Measure ℝ) (β_r : ℝ → ℝ) (K_d : ℝ → ℝ → ℝ) (σ_r : Fin N → ℝ)
    (t : ℝ) (X : Fin N → ℝ) (i j : Fin N) :
    identityInvariantAffiliation p grp_r μ₀ β_r K_d σ_r t X i j =
      β_r t * popSimilarityKernel p K_d (μ₀ (grp_r i)) (μ₀ (grp_r j)) (σ_r i) := by
  rfl

@[simp, grind =]
theorem identityInvariantAffiliation_self (p : ℝ≥0∞) {N P_r : ℕ} (grp_r : Fin N → Fin P_r)
    (μ₀ : Fin P_r → Measure ℝ) (β_r : ℝ → ℝ) (K_d : ℝ → ℝ → ℝ) (σ_r : Fin N → ℝ)
    (t : ℝ) (X : Fin N → ℝ) (i : Fin N) :
    identityInvariantAffiliation p grp_r μ₀ β_r K_d σ_r t X i i = β_r t * K_d 0 (σ_r i) := by
  simp [identityInvariantAffiliation_def]

/-- Distribution-driven time-variant per-affiliation population kernel
$Q_r(t, i, j) = K_d^r(W_p(\mu_t^{\Lambda_r(i)}, \mu_t^{\Lambda_r(j)}), \sigma_i^r)$. -/
noncomputable def timeVariantLawAffiliation (p : ℝ≥0∞) {N P_r : ℕ} (grp_r : Fin N → Fin P_r)
    (μ : ℝ → Fin P_r → Measure ℝ) (K_d : ℝ → ℝ → ℝ) (σ_r : Fin N → ℝ)
    (t : ℝ) (_X : Fin N → ℝ) (i j : Fin N) : ℝ :=
  popSimilarityKernel p K_d (μ t (grp_r i)) (μ t (grp_r j)) (σ_r i)

/-- Definitional unfolding of `timeVariantLawAffiliation`. -/
theorem timeVariantLawAffiliation_def (p : ℝ≥0∞) {N P_r : ℕ} (grp_r : Fin N → Fin P_r)
    (μ : ℝ → Fin P_r → Measure ℝ) (K_d : ℝ → ℝ → ℝ) (σ_r : Fin N → ℝ)
    (t : ℝ) (X : Fin N → ℝ) (i j : Fin N) :
    timeVariantLawAffiliation p grp_r μ K_d σ_r t X i j =
      popSimilarityKernel p K_d (μ t (grp_r i)) (μ t (grp_r j)) (σ_r i) := by
  rfl

/-- Isolated empirical time-variant per-affiliation population kernel
$Q_r(X, i, j) = K_d^r(W_p(\bar{\mu}_X^{\Lambda_r(i)}, \bar{\mu}_X^{\Lambda_r(j)}), \sigma_i^r)$. -/
noncomputable def timeVariantIsolatedAffiliation (p : ℝ≥0∞) {N P_r : ℕ}
    (grp_r : Fin N → Fin P_r) (K_d : ℝ → ℝ → ℝ) (σ_r : Fin N → ℝ)
    (_t : ℝ) (X : Fin N → ℝ) (i j : Fin N) : ℝ :=
  K_d (isolatedPopDist p grp_r X i j) (σ_r i)

/-- Definitional unfolding of `timeVariantIsolatedAffiliation`. -/
theorem timeVariantIsolatedAffiliation_def (p : ℝ≥0∞) {N P_r : ℕ}
    (grp_r : Fin N → Fin P_r) (K_d : ℝ → ℝ → ℝ) (σ_r : Fin N → ℝ)
    (t : ℝ) (X : Fin N → ℝ) (i j : Fin N) :
    timeVariantIsolatedAffiliation p grp_r K_d σ_r t X i j =
      K_d (isolatedPopDist p grp_r X i j) (σ_r i) := by
  rfl

@[simp, grind =]
theorem timeVariantIsolatedAffiliation_self (p : ℝ≥0∞) {N P_r : ℕ}
    (grp_r : Fin N → Fin P_r) (K_d : ℝ → ℝ → ℝ) (σ_r : Fin N → ℝ)
    (t : ℝ) (X : Fin N → ℝ) (i : Fin N) :
    timeVariantIsolatedAffiliation p grp_r K_d σ_r t X i i = K_d 0 (σ_r i) := by
  simp [timeVariantIsolatedAffiliation_def]

/-- For a single affiliation (`R = 1`, `γ = ![1]`), `multiIdentityField` with
`identityInvariantAffiliation` (`β ≡ 1`) coincides with `identityInvariantField` (`β ≡ 1`). -/
theorem multiIdentityField_single_identityInvariant (p : ℝ≥0∞) {N P : ℕ}
    (grp : Fin N → Fin P) (μ₀ : Fin P → Measure ℝ) (K_d : ℝ → ℝ → ℝ)
    (α σ ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (X : Fin N → ℝ) :
    multiIdentityField ![1]
      (fun _ ↦ identityInvariantAffiliation p grp μ₀ (fun _ ↦ 1) K_d σ) α ε κ_d t X =
      identityInvariantField p grp μ₀ K_d α (fun _ _ ↦ 1) σ ε κ_d t X := by
  ext i
  simp [multiIdentityField_def, multiIdentityNorm_def, multiIdentityPopWeight_def,
    identityInvariantAffiliation_def, identityInvariantField_def, identityInvariantNorm_def]

/-- For a single affiliation (`R = 1`, `γ = ![1]`), `multiIdentityField` with
`timeVariantIsolatedAffiliation` coincides with `isolatedMultiPopField`. -/
theorem multiIdentityField_single_isolated (p : ℝ≥0∞) {N P : ℕ}
    (grp : Fin N → Fin P) (K_d : ℝ → ℝ → ℝ)
    (α σ ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (X : Fin N → ℝ) :
    multiIdentityField ![1]
      (fun _ ↦ timeVariantIsolatedAffiliation p grp K_d σ) α ε κ_d t X =
      isolatedMultiPopField p grp K_d α σ ε κ_d X := by
  ext i
  simp [multiIdentityField_def, multiIdentityNorm_def, multiIdentityPopWeight_def,
    timeVariantIsolatedAffiliation_def, isolatedMultiPopField_def, isolatedMultiPopNorm_def]

/-- **Global non-autonomous Filippov well-posedness and $\Omega^N$ invariance for the
multi-identity multi-population model.**
Whenever `0 ≤ α i`, `0 ≤ γ r`, each affiliation kernel `Q r` is jointly measurable and nonnegative,
at least one positively weighted affiliation `r₀` (`0 < γ r₀`) has a uniform positive diagonal lower
bound on `[0, T]`, and each local kernel `κ_d (·, ·, ε i)` is piecewise continuous, nonnegative,
and bounded below by `δ₀ > 0` on the diagonal of `opinionSpace = [-1, 1]`, for every initial
profile `X₀ ∈ opinionCube N`:
1. there exists a global non-autonomous Filippov solution `X` on `[0, ∞)` with `X 0 = X₀` and
   `X t ∈ opinionCube N` for all `t ≥ 0`; and
2. every non-autonomous Filippov solution starting in `opinionCube N` remains in `opinionCube N`
   for all `t ≥ 0`. -/
theorem multiIdentity_wellPosed {R N : ℕ} [NeZero N] {γ : Fin R → ℝ}
    {Q : Fin R → ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ}
    {α ε : Fin N → ℝ} {κ_d : ℝ → ℝ → ℝ → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hγ : ∀ r, 0 ≤ γ r)
    (hQ_meas : ∀ r i j, Measurable (Function.uncurry fun t Z ↦ Q r t Z i j))
    (hQ_nonneg : ∀ r t Z i j, 0 ≤ Q r t Z i j)
    (hQ_diag : ∀ T > 0, ∃ r₀ : Fin R, 0 < γ r₀ ∧ ∃ δQ > 0,
      ∀ t ∈ Set.Icc 0 T, ∀ Z ∈ opinionCube N, ∀ i, δQ ≤ Q r₀ t Z i i)
    (hκ_pc : ∀ i, IsPiecewiseContinuous (fun q : ℝ × ℝ ↦ κ_d q.1 q.2 (ε i)))
    (hκ_nonneg : ∀ i x y, 0 ≤ κ_d x y (ε i))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hκ_diag : ∀ i, ∀ x ∈ opinionSpace, δ₀ ≤ κ_d x x (ε i))
    {X₀ : Fin N → ℝ} (hX₀ : X₀ ∈ opinionCube N) :
    (∃ X : ℝ → Fin N → ℝ, X 0 = X₀ ∧
      IsNonautFilippovSolution (multiIdentityField γ Q α ε κ_d) 0 X ∧
      (∀ t ≥ 0, X t ∈ opinionCube N) ∧
      (∀ T > 0, ∃ δ > 0, ∀ t ∈ Set.Icc 0 T, ∀ i,
        δ ≤ multiIdentityNorm γ Q ε κ_d t (X t) i)) ∧
    (∀ Y : ℝ → Fin N → ℝ, Y 0 ∈ opinionCube N →
      IsNonautFilippovSolution (multiIdentityField γ Q α ε κ_d) 0 Y →
      ∀ t ≥ 0, Y t ∈ opinionCube N) := by
  let W : ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ :=
    fun t Z i j ↦ multiIdentityPopWeight γ Q t Z i j * κ_d (Z i) (Z j) (ε i)
  have hW_meas : ∀ i j, Measurable (Function.uncurry fun t Z ↦ W t Z i j) := fun i j ↦ by
    have hsum : Measurable (fun q : ℝ × (Fin N → ℝ) ↦ multiIdentityPopWeight γ Q q.1 q.2 i j) := by
      simp_rw [multiIdentityPopWeight_def]
      exact Finset.measurable_sum Finset.univ fun r _ ↦ measurable_const.mul (hQ_meas r i j)
    have hκ : Measurable ((fun q : ℝ × ℝ ↦ κ_d q.1 q.2 (ε i)) ∘
        fun q : ℝ × (Fin N → ℝ) ↦ (q.2 i, q.2 j)) :=
      (isPiecewiseContinuous_iff.mp (hκ_pc i)).1.comp
        (((measurable_pi_apply i).comp measurable_snd).prodMk
          ((measurable_pi_apply j).comp measurable_snd))
    exact hsum.mul hκ
  have hW_nn : ∀ t Z i j, 0 ≤ W t Z i j := fun t Z i j ↦
    mul_nonneg (multiIdentityPopWeight_nonneg hγ fun r ↦ hQ_nonneg r t Z i j)
      (hκ_nonneg i (Z i) (Z j))
  have hW_diag : ∀ T > 0, ∃ δ > 0, ∀ t ∈ Set.Icc 0 T, ∀ Z ∈ opinionCube N, ∀ i,
      δ ≤ W t Z i i := fun T hT ↦ by
    obtain ⟨r₀, hγ₀, δQ, hδQ, hQ₀⟩ := hQ_diag T hT
    refine ⟨γ r₀ * δQ * δ₀, mul_pos (mul_pos hγ₀ hδQ) hδ₀, fun t ht Z hZ i ↦ ?_⟩
    have hsingle : γ r₀ * δQ ≤ multiIdentityPopWeight γ Q t Z i i := by
      rw [multiIdentityPopWeight_def]
      exact (mul_le_mul_of_nonneg_left (hQ₀ t ht Z hZ i) hγ₀.le).trans
        (Finset.single_le_sum (fun r _ ↦ mul_nonneg (hγ r) (hQ_nonneg r t Z i i))
          (Finset.mem_univ r₀))
    exact mul_le_mul hsingle (hκ_diag i (Z i) (mem_opinionCube_iff.mp hZ i))
      hδ₀.le ((mul_pos hγ₀ hδQ).le.trans hsingle)
  obtain ⟨X, hX0, hXsol, hXcube, _⟩ := exists_global_nonautFilippovSolution_consensusField
    (β := fun _ _ ↦ 1) hα (fun _ ↦ measurable_const) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
    hW_meas hW_nn hW_diag hX₀
  have hZ_ge : ∀ T > 0, ∃ δ > 0, ∀ t ∈ Set.Icc 0 T, ∀ i,
      δ ≤ multiIdentityNorm γ Q ε κ_d t (X t) i := fun T hT ↦ by
    obtain ⟨δ, hδ, hdiag⟩ := hW_diag T hT
    refine ⟨δ, hδ, fun t ht i ↦ ?_⟩
    rw [multiIdentityNorm_def]
    exact (hdiag t ht (X t) (hXcube t ht.1) i).trans
      (Finset.single_le_sum (fun j _ ↦ hW_nn t (X t) i j) (Finset.mem_univ i))
  exact ⟨⟨X, hX0, hXsol, hXcube, hZ_ge⟩, fun Y hY0 hYsol ↦
    opinionCube_invariant_of_nonautFilippovSolution_consensusField hα
      (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) hW_nn hY0 hYsol⟩

/-- **Autonomous multi-identity Filippov well-posedness and convex-hull monotonicity.**
When the per-affiliation kernels `Q₀ r Z i j` do not depend explicitly on time, the multi-identity
model admits a global autonomous Filippov solution on `opinionCube N` with monotone nondecreasing
`sMin ∘ X` and antitone nonincreasing `sMax ∘ X` on `[0, ∞)`. -/
theorem multiIdentity_autonomous_wellPosed {R N : ℕ} [NeZero N] {γ : Fin R → ℝ}
    {Q₀ : Fin R → (Fin N → ℝ) → Fin N → Fin N → ℝ}
    {α ε : Fin N → ℝ} {κ_d : ℝ → ℝ → ℝ → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hγ : ∀ r, 0 ≤ γ r)
    (hQ_meas : ∀ r i j, Measurable (fun Z ↦ Q₀ r Z i j))
    (hQ_nonneg : ∀ r Z i j, 0 ≤ Q₀ r Z i j)
    {r₀ : Fin R} (hγ₀ : 0 < γ r₀) {δQ : ℝ} (hδQ : 0 < δQ)
    (hQ_diag : ∀ Z ∈ opinionCube N, ∀ i, δQ ≤ Q₀ r₀ Z i i)
    (hκ_pc : ∀ i, IsPiecewiseContinuous (fun q : ℝ × ℝ ↦ κ_d q.1 q.2 (ε i)))
    (hκ_nonneg : ∀ i x y, 0 ≤ κ_d x y (ε i))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hκ_diag : ∀ i, ∀ x ∈ opinionSpace, δ₀ ≤ κ_d x x (ε i))
    {X₀ : Fin N → ℝ} (hX₀ : X₀ ∈ opinionCube N) :
    let F := multiIdentityField γ (fun r _ Z i j ↦ Q₀ r Z i j) α ε κ_d 0
    (∃ X : ℝ → Fin N → ℝ, X 0 = X₀ ∧
      IsFilippovSolution F 0 X ∧
      (∀ t ≥ 0, X t ∈ opinionCube N) ∧
      (∀ t ≥ 0, ∀ i, γ r₀ * δQ * δ₀ ≤
        multiIdentityNorm γ (fun r _ Z i j ↦ Q₀ r Z i j) ε κ_d 0 (X t) i) ∧
      MonotoneOn (sMin ∘ X) (Set.Ici 0) ∧ AntitoneOn (sMax ∘ X) (Set.Ici 0)) ∧
    (∀ Y : ℝ → Fin N → ℝ, Y 0 ∈ opinionCube N → IsFilippovSolution F 0 Y →
      ∀ t ≥ 0, Y t ∈ opinionCube N) := by
  intro F
  let W₀ : (Fin N → ℝ) → Fin N → Fin N → ℝ :=
    fun Z i j ↦ (∑ r : Fin R, γ r * Q₀ r Z i j) * κ_d (Z i) (Z j) (ε i)
  have hF_eq : F = consensusField α W₀ := by
    ext Z i
    simp [F, multiIdentityField_def, multiIdentityNorm_def, multiIdentityPopWeight_def,
      consensusField_def, consensusNorm_def, W₀]
  have hZ_eq : multiIdentityNorm γ (fun r _ Z i j ↦ Q₀ r Z i j) ε κ_d 0 = consensusNorm W₀ := by
    ext Z i
    simp [multiIdentityNorm_def, multiIdentityPopWeight_def, consensusNorm_def, W₀]
  have hW_meas : ∀ i j, Measurable (fun Z ↦ W₀ Z i j) := fun i j ↦ by
    have hsum : Measurable (fun Z : Fin N → ℝ ↦ ∑ r : Fin R, γ r * Q₀ r Z i j) :=
      Finset.measurable_sum Finset.univ fun r _ ↦ measurable_const.mul (hQ_meas r i j)
    have hκ : Measurable ((fun q : ℝ × ℝ ↦ κ_d q.1 q.2 (ε i)) ∘
        fun Z : Fin N → ℝ ↦ (Z i, Z j)) :=
      (isPiecewiseContinuous_iff.mp (hκ_pc i)).1.comp
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    exact hsum.mul hκ
  have hW_nn : ∀ Z i j, 0 ≤ W₀ Z i j := fun Z i j ↦
    mul_nonneg (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hγ r) (hQ_nonneg r Z i j))
      (hκ_nonneg i (Z i) (Z j))
  have hW_diag : ∀ Z ∈ opinionCube N, ∀ i, γ r₀ * δQ * δ₀ ≤ W₀ Z i i := fun Z hZ i ↦ by
    have hsingle : γ r₀ * δQ ≤ ∑ r : Fin R, γ r * Q₀ r Z i i :=
      (mul_le_mul_of_nonneg_left (hQ_diag Z hZ i) hγ₀.le).trans
        (Finset.single_le_sum (fun r _ ↦ mul_nonneg (hγ r) (hQ_nonneg r Z i i))
          (Finset.mem_univ r₀))
    exact mul_le_mul hsingle (hκ_diag i (Z i) (mem_opinionCube_iff.mp hZ i))
      hδ₀.le ((mul_pos hγ₀ hδQ).le.trans hsingle)
  rw [hF_eq, hZ_eq]
  exact ⟨exists_global_filippovSolution_consensusField hα hW_meas hW_nn
      (mul_pos (mul_pos hγ₀ hδQ) hδ₀) hW_diag hX₀,
    fun Y hY0 hYsol ↦ opinionCube_invariant_of_filippovSolution_consensusField hα hW_nn hY0 hYsol⟩

/-- **Well-posedness of a mixed multi-identity system combining an isolated empirical time-variant
affiliation and `R_inv` identity-invariant affiliations with time-varying scalings `β_r(t)`.**
Directly formalizes the combined dynamic and static multi-group architecture (`1 ≤ p`),
where one active affiliation evolves via empirical `p`-Wasserstein distances while the remaining
affiliations depend on initial group distributions modulated by measurable `β_r(t) ≥ 0`. -/
theorem multiIdentity_mixed_wellPosed {p : ℝ≥0∞} [Fact (1 ≤ p)] {R_inv N P_iso : ℕ} [NeZero N]
    {P_inv : Fin R_inv → ℕ} (grp_iso : Fin N → Fin P_iso)
    (grp_inv : ∀ r : Fin R_inv, Fin N → Fin (P_inv r))
    (μ₀ : ∀ r : Fin R_inv, Fin (P_inv r) → Measure ℝ)
    {γ_iso : ℝ} {γ_inv : Fin R_inv → ℝ}
    {β_inv : Fin R_inv → ℝ → ℝ}
    {K_iso : ℝ → ℝ → ℝ} {K_inv : Fin R_inv → ℝ → ℝ → ℝ}
    {σ_iso : Fin N → ℝ} {σ_inv : Fin R_inv → Fin N → ℝ}
    {α ε : Fin N → ℝ} {κ_d : ℝ → ℝ → ℝ → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hγ_iso : 0 < γ_iso) (hγ_inv : ∀ r, 0 ≤ γ_inv r)
    (hβ_meas : ∀ r, Measurable (β_inv r)) (hβ_nn : ∀ r t, 0 ≤ β_inv r t)
    (hK_iso_pc : IsPiecewiseContinuous (Function.uncurry K_iso))
    (hK_iso_nn : ∀ w s, 0 ≤ K_iso w s)
    {δK : ℝ} (hδK : 0 < δK) (hK_iso_zero : ∀ i, δK ≤ K_iso 0 (σ_iso i))
    (hK_inv_nn : ∀ r i k,
      0 ≤ popSimilarityKernel p (K_inv r) (μ₀ r (grp_inv r i)) (μ₀ r k) (σ_inv r i))
    (hκ_pc : ∀ i, IsPiecewiseContinuous (fun q : ℝ × ℝ ↦ κ_d q.1 q.2 (ε i)))
    (hκ_nonneg : ∀ i x y, 0 ≤ κ_d x y (ε i))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hκ_diag : ∀ i, ∀ x ∈ opinionSpace, δ₀ ≤ κ_d x x (ε i))
    {X₀ : Fin N → ℝ} (hX₀ : X₀ ∈ opinionCube N) :
    let γ : Fin (R_inv + 1) → ℝ := Fin.cons γ_iso γ_inv
    let Q : Fin (R_inv + 1) → ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ :=
      Fin.cons (timeVariantIsolatedAffiliation p grp_iso K_iso σ_iso)
        (fun r ↦ identityInvariantAffiliation p (grp_inv r) (μ₀ r) (β_inv r) (K_inv r) (σ_inv r))
    (∃ X : ℝ → Fin N → ℝ, X 0 = X₀ ∧
      IsNonautFilippovSolution (multiIdentityField γ Q α ε κ_d) 0 X ∧
      (∀ t ≥ 0, X t ∈ opinionCube N)) ∧
    (∀ Y : ℝ → Fin N → ℝ, Y 0 ∈ opinionCube N →
      IsNonautFilippovSolution (multiIdentityField γ Q α ε κ_d) 0 Y →
      ∀ t ≥ 0, Y t ∈ opinionCube N) := by
  intro γ Q
  have hγ_all : ∀ r, 0 ≤ γ r := Fin.cases hγ_iso.le hγ_inv
  have hQ_meas : ∀ r i j, Measurable (Function.uncurry fun t Z ↦ Q r t Z i j) :=
    Fin.cases
      (fun i j ↦ by
        dsimp only [Q, Fin.cons_zero, timeVariantIsolatedAffiliation]
        have hK_i : Measurable (fun w : ℝ ↦ K_iso w (σ_iso i)) :=
          (isPiecewiseContinuous_iff.mp hK_iso_pc).1.comp (measurable_id.prodMk measurable_const)
        exact (hK_i.comp (continuous_isolatedPopDist grp_iso i j).measurable).comp measurable_snd)
      (fun r i j ↦ by
        dsimp only [Q, Fin.cons_succ, identityInvariantAffiliation]
        exact ((hβ_meas r).comp measurable_fst).mul measurable_const)
  have hQ_nn : ∀ r t Z i j, 0 ≤ Q r t Z i j :=
    Fin.cases
      (fun _ _ _ _ ↦ hK_iso_nn _ _)
      (fun r t _ i j ↦ mul_nonneg (hβ_nn r t) (hK_inv_nn r i (grp_inv r j)))
  have hQ_diag : ∀ T > 0, ∃ r₀ : Fin (R_inv + 1), 0 < γ r₀ ∧ ∃ δQ > 0,
      ∀ t ∈ Set.Icc 0 T, ∀ Z ∈ opinionCube N, ∀ i, δQ ≤ Q r₀ t Z i i := fun _ _ ↦
    ⟨0, hγ_iso, δK, hδK, fun t _ Z _ i ↦ by
      dsimp only [Q]
      rw [Fin.cons_zero, timeVariantIsolatedAffiliation_self]
      exact hK_iso_zero i⟩
  obtain ⟨⟨X, hX0, hXsol, hXcube, _⟩, hinv⟩ :=
    multiIdentity_wellPosed hα hγ_all hQ_meas hQ_nn hQ_diag hκ_pc hκ_nonneg hδ₀ hκ_diag hX₀
  exact ⟨⟨X, hX0, hXsol, hXcube⟩, hinv⟩

end MultiIdentityModel

/-! ## 2. Group-Identity Dominance on Opinion Evolution -/

section GroupIdentityDominance

/-- Ideological sign partition: assigns an agent `i` to group `1` if its initial opinion satisfies
`0 < X₀ i`, and to group `0` otherwise (`X₀ i ≤ 0`). -/
noncomputable def ideologyGroup {N : ℕ} (X₀ : Fin N → ℝ) (i : Fin N) : Fin 2 := by
  classical
  exact if 0 < X₀ i then 1 else 0

/-- Definitional unfolding of `ideologyGroup`. -/
theorem ideologyGroup_def {N : ℕ} (X₀ : Fin N → ℝ) (i : Fin N) [Decidable (0 < X₀ i)] :
    ideologyGroup X₀ i = if 0 < X₀ i then 1 else 0 := by
  classical
  dsimp only [ideologyGroup]
  split_ifs <;> rfl

@[simp, grind =]
theorem ideologyGroup_eq_one_iff {N : ℕ} {X₀ : Fin N → ℝ} {i : Fin N} :
    ideologyGroup X₀ i = 1 ↔ 0 < X₀ i := by
  classical
  simp [ideologyGroup]

@[simp, grind =]
theorem ideologyGroup_eq_zero_iff {N : ℕ} {X₀ : Fin N → ℝ} {i : Fin N} :
    ideologyGroup X₀ i = 0 ↔ X₀ i ≤ 0 := by
  classical
  simp [ideologyGroup]

/-- Convex two-affiliation weight vector `![1 - γ, γ]` parameterized by dominance coefficient
`γ ∈ [0, 1]`. -/
def twoAffiliationWeights (γ : ℝ) : Fin 2 → ℝ := ![1 - γ, γ]

@[simp, grind =]
theorem twoAffiliationWeights_zero_apply : twoAffiliationWeights 0 = ![1, 0] := by
  ext r; fin_cases r <;> simp [twoAffiliationWeights]

@[simp, grind =]
theorem twoAffiliationWeights_one_apply : twoAffiliationWeights 1 = ![0, 1] := by
  ext r; fin_cases r <;> simp [twoAffiliationWeights]

/-- At `γ = 0`, the two-affiliation `multiIdentityField` reduces identically to the single
first-affiliation vector field. -/
theorem multiIdentityField_twoAffiliation_zero {N : ℕ}
    (Q : Fin 2 → ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (α ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (X : Fin N → ℝ) :
    multiIdentityField (twoAffiliationWeights 0) Q α ε κ_d t X =
      multiIdentityField ![1] (fun _ ↦ Q 0) α ε κ_d t X := by
  ext i
  simp [multiIdentityField_def, multiIdentityNorm_def, multiIdentityPopWeight_def,
    Fin.sum_univ_two]

/-- At `γ = 1`, the two-affiliation `multiIdentityField` reduces identically to the single
second-affiliation vector field. -/
theorem multiIdentityField_twoAffiliation_one {N : ℕ}
    (Q : Fin 2 → ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (α ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (X : Fin N → ℝ) :
    multiIdentityField (twoAffiliationWeights 1) Q α ε κ_d t X =
      multiIdentityField ![1] (fun _ ↦ Q 1) α ε κ_d t X := by
  ext i
  simp [multiIdentityField_def, multiIdentityNorm_def, multiIdentityPopWeight_def,
    Fin.sum_univ_two]

/-- **Continuous dominance limit under convex weights `![1 - γ, γ]`.**
Whenever the second affiliation has strictly positive normalization denominator at `(t, X)`, as
`γ → 1` the multi-identity vector field converges pointwise to the pure second-affiliation field.
-/
theorem tendsto_multiIdentityField_convex_dominance {N : ℕ}
    (Q : Fin 2 → ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (α ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (X : Fin N → ℝ)
    (hpos : ∀ i, 0 < ∑ j : Fin N, Q 1 t X i j * κ_d (X i) (X j) (ε i)) :
    Tendsto (fun γ ↦ multiIdentityField (twoAffiliationWeights γ) Q α ε κ_d t X)
      (𝓝 1) (𝓝 (multiIdentityField ![1] (fun _ ↦ Q 1) α ε κ_d t X)) := by
  rw [← multiIdentityField_twoAffiliation_one, tendsto_pi_nhds]
  intro i
  have hwt : ∀ j : Fin N,
      Continuous (fun γ : ℝ ↦ multiIdentityPopWeight (twoAffiliationWeights γ) Q t X i j) :=
    fun j ↦ by
      simp_rw [multiIdentityPopWeight_def, Fin.sum_univ_two, twoAffiliationWeights,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
  have hden_cont : Continuous (fun γ : ℝ ↦
      multiIdentityNorm (twoAffiliationWeights γ) Q ε κ_d t X i) := by
    simp_rw [multiIdentityNorm_def]
    fun_prop
  have hnum_cont : Continuous (fun γ : ℝ ↦
      ∑ j : Fin N,
        multiIdentityPopWeight (twoAffiliationWeights γ) Q t X i j *
          κ_d (X i) (X j) (ε i) * X j) := by
    fun_prop
  have hden1 : multiIdentityNorm (twoAffiliationWeights 1) Q ε κ_d t X i ≠ 0 := by
    have heq : multiIdentityNorm (twoAffiliationWeights 1) Q ε κ_d t X i =
        ∑ j : Fin N, Q 1 t X i j * κ_d (X i) (X j) (ε i) := by
      simp [multiIdentityNorm_def, multiIdentityPopWeight_def, Fin.sum_univ_two]
    rw [heq]
    exact (hpos i).ne'
  have hcontAt : ContinuousAt
      (fun γ : ℝ ↦ multiIdentityField (twoAffiliationWeights γ) Q α ε κ_d t X i) 1 := by
    simp_rw [multiIdentityField_def]
    exact continuousAt_const.add
      ((continuousAt_const.div hden_cont.continuousAt hden1).mul hnum_cont.continuousAt)
  exact hcontAt.tendsto

/-- **Asymptotic dominance limit under unnormalized weights `![1, γ]` as `γ → ∞`.**
Because `multiIdentityField ![1, γ] = multiIdentityField ![γ⁻¹, 1]` for `γ > 0`, letting `γ → ∞`
drives the multi-identity vector field to the pure second-affiliation field whenever the second
affiliation has strictly positive normalization denominator. -/
theorem tendsto_multiIdentityField_ratio_dominance {N : ℕ}
    (Q : Fin 2 → ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (α ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (X : Fin N → ℝ)
    (hpos : ∀ i, 0 < ∑ j : Fin N, Q 1 t X i j * κ_d (X i) (X j) (ε i)) :
    Tendsto (fun γ : ℝ ↦ multiIdentityField ![1, γ] Q α ε κ_d t X)
      atTop (𝓝 (multiIdentityField ![1] (fun _ ↦ Q 1) α ε κ_d t X)) := by
  have hlim_c : Tendsto (fun c : ℝ ↦ multiIdentityField ![c, 1] Q α ε κ_d t X)
      (𝓝 0) (𝓝 (multiIdentityField ![1] (fun _ ↦ Q 1) α ε κ_d t X)) := by
    rw [tendsto_pi_nhds]
    intro i
    have hwt : ∀ j : Fin N,
        Continuous (fun c : ℝ ↦ multiIdentityPopWeight ![c, 1] Q t X i j) := fun j ↦ by
      simp_rw [multiIdentityPopWeight_def, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      fun_prop
    have hden_cont : Continuous (fun c : ℝ ↦ multiIdentityNorm ![c, 1] Q ε κ_d t X i) := by
      simp_rw [multiIdentityNorm_def]
      fun_prop
    have hnum_cont : Continuous (fun c : ℝ ↦
        ∑ j : Fin N, multiIdentityPopWeight ![c, 1] Q t X i j * κ_d (X i) (X j) (ε i) * X j) := by
      fun_prop
    have hden0 : multiIdentityNorm ![0, 1] Q ε κ_d t X i ≠ 0 := by
      have heq : multiIdentityNorm ![0, 1] Q ε κ_d t X i =
          ∑ j : Fin N, Q 1 t X i j * κ_d (X i) (X j) (ε i) := by
        simp [multiIdentityNorm_def, multiIdentityPopWeight_def, Fin.sum_univ_two]
      rw [heq]; exact (hpos i).ne'
    have h0_eq : multiIdentityField ![0, 1] Q α ε κ_d t X i =
        multiIdentityField ![1] (fun _ ↦ Q 1) α ε κ_d t X i := by
      simp [multiIdentityField_def, multiIdentityNorm_def, multiIdentityPopWeight_def,
        Fin.sum_univ_two]
    rw [← h0_eq]
    have hcontAt : ContinuousAt (fun c : ℝ ↦ multiIdentityField ![c, 1] Q α ε κ_d t X i) 0 := by
      simp_rw [multiIdentityField_def]
      exact continuousAt_const.add
        ((continuousAt_const.div hden_cont.continuousAt hden0).mul hnum_cont.continuousAt)
    exact hcontAt.tendsto
  refine (hlim_c.comp tendsto_inv_atTop_zero).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ
  dsimp only [Function.comp_apply]
  have hsmul : (γ⁻¹ • (![1, γ] : Fin 2 → ℝ)) = ![γ⁻¹, 1] := by
    ext r; fin_cases r <;> simp [hγ.ne']
  rw [← hsmul, multiIdentityField_smul_gamma (inv_ne_zero hγ.ne')]

/-- **Closed-form $N = 4$ Group-Identity Dominance Theorem.**
Consider four agents with initial profile `X₀ = ![-1 / 2, -1 / 4, 1 / 2, 1 / 4] ∈ opinionCube 4`
under two identity-invariant affiliations (`uniformKernel` with `ε ≡ 2`, `α ≡ 1`):
- **First affiliation** (`grp₀ = ![0, 1, 0, 1]`): partitions agents into two zero-mean
  distributions of differing dispersion, `μ₀ 0 = δ_0` and
  `μ₀ 1 = (1/2) δ_{-1/2} + (1/2) δ_{1/2}` (`W_1(μ₀ 0, μ₀ 1) = 1 / 2 > 1 / 4 = σ₀`), pairing
  opposite-sign agents `(0, 2)` and `(1, 3)`.
- **Second affiliation** (`ideologyGroup X₀ = ![0, 0, 1, 1]`): partitions agents by ideological
  sign (`X₀ i > 0`), with initial laws `ν₀ 0 = (1/2) δ_{-1/2} + (1/2) δ_{-1/4}` and
  `ν₀ 1 = (1/2) δ_{1/4} + (1/2) δ_{1/2}` (`W_1(ν₀ 0, ν₀ 1) = 3 / 4 > 1 / 2 = σ₁`).

Then:
1. For every `γ ∈ [0, 1]`, a global Filippov solution exists on `[0, ∞)` in `opinionCube 4`.
2. At `γ = 0` (dominance of the neutral dispersion affiliation), the closed-form trajectory
   `X_cons t = exp (-t) • X₀` solves the autonomous multi-identity ODE classically and in the
   Filippov sense and converges to global neutral consensus `0 = ![0, 0, 0, 0]`.
3. At `γ = 1` (dominance of the ideological affiliation), the closed-form trajectory
   `X_pol t = ![-3/8 - 1/8 * exp (-t), -3/8 + 1/8 * exp (-t), 3/8 + 1/8 * exp (-t),
   3/8 - 1/8 * exp (-t)]` solves the autonomous multi-identity ODE classically and in the
   Filippov sense and converges to polarized ideological clusters `![-3/8, -3/8, 3/8, 3/8]`.
4. As `γ → 1`, the multi-identity vector field converges pointwise to the ideological-dominance
   vector field. -/
theorem groupIdentityDominance_example :
    let X₀ : Fin 4 → ℝ := ![-1 / 2, -1 / 4, 1 / 2, 1 / 4]
    let grp₀ : Fin 4 → Fin 2 := ![0, 1, 0, 1]
    let grp₁ : Fin 4 → Fin 2 := ideologyGroup X₀
    let μ₀ : Fin 2 → Measure ℝ :=
      ![Measure.dirac 0, subpopEmpiricalMeasure (Finset.univ : Finset (Fin 2)) ![-1 / 2, 1 / 2]]
    let ν₀ : Fin 2 → Measure ℝ :=
      ![subpopEmpiricalMeasure (Finset.univ : Finset (Fin 2)) ![-1 / 2, -1 / 4],
        subpopEmpiricalMeasure (Finset.univ : Finset (Fin 2)) ![1 / 4, 1 / 2]]
    let K_d : ℝ → ℝ → ℝ := groupCohesionPopKernel 1
    let σ₀ : Fin 4 → ℝ := fun _ ↦ 1 / 4
    let σ₁ : Fin 4 → ℝ := fun _ ↦ 1 / 2
    let α : Fin 4 → ℝ := fun _ ↦ 1
    let ε : Fin 4 → ℝ := fun _ ↦ 2
    let Q : Fin 2 → ℝ → (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ :=
      ![identityInvariantAffiliation 1 grp₀ μ₀ (fun _ ↦ 1) K_d σ₀,
        identityInvariantAffiliation 1 grp₁ ν₀ (fun _ ↦ 1) K_d σ₁]
    let X_cons : ℝ → Fin 4 → ℝ := fun t ↦ Real.exp (-t) • X₀
    let X_pol : ℝ → Fin 4 → ℝ := fun t ↦
      ![-3 / 8 - 1 / 8 * Real.exp (-t), -3 / 8 + 1 / 8 * Real.exp (-t),
        3 / 8 + 1 / 8 * Real.exp (-t), 3 / 8 - 1 / 8 * Real.exp (-t)]
    X₀ ∈ opinionCube 4 ∧
      grp₁ = ![0, 0, 1, 1] ∧
      (∫ x, x ∂(μ₀ 0) = 0 ∧ ∫ x, x ∂(μ₀ 1) = 0) ∧
      (∀ γ ∈ Set.Icc (0 : ℝ) 1, ∃ X : ℝ → Fin 4 → ℝ, X 0 = X₀ ∧
        IsNonautFilippovSolution
          (multiIdentityField (twoAffiliationWeights γ) Q α ε uniformKernel) 0 X ∧
        ∀ t ≥ 0, X t ∈ opinionCube 4) ∧
      (X_cons 0 = X₀ ∧
        IsFilippovSolution
          (multiIdentityField (twoAffiliationWeights 0) Q α ε uniformKernel 0) 0 X_cons ∧
        Tendsto X_cons atTop (𝓝 0)) ∧
      (X_pol 0 = X₀ ∧
        IsFilippovSolution
          (multiIdentityField (twoAffiliationWeights 1) Q α ε uniformKernel 0) 0 X_pol ∧
        Tendsto X_pol atTop (𝓝 ![-3 / 8, -3 / 8, 3 / 8, 3 / 8])) ∧
      (∀ Z ∈ opinionCube 4,
        Tendsto (fun γ ↦ multiIdentityField (twoAffiliationWeights γ) Q α ε uniformKernel 0 Z)
          (𝓝 1) (𝓝 (multiIdentityField (twoAffiliationWeights 1) Q α ε uniformKernel 0 Z))) := by
  intro X₀ grp₀ grp₁ μ₀ ν₀ K_d σ₀ σ₁ α ε Q X_cons X_pol
  have hX₀ : X₀ ∈ opinionCube 4 := fun i ↦ by
    fin_cases i <;> exact ⟨by norm_num [X₀], by norm_num [X₀]⟩
  have hgrp₁ : grp₁ = ![0, 0, 1, 1] := by
    funext i
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with
      rfl | rfl | rfl | rfl
    · exact ideologyGroup_eq_zero_iff.mpr (by norm_num [X₀])
    · exact ideologyGroup_eq_zero_iff.mpr (by norm_num [X₀])
    · exact ideologyGroup_eq_one_iff.mpr (by norm_num [X₀])
    · exact ideologyGroup_eq_one_iff.mpr (by norm_num [X₀])
  have hmean₀ : ∫ x, x ∂(μ₀ 0) = 0 ∧ ∫ x, x ∂(μ₀ 1) = 0 := by
    refine ⟨by simp [μ₀], ?_⟩
    change ∫ x, x ∂subpopEmpiricalMeasure (Finset.univ : Finset (Fin 2)) ![-1 / 2, 1 / 2] = 0
    rw [subpopEmpiricalMeasure_def, MeasureTheory.integral_smul_measure]
    have hsum : (∑ j ∈ (Finset.univ : Finset (Fin 2)), Measure.dirac (![-1 / 2, 1 / 2] j)) =
        Measure.dirac (-1 / 2 : ℝ) + Measure.dirac (1 / 2 : ℝ) := by simp [Fin.sum_univ_two]
    rw [hsum, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac]
    norm_num
  -- Distance bounds W₁(μ₀ 0, μ₀ 1) > 1/4 and W₁(ν₀ 0, ν₀ 1) > 1/2
  have hW_μ : 1 / 4 < multiPopDist 1 (μ₀ 0) (μ₀ 1) := by
    let ω₀ : OmegaWasserstein 1 := diracOmega 1 0 (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
    let ω₁ : OmegaWasserstein 1 := subpopEmpiricalOmega 1 Finset.univ Finset.univ_nonempty
      ![-1 / 2, 1 / 2]
      (Fin.forall_fin_two.mpr
        ⟨Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩,
         Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩)
    have hf_lip : LipschitzWith 1 (fun x : ℝ ↦ |x|) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
        exact abs_abs_sub_abs_le_abs_sub x y
    have hkr := abs_integral_sub_integral_le_mul_dist hf_lip ω₀ ω₁
    rw [NNReal.coe_one, one_mul, ← multiPopDist_omegaWasserstein] at hkr
    dsimp only [ω₀, ω₁] at hkr
    rw [coe_diracOmega, coe_subpopEmpiricalOmega, coe_subpopEmpiricalProba] at hkr
    have hdir0 : ((diracProba (0 : ℝ) : ProbabilityMeasure ℝ) : Measure ℝ) = Measure.dirac 0 := by
      simp [diracProba]
    rw [hdir0] at hkr
    have hint0 : ∫ y, |y| ∂Measure.dirac (0 : ℝ) = 0 := by simp
    have hint1 : ∫ y, |y| ∂subpopEmpiricalMeasure (Finset.univ : Finset (Fin 2))
        ![-1 / 2, 1 / 2] = 1 / 2 := by
      rw [subpopEmpiricalMeasure_def, MeasureTheory.integral_smul_measure]
      have hsum : (∑ j ∈ (Finset.univ : Finset (Fin 2)), Measure.dirac (![-1 / 2, 1 / 2] j)) =
          Measure.dirac (-1 / 2 : ℝ) + Measure.dirac (1 / 2 : ℝ) := by simp [Fin.sum_univ_two]
      rw [hsum, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
        integral_dirac, integral_dirac]
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, smul_eq_mul]
      norm_num
    rw [hint0, hint1] at hkr
    have habs : |(0 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
    rw [habs] at hkr
    dsimp only [μ₀]; rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith
  have hW_ν : 1 / 2 < multiPopDist 1 (ν₀ 0) (ν₀ 1) := by
    let ω₀ : OmegaWasserstein 1 := subpopEmpiricalOmega 1 Finset.univ Finset.univ_nonempty
      ![-1 / 2, -1 / 4]
      (Fin.forall_fin_two.mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩)
    let ω₁ : OmegaWasserstein 1 := subpopEmpiricalOmega 1 Finset.univ Finset.univ_nonempty
      ![1 / 4, 1 / 2]
      (Fin.forall_fin_two.mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩)
    have hkr := abs_integral_sub_integral_le_mul_dist LipschitzWith.id ω₀ ω₁
    rw [NNReal.coe_one, one_mul, ← multiPopDist_omegaWasserstein, coe_subpopEmpiricalOmega,
      coe_subpopEmpiricalOmega, coe_subpopEmpiricalProba, coe_subpopEmpiricalProba] at hkr
    have hint0 : ∫ y, y ∂subpopEmpiricalMeasure (Finset.univ : Finset (Fin 2))
        ![-1 / 2, -1 / 4] = -3 / 8 := by
      rw [subpopEmpiricalMeasure_def, MeasureTheory.integral_smul_measure]
      have hsum : (∑ j ∈ (Finset.univ : Finset (Fin 2)), Measure.dirac (![-1 / 2, -1 / 4] j)) =
          Measure.dirac (-1 / 2 : ℝ) + Measure.dirac (-1 / 4 : ℝ) := by simp [Fin.sum_univ_two]
      rw [hsum, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
        integral_dirac, integral_dirac]
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, smul_eq_mul]
      norm_num
    have hint1 : ∫ y, y ∂subpopEmpiricalMeasure (Finset.univ : Finset (Fin 2))
        ![1 / 4, 1 / 2] = 3 / 8 := by
      rw [subpopEmpiricalMeasure_def, MeasureTheory.integral_smul_measure]
      have hsum : (∑ j ∈ (Finset.univ : Finset (Fin 2)), Measure.dirac (![1 / 4, 1 / 2] j)) =
          Measure.dirac (1 / 4 : ℝ) + Measure.dirac (1 / 2 : ℝ) := by simp [Fin.sum_univ_two]
      rw [hsum, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
        integral_dirac, integral_dirac]
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, smul_eq_mul]
      norm_num
    simp only [id_eq] at hkr
    rw [hint0, hint1] at hkr
    have hkr' : (3 / 4 : ℝ) ≤ multiPopDist 1 (ν₀ 0) (ν₀ 1) := by
      dsimp only [ν₀]; rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
      have habs : |-3 / 8 - (3 / 8 : ℝ)| = 3 / 4 := by norm_num
      linarith
    linarith
  -- Exact pairwise affiliation weights Q 0 and Q 1
  have hQ0_val : ∀ t Z (i j : Fin 4),
      Q 0 t Z i j = if grp₀ i = grp₀ j then 1 else 0 := fun t Z i j ↦ by
    dsimp only [Q, K_d, Matrix.cons_val_zero]
    rw [identityInvariantAffiliation_def, one_mul, popSimilarityKernel_def,
      groupCohesionPopKernel_def]
    by_cases h : grp₀ i = grp₀ j
    · rw [ite_eq_left h, h, multiPopDist_self, ite_eq_left (by norm_num [σ₀])]; simp
    · rw [ite_eq_right h]
      have hgt : σ₀ i < multiPopDist 1 (μ₀ (grp₀ i)) (μ₀ (grp₀ j)) := by
        dsimp only [σ₀]
        rcases (by fin_cases i <;> decide : grp₀ i = 0 ∨ grp₀ i = 1) with hi | hi <;>
        rcases (by fin_cases j <;> decide : grp₀ j = 0 ∨ grp₀ j = 1) with hj | hj
        · exact absurd (hi.trans hj.symm) h
        · rwa [hi, hj]
        · rw [hi, hj, multiPopDist_comm]; exact hW_μ
        · exact absurd (hi.trans hj.symm) h
      exact ite_eq_right (not_le_of_gt hgt)
  have hQ1_val : ∀ t Z (i j : Fin 4),
      Q 1 t Z i j = if grp₁ i = grp₁ j then 1 else 0 := fun t Z i j ↦ by
    dsimp only [Q, K_d, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [identityInvariantAffiliation_def, one_mul, popSimilarityKernel_def,
      groupCohesionPopKernel_def]
    by_cases h : grp₁ i = grp₁ j
    · rw [ite_eq_left h, h, multiPopDist_self, ite_eq_left (by norm_num [σ₁])]; simp
    · rw [ite_eq_right h]
      have hgt : σ₁ i < multiPopDist 1 (ν₀ (grp₁ i)) (ν₀ (grp₁ j)) := by
        dsimp only [σ₁]
        have hi_or : grp₁ i = 0 ∨ grp₁ i = 1 := by rw [hgrp₁]; fin_cases i <;> decide
        have hj_or : grp₁ j = 0 ∨ grp₁ j = 1 := by rw [hgrp₁]; fin_cases j <;> decide
        rcases hi_or with hi | hi <;> rcases hj_or with hj | hj
        · exact absurd (hi.trans hj.symm) h
        · rwa [hi, hj]
        · rw [hi, hj, multiPopDist_comm]; exact hW_ν
        · exact absurd (hi.trans hj.symm) h
      exact ite_eq_right (not_le_of_gt hgt)
  -- 1. Well-posedness for every γ ∈ [0, 1]
  have hwp : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∃ X : ℝ → Fin 4 → ℝ, X 0 = X₀ ∧
      IsNonautFilippovSolution
        (multiIdentityField (twoAffiliationWeights γ) Q α ε uniformKernel) 0 X ∧
      ∀ t ≥ 0, X t ∈ opinionCube 4 := fun γ hγ ↦ by
    have hγ_nn : ∀ r : Fin 2, 0 ≤ twoAffiliationWeights γ r :=
      Fin.forall_fin_two.mpr ⟨by dsimp [twoAffiliationWeights]; linarith [hγ.2],
        by dsimp [twoAffiliationWeights]; exact hγ.1⟩
    have hQ_meas : ∀ r i j, Measurable (Function.uncurry fun t Z ↦ Q r t Z i j) := fun r i j ↦ by
      fin_cases r <;> exact measurable_const
    have hQ_nn : ∀ r t Z i j, 0 ≤ Q r t Z i j := fun r t Z i j ↦ by
      rcases (by fin_cases r <;> decide : r = 0 ∨ r = 1) with rfl | rfl
      · rw [hQ0_val]; split_ifs <;> norm_num
      · rw [hQ1_val]; split_ifs <;> norm_num
    have hQ_diag : ∀ T > 0, ∃ r₀ : Fin 2, 0 < twoAffiliationWeights γ r₀ ∧ ∃ δQ > 0,
        ∀ t ∈ Set.Icc 0 T, ∀ Z ∈ opinionCube 4, ∀ i, δQ ≤ Q r₀ t Z i i := fun _ _ ↦ by
      rcases lt_or_ge γ (1 / 2) with hlt | hge
      · refine ⟨0, by dsimp [twoAffiliationWeights]; linarith, 1, zero_lt_one, fun t _ Z _ i ↦ ?_⟩
        rw [hQ0_val, ite_eq_left rfl]
      · refine ⟨1, by dsimp [twoAffiliationWeights]; linarith, 1, zero_lt_one, fun t _ Z _ i ↦ ?_⟩
        rw [hQ1_val, ite_eq_left rfl]
    obtain ⟨⟨X, hX0, hXsol, hXcube, _⟩, _⟩ := multiIdentity_wellPosed
      (fun _ ↦ zero_le_one) hγ_nn hQ_meas hQ_nn hQ_diag
      (fun i ↦ isPiecewiseContinuous_uniformKernel (ε i))
      (fun i x y ↦ (uniformKernel_mem x y (ε i)).1)
      zero_lt_one (fun i x _ ↦ by rw [uniformKernel_of_le (by rw [opinionDist_self]; norm_num [ε])])
      hX₀
    exact ⟨X, hX0, hXsol, hXcube⟩
  -- Helper: uniformKernel on (-3/2, 3/2)^4 equals 1 everywhere
  let B_open : Set (Fin 4 → ℝ) := {Z | ∀ i, |Z i| < 3 / 4}
  have hB_open : IsOpen B_open := by
    rw [show B_open = ⋂ i : Fin 4, {Z : Fin 4 → ℝ | |Z i| < 3 / 4} by ext Z; simp [B_open]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt ((continuous_apply i).abs) continuous_const
  have hu_on_B : ∀ Z ∈ B_open, ∀ i j : Fin 4, uniformKernel (Z i) (Z j) (ε i) = 1 :=
    fun Z hZ i j ↦ by
      apply uniformKernel_of_le
      rw [opinionDist_def]
      have hi := abs_lt.mp (hZ i)
      have hj := abs_lt.mp (hZ j)
      dsimp only [ε]; rw [abs_le]; constructor <;> linarith
  -- 2. Closed-form consensus trajectory at γ = 0
  let F₀ := multiIdentityField (twoAffiliationWeights 0) Q α ε uniformKernel 0
  let G₀ : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun Z i ↦
    if i = 0 ∨ i = 2 then -Z i + (Z 0 + Z 2) / 2 else -Z i + (Z 1 + Z 3) / 2
  have hF₀_on_B : ∀ Z ∈ B_open, F₀ Z = G₀ Z := fun Z hZ ↦ by
    ext i
    simp only [F₀, multiIdentityField_def, multiIdentityNorm_def, multiIdentityPopWeight_def,
      Fin.sum_univ_two, twoAffiliationWeights_zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, zero_mul, add_zero, hQ0_val, hu_on_B Z hZ, mul_one,
      Fin.sum_univ_four, α]
    fin_cases i <;> simp [grp₀, G₀] <;> ring
  have hX_cons_in_B : ∀ s ≥ 0, X_cons s ∈ B_open := fun s hs i ↦ by
    have h0 : 0 < Real.exp (-s) := Real.exp_pos (-s)
    have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with
      rfl | rfl | rfl | rfl <;>
      exact abs_lt.mpr (by simp [X_cons, X₀]; constructor <;> nlinarith)
  have hG₀_on_X_cons : ∀ s : ℝ, G₀ (X_cons s) = -X_cons s := fun s ↦ by
    ext i; fin_cases i <;> simp [G₀, X_cons, X₀] <;> ring
  have hX_cons_deriv : ∀ t : ℝ, HasDerivAt X_cons (-X_cons t) t := fun t ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    exact (hexp.smul_const X₀).congr_deriv (funext fun i ↦ by simp [X_cons])
  have hX_cons_cont : Continuous X_cons :=
    (Real.continuous_exp.comp continuous_neg).smul continuous_const
  have hF₀_meas : Measurable F₀ := by
    have hwp0 := multiIdentity_autonomous_wellPosed (R := 2) (N := 4)
      (Q₀ := fun r Z i j ↦ Q r 0 Z i j) (γ := twoAffiliationWeights 0)
      (fun _ ↦ zero_le_one) (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
      (fun r _ _ ↦ by fin_cases r <;> exact measurable_const)
      (fun r Z i j ↦ by
        rcases (by fin_cases r <;> decide : r = 0 ∨ r = 1) with rfl | rfl
        · rw [hQ0_val]; split_ifs <;> norm_num
        · rw [hQ1_val]; split_ifs <;> norm_num)
      (r₀ := 0) (by simp) zero_lt_one (fun Z _ i ↦ by rw [hQ0_val, ite_eq_left rfl])
      (fun i ↦ isPiecewiseContinuous_uniformKernel (ε i))
      (fun i x y ↦ (uniformKernel_mem x y (ε i)).1) zero_lt_one
      (fun i x _ ↦ by rw [uniformKernel_of_le (by rw [opinionDist_self]; norm_num [ε])]) hX₀
    exact hwp0.1.choose_spec.2.1.measurable_field
  have hG₀_cont : Continuous G₀ := by
    refine continuous_pi fun i ↦ ?_
    by_cases h : i = 0 ∨ i = 2
    · simp only [G₀, ite_eq_left h]
      exact (continuous_apply i).neg.add
        (((continuous_apply 0).add (continuous_apply 2)).div_const 2)
    · simp only [G₀, ite_eq_right h]
      exact (continuous_apply i).neg.add
        (((continuous_apply 1).add (continuous_apply 3)).div_const 2)
  have hX_cons_sol : IsFilippovSolution F₀ 0 X_cons := by
    refine ⟨hF₀_meas, ODE.isNonautDiffInclusionSolFrom_iff.mpr
      ⟨hX_cons_cont.continuousOn, fun T _ ↦ ODE.isNonautDiffInclusionSolOn_iff.mpr
        ⟨fun t ↦ -X_cons t, (hX_cons_cont.neg).intervalIntegrable _ _, fun t _ ↦ ?_, ?_⟩⟩⟩
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
        (fun s _ ↦ hX_cons_deriv s) ((hX_cons_cont.neg).intervalIntegrable 0 t)
      ext i; have hi := congrFun hftc i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linarith
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hcontAt : ContinuousAt F₀ (X_cons s) :=
        hG₀_cont.continuousAt.congr
          (Filter.eventuallyEq_of_mem (hB_open.mem_nhds (hX_cons_in_B s hs.1))
            fun Z hZ ↦ (hF₀_on_B Z hZ).symm)
      rw [filippovConvexification_eq_singleton_of_continuousAt hcontAt,
        hF₀_on_B (X_cons s) (hX_cons_in_B s hs.1), hG₀_on_X_cons s]
      exact Set.mem_singleton _
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hX_cons_lim : Tendsto X_cons atTop (𝓝 0) := by
    simpa [X_cons] using hexp_lim.smul_const X₀
  have hX_cons_0 : X_cons 0 = X₀ := by simp [X_cons]
  -- 3. Closed-form polarized trajectory at γ = 1
  let F₁ := multiIdentityField (twoAffiliationWeights 1) Q α ε uniformKernel 0
  let G₁ : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun Z i ↦
    if i = 0 ∨ i = 1 then -Z i + (Z 0 + Z 1) / 2 else -Z i + (Z 2 + Z 3) / 2
  have hF₁_on_B : ∀ Z ∈ B_open, F₁ Z = G₁ Z := fun Z hZ ↦ by
    ext i
    simp only [F₁, multiIdentityField_def, multiIdentityNorm_def, multiIdentityPopWeight_def,
      Fin.sum_univ_two, twoAffiliationWeights_one_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, zero_mul, zero_add, hQ1_val, hu_on_B Z hZ, mul_one,
      Fin.sum_univ_four, α]
    fin_cases i <;> simp [hgrp₁, G₁] <;> ring
  have hX_pol_in_B : ∀ s ≥ 0, X_pol s ∈ B_open := fun s hs i ↦ by
    have h0 : 0 < Real.exp (-s) := Real.exp_pos (-s)
    have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with
      rfl | rfl | rfl | rfl <;>
      exact abs_lt.mpr (by simp [X_pol]; constructor <;> linarith)
  let V_pol : ℝ → Fin 4 → ℝ := fun s ↦
    ![1 / 8 * Real.exp (-s), -1 / 8 * Real.exp (-s), -1 / 8 * Real.exp (-s), 1 / 8 * Real.exp (-s)]
  have hG₁_on_X_pol : ∀ s : ℝ, G₁ (X_pol s) = V_pol s := fun s ↦ by
    ext i; fin_cases i <;> simp [G₁, X_pol, V_pol] <;> ring
  have hX_pol_deriv : ∀ t : ℝ, HasDerivAt X_pol (V_pol t) t := fun t ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact ((hasDerivAt_const t (-3 / 8 : ℝ)).sub
        (hexp.const_mul (1 / 8 : ℝ))).congr_deriv (by simp [V_pol])
    · exact ((hasDerivAt_const t (-3 / 8 : ℝ)).add
        (hexp.const_mul (1 / 8 : ℝ))).congr_deriv (by simp [V_pol]; ring)
    · exact ((hasDerivAt_const t (3 / 8 : ℝ)).add
        (hexp.const_mul (1 / 8 : ℝ))).congr_deriv (by simp [V_pol]; ring)
    · exact ((hasDerivAt_const t (3 / 8 : ℝ)).sub
        (hexp.const_mul (1 / 8 : ℝ))).congr_deriv (by simp [V_pol])
  have hX_pol_cont : Continuous X_pol := by
    refine continuous_pi fun i ↦ ?_
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with
      rfl | rfl | rfl | rfl <;> dsimp [X_pol] <;> fun_prop
  have hV_pol_cont : Continuous V_pol := by
    refine continuous_pi fun i ↦ ?_
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with
      rfl | rfl | rfl | rfl <;> dsimp [V_pol] <;> fun_prop
  have hF₁_meas : Measurable F₁ := by
    have hwp1 := multiIdentity_autonomous_wellPosed (R := 2) (N := 4)
      (Q₀ := fun r Z i j ↦ Q r 0 Z i j) (γ := twoAffiliationWeights 1)
      (fun _ ↦ zero_le_one) (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
      (fun r _ _ ↦ by fin_cases r <;> exact measurable_const)
      (fun r Z i j ↦ by
        rcases (by fin_cases r <;> decide : r = 0 ∨ r = 1) with rfl | rfl
        · rw [hQ0_val]; split_ifs <;> norm_num
        · rw [hQ1_val]; split_ifs <;> norm_num)
      (r₀ := 1) (by simp) zero_lt_one (fun Z _ i ↦ by rw [hQ1_val, ite_eq_left rfl])
      (fun i ↦ isPiecewiseContinuous_uniformKernel (ε i))
      (fun i x y ↦ (uniformKernel_mem x y (ε i)).1) zero_lt_one
      (fun i x _ ↦ by rw [uniformKernel_of_le (by rw [opinionDist_self]; norm_num [ε])]) hX₀
    exact hwp1.1.choose_spec.2.1.measurable_field
  have hG₁_cont : Continuous G₁ := by
    refine continuous_pi fun i ↦ ?_
    by_cases h : i = 0 ∨ i = 1
    · simp only [G₁, ite_eq_left h]
      exact (continuous_apply i).neg.add
        (((continuous_apply 0).add (continuous_apply 1)).div_const 2)
    · simp only [G₁, ite_eq_right h]
      exact (continuous_apply i).neg.add
        (((continuous_apply 2).add (continuous_apply 3)).div_const 2)
  have hX_pol_sol : IsFilippovSolution F₁ 0 X_pol := by
    refine ⟨hF₁_meas, ODE.isNonautDiffInclusionSolFrom_iff.mpr
      ⟨hX_pol_cont.continuousOn, fun T _ ↦ ODE.isNonautDiffInclusionSolOn_iff.mpr
        ⟨V_pol, hV_pol_cont.intervalIntegrable _ _, fun t _ ↦ ?_, ?_⟩⟩⟩
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
        (fun s _ ↦ hX_pol_deriv s) (hV_pol_cont.intervalIntegrable 0 t)
      ext i; have hi := congrFun hftc i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linarith
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hcontAt : ContinuousAt F₁ (X_pol s) :=
        hG₁_cont.continuousAt.congr
          (Filter.eventuallyEq_of_mem (hB_open.mem_nhds (hX_pol_in_B s hs.1))
            fun Z hZ ↦ (hF₁_on_B Z hZ).symm)
      rw [filippovConvexification_eq_singleton_of_continuousAt hcontAt,
        hF₁_on_B (X_pol s) (hX_pol_in_B s hs.1), hG₁_on_X_pol s]
      exact Set.mem_singleton _
  have hX_pol_0 : X_pol 0 = X₀ := by
    ext i; fin_cases i <;> norm_num [X_pol, X₀]
  have hX_pol_lim : Tendsto X_pol atTop (𝓝 ![-3 / 8, -3 / 8, 3 / 8, 3 / 8]) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa [X_pol] using
        (tendsto_const_nhds (x := (-3 / 8 : ℝ))).sub (hexp_lim.const_mul (1 / 8 : ℝ))
    · simpa [X_pol] using
        (tendsto_const_nhds (x := (-3 / 8 : ℝ))).add (hexp_lim.const_mul (1 / 8 : ℝ))
    · simpa [X_pol] using
        (tendsto_const_nhds (x := (3 / 8 : ℝ))).add (hexp_lim.const_mul (1 / 8 : ℝ))
    · simpa [X_pol] using
        (tendsto_const_nhds (x := (3 / 8 : ℝ))).sub (hexp_lim.const_mul (1 / 8 : ℝ))
  -- 4. Pointwise convergence as γ → 1 on opinionCube 4
  have hdom : ∀ Z ∈ opinionCube 4,
      Tendsto (fun γ ↦ multiIdentityField (twoAffiliationWeights γ) Q α ε uniformKernel 0 Z)
        (𝓝 1) (𝓝 (multiIdentityField (twoAffiliationWeights 1) Q α ε uniformKernel 0 Z)) :=
    fun Z hZ ↦ by
      rw [multiIdentityField_twoAffiliation_one]
      refine tendsto_multiIdentityField_convex_dominance Q α ε uniformKernel 0 Z fun i ↦ ?_
      have hnonneg : ∀ j : Fin 4, 0 ≤ Q 1 0 Z i j * uniformKernel (Z i) (Z j) (ε i) := fun j ↦ by
        rw [hQ1_val]
        split_ifs
        · rw [one_mul]; exact (uniformKernel_mem (Z i) (Z j) (ε i)).1
        · simp
      have hself : (1 : ℝ) ≤ Q 1 0 Z i i * uniformKernel (Z i) (Z i) (ε i) := by
        rw [hQ1_val, ite_eq_left rfl, one_mul,
          uniformKernel_of_le (by rw [opinionDist_self]; norm_num [ε])]
      exact zero_lt_one.trans_le
        (hself.trans (Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)))
  exact ⟨hX₀, hgrp₁, hmean₀, hwp, ⟨hX_cons_0, hX_cons_sol, hX_cons_lim⟩,
    ⟨hX_pol_0, hX_pol_sol, hX_pol_lim⟩, hdom⟩

end GroupIdentityDominance

end Papers.arxiv_2311_16986
