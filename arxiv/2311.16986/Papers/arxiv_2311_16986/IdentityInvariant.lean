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

public import Papers.arxiv_2311_16986.IntegratedMeanFieldKernels
public import Papers.arxiv_2311_16986.LocalKernel
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Measure.DiracProba

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Identity-Invariant Multi-Population Model and Decaying Effects

This module formalizes Section 4 (`\label{sec:3}`, Identity-Invariant Multi-Population Model) and
Subsection 7.1 (`\label{sec:4}`, Decaying Effects Case Study) of Tigran Bakaryan, Yuliang Gu,
Naira Hovakimyan, Tarek Abdelzaher, and Christian Lebiere, *Multi-population opinion dynamics
model* (`arXiv:2311.16986v1`), under standard Lean axioms.

## Main declarations

- **Population similarity functional and identity-invariant dynamics**:
  - `Papers.arxiv_2311_16986.popSimilarityKernel`: Wasserstein-based population interaction
    functional $K(\mu, \nu, \sigma) = K_d(W_p(\mu, \nu), \sigma)$.
  - `Papers.arxiv_2311_16986.identityInvariantNorm`,
    `Papers.arxiv_2311_16986.identityInvariantField`,
    `Papers.arxiv_2311_16986.identityInvariantField_eq_group_sum`: normalization factor
    $Z_\beta$, vector field, and partition-grouped sum identity.
  - `Papers.arxiv_2311_16986.identityInvariant_wellPosed`,
    `Papers.arxiv_2311_16986.identityInvariant_const_wellPosed`,
    `Papers.arxiv_2311_16986.identityInvariant_escape_of_beta_gt_one`,
    `Papers.arxiv_2311_16986.identityInvariant_escape_of_strictAnti_beta`: global non-autonomous
    and autonomous Filippov well-posedness on $\Omega^N = [-1, 1]^N$, hull monotonicity for
    $\beta \equiv 1$, and sharpness counterexamples showing escape from $\Omega^N$ when $\beta > 1$
    (including for a smooth, strictly decreasing positive decaying factor $\beta(t) = 2 e^{-t}$).
- **In-group favoritism and asymmetric group bias**:
  - `Papers.arxiv_2311_16986.inGroupFavoritismKernel`,
    `Papers.arxiv_2311_16986.inGroupFavoritism_wellPosed`.
  - `Papers.arxiv_2311_16986.asymmetricGroupBiasWeight`,
    `Papers.arxiv_2311_16986.asymmetricGroupBias_wellPosed`,
    `Papers.arxiv_2311_16986.identityInvariant_asymmetric_fin4_witness`.
- **Decaying effects case study**:
  - `Papers.arxiv_2311_16986.decayingEffectsWeight`,
    `Papers.arxiv_2311_16986.decayingEffectsNorm`,
    `Papers.arxiv_2311_16986.decayingEffectsField`,
    `Papers.arxiv_2311_16986.decayingEffects_wellPosed`.
  - `Papers.arxiv_2311_16986.withinGroupField`,
    `Papers.arxiv_2311_16986.tendsto_decayingEffectsField_withinGroup`,
    `Papers.arxiv_2311_16986.decayingEffects_threePop_witness`.

## Source correspondence

- `Multi-population-v2.tex`, Section 4:
  - Population-level Wasserstein similarity functional (line 552): `popSimilarityKernel`,
    `popSimilarityKernel_def`, `popSimilarityKernel_self`, `popSimilarityKernel_comm`.
  - Identity-invariant ODE system `\eqref{multi-p-invar}` (lines 555--565):
    `identityInvariantNorm`, `identityInvariantField`, `identityInvariantField_eq_group_sum`,
    `identityInvariant_wellPosed`, `identityInvariant_const_wellPosed`,
    `identityInvariant_escape_of_beta_gt_one`, `identityInvariant_escape_of_strictAnti_beta`.
  - Example 4.1 (`\label{in-group-fav}`, In-Group Favoritism, lines 567--584):
    `inGroupFavoritismKernel`, `inGroupFavoritismKernel_self`, `inGroupFavoritismKernel_mem`,
    `inGroupFavoritismKernel_anti_gamma`, `inGroupFavoritism_wellPosed`.
  - Example 4.2 (Asymmetric Group Bias, lines 585--602): `asymmetricGroupBiasWeight`,
    `asymmetricGroupBiasWeight_self`, `asymmetricGroupBiasWeight_nonreciprocal`,
    `asymmetricGroupBias_wellPosed`, `identityInvariant_asymmetric_fin4_witness`.
- Subsection 7.1 (`\label{sec:4}`, Decaying Effects, lines 1158--1174):
  - Time-decaying population kernel and dynamics: `decayingEffectsWeight`,
    `decayingEffectsNorm`, `decayingEffectsField`, `decayingEffectsWeight_self`,
    `decayingEffectsWeight_antitone`, `tendsto_decayingEffectsWeight_zero`,
    `decayingEffects_wellPosed`.
  - Asymptotic reversion to original social identities and 3-population witness:
    `withinGroupField`, `tendsto_decayingEffectsField_withinGroup`,
    `decayingEffects_threePop_witness`.

## Formalization Notes

- In `arXiv:2311.16986v1`, Section 4, `\eqref{multi-p-invar}` includes the
  time-dependent factor $\beta_i(t)$ in the numerator while omitting $\beta_i(t)$ from the
  normalization constant $Z_\beta$, and states without range bounds on $\beta_i(t)$ that
  well-definiteness (and $\Omega^N = [-1, 1]^N$ invariance) follows from the autonomous result
  `\label{pro-well-pose-multi-iso-ODE}`. When $\beta_i(t)$ exceeds $1$ — even for a smooth,
  strictly decreasing positive decaying factor $\beta_1(t) = 2 e^{-t} \to 0$ with all standing
  assumptions satisfied ($\alpha_1 = 1 \in [0, 1]$, $\mu_0 = \delta_0$, $K_d \equiv 1$,
  $\kappa_d \equiv 1$, $X_0 = 1 \in [-1, 1]$) — solutions escape $\Omega^N$
  (`identityInvariant_escape_of_beta_gt_one`, `identityInvariant_escape_of_strictAnti_beta`).
  `identityInvariant_wellPosed` imposes measurable $\beta_i(t) \in [0, 1]$.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_16986

/-! ## 1. Population Similarity Functional and Identity-Invariant Multi-Population Model -/

section IdentityInvariantModel

/-- Population-level Wasserstein similarity functional
$K(\mu, \nu, \sigma) = K_d(W_p(\mu, \nu), \sigma)$. -/
noncomputable def popSimilarityKernel (p : ℝ≥0∞) (K_d : ℝ → ℝ → ℝ)
    (μ ν : Measure ℝ) (σ : ℝ) : ℝ :=
  K_d (multiPopDist p μ ν) σ

/-- Definitional unfolding of `popSimilarityKernel`. -/
theorem popSimilarityKernel_def (p : ℝ≥0∞) (K_d : ℝ → ℝ → ℝ)
    (μ ν : Measure ℝ) (σ : ℝ) :
    popSimilarityKernel p K_d μ ν σ = K_d (multiPopDist p μ ν) σ := by
  rfl

/-- Self-similarity evaluation: `popSimilarityKernel p K_d μ μ σ = K_d 0 σ`. -/
@[simp, grind =]
theorem popSimilarityKernel_self (p : ℝ≥0∞) (K_d : ℝ → ℝ → ℝ)
    (μ : Measure ℝ) (σ : ℝ) :
    popSimilarityKernel p K_d μ μ σ = K_d 0 σ := by
  simp [popSimilarityKernel_def, multiPopDist_def]

/-- Symmetry of `popSimilarityKernel` in the two population distributions `μ` and `ν`. -/
theorem popSimilarityKernel_comm (p : ℝ≥0∞) (K_d : ℝ → ℝ → ℝ)
    (μ ν : Measure ℝ) (σ : ℝ) :
    popSimilarityKernel p K_d μ ν σ = popSimilarityKernel p K_d ν μ σ := by
  simp [popSimilarityKernel_def, multiPopDist_def, TauCeti.wassersteinEDist_comm measurable_edist]

/-- Normalization factor
$Z_\beta = \sum_{j=1}^N K(\mu_0^{\Lambda(i)}, \mu_0^{\Lambda(j)}, \sigma_i)
\kappa_d(X^i, X^j, \varepsilon_i)$
of the identity-invariant multi-population model. -/
noncomputable def identityInvariantNorm (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (μ₀ : Fin P → Measure ℝ) (K_d : ℝ → ℝ → ℝ) (σ ε : Fin N → ℝ)
    (κ_d : ℝ → ℝ → ℝ → ℝ) (X : Fin N → ℝ) (i : Fin N) : ℝ :=
  consensusNorm (fun Z r j ↦
    popSimilarityKernel p K_d (μ₀ (grp r)) (μ₀ (grp j)) (σ r) * κ_d (Z r) (Z j) (ε r)) X i

/-- Non-autonomous vector field of the identity-invariant multi-population opinion dynamics model
with time-varying interaction scaling `β : ℝ → Fin N → ℝ`. -/
noncomputable def identityInvariantField (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (μ₀ : Fin P → Measure ℝ) (K_d : ℝ → ℝ → ℝ) (α : Fin N → ℝ) (β : ℝ → Fin N → ℝ)
    (σ ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (X : Fin N → ℝ) : Fin N → ℝ :=
  nonautConsensusField α β (fun _ Z r j ↦
    popSimilarityKernel p K_d (μ₀ (grp r)) (μ₀ (grp j)) (σ r) * κ_d (Z r) (Z j) (ε r)) t X

/-- Definitional unfolding of `identityInvariantNorm`. -/
theorem identityInvariantNorm_def (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (μ₀ : Fin P → Measure ℝ) (K_d : ℝ → ℝ → ℝ) (σ ε : Fin N → ℝ)
    (κ_d : ℝ → ℝ → ℝ → ℝ) (X : Fin N → ℝ) (i : Fin N) :
    identityInvariantNorm p grp μ₀ K_d σ ε κ_d X i =
      ∑ j : Fin N,
        popSimilarityKernel p K_d (μ₀ (grp i)) (μ₀ (grp j)) (σ i) * κ_d (X i) (X j) (ε i) := by
  rw [identityInvariantNorm, consensusNorm_def]

/-- Definitional unfolding of `identityInvariantField`. -/
theorem identityInvariantField_def (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (μ₀ : Fin P → Measure ℝ) (K_d : ℝ → ℝ → ℝ) (α : Fin N → ℝ) (β : ℝ → Fin N → ℝ)
    (σ ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (X : Fin N → ℝ) (i : Fin N) :
    identityInvariantField p grp μ₀ K_d α β σ ε κ_d t X i =
      -α i * X i + β t i * (α i / identityInvariantNorm p grp μ₀ K_d σ ε κ_d X i) *
        ∑ j : Fin N,
          popSimilarityKernel p K_d (μ₀ (grp i)) (μ₀ (grp j)) (σ i) *
            κ_d (X i) (X j) (ε i) * X j := by
  rw [identityInvariantField, nonautConsensusField_def, identityInvariantNorm, consensusNorm_def,
    nonautConsensusNorm_def]

/-- **Partition-grouped sum identity for the identity-invariant model.**
Grouping the weighted interaction sum by sub-populations `k : Fin P` writes the vector field as a
sum of inter-group similarity weights multiplied by within-group opinion sums over
`{j : Fin N | grp j = k}`. -/
theorem identityInvariantField_eq_group_sum (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (μ₀ : Fin P → Measure ℝ) (K_d : ℝ → ℝ → ℝ) (α : Fin N → ℝ) (β : ℝ → Fin N → ℝ)
    (σ ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (X : Fin N → ℝ) (i : Fin N) :
    identityInvariantField p grp μ₀ K_d α β σ ε κ_d t X i =
      -α i * X i + (α i / identityInvariantNorm p grp μ₀ K_d σ ε κ_d X i) *
        ∑ k : Fin P, β t i * popSimilarityKernel p K_d (μ₀ (grp i)) (μ₀ k) (σ i) *
          ∑ j ∈ Finset.univ.filter (fun j ↦ grp j = k), κ_d (X i) (X j) (ε i) * X j := by
  classical
  have hsum :
      ∑ k : Fin P, β t i * popSimilarityKernel p K_d (μ₀ (grp i)) (μ₀ k) (σ i) *
          ∑ j ∈ Finset.univ.filter (fun j ↦ grp j = k), κ_d (X i) (X j) (ε i) * X j =
        β t i * ∑ j : Fin N,
          popSimilarityKernel p K_d (μ₀ (grp i)) (μ₀ (grp j)) (σ i) *
            κ_d (X i) (X j) (ε i) * X j := by
    have hinner : ∀ k : Fin P,
        β t i * popSimilarityKernel p K_d (μ₀ (grp i)) (μ₀ k) (σ i) *
            ∑ j ∈ Finset.univ.filter (fun j ↦ grp j = k), κ_d (X i) (X j) (ε i) * X j =
          ∑ j ∈ Finset.univ.filter (fun j ↦ grp j = k),
            β t i * (popSimilarityKernel p K_d (μ₀ (grp i)) (μ₀ (grp j)) (σ i) *
              κ_d (X i) (X j) (ε i) * X j) := fun k ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [(Finset.mem_filter.mp hj).2]
      ring
    simp_rw [hinner]
    rw [Finset.sum_fiberwise (Finset.univ : Finset (Fin N)) grp
      (fun j ↦ β t i * (popSimilarityKernel p K_d (μ₀ (grp i)) (μ₀ (grp j)) (σ i) *
        κ_d (X i) (X j) (ε i) * X j)), ← Finset.mul_sum]
  rw [identityInvariantField_def, hsum]
  ring

/-- **Global non-autonomous Filippov well-posedness and $\Omega^N$ invariance for the
identity-invariant multi-population model.**
When `0 ≤ α i`, each `β · i` is measurable with values in `[0, 1]`, inter-group similarity weights
are nonnegative with uniform diagonal lower bound `δK ≤ K_d 0 (σ i)` (`0 < δK`), and each local
kernel `κ_d (·, ·, ε i)` is piecewise continuous and nonnegative with diagonal lower bound
`δ₀ ≤ κ_d x x (ε i)` (`0 < δ₀`) on `opinionSpace = [-1, 1]`, for every `X₀ ∈ opinionCube N`:
1. there exists a global non-autonomous Filippov solution `X` on `[0, ∞)` with `X 0 = X₀`,
   `X t ∈ opinionCube N`, and `δK * δ₀ ≤ identityInvariantNorm p grp μ₀ K_d σ ε κ_d (X t) i`; and
2. every non-autonomous Filippov solution starting in `opinionCube N` stays in `opinionCube N` for
   all `t ≥ 0`. -/
theorem identityInvariant_wellPosed (p : ℝ≥0∞) {N P : ℕ} [NeZero N] (grp : Fin N → Fin P)
    (μ₀ : Fin P → Measure ℝ) (K_d : ℝ → ℝ → ℝ)
    {α : Fin N → ℝ} {β : ℝ → Fin N → ℝ} {σ ε : Fin N → ℝ} {κ_d : ℝ → ℝ → ℝ → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ_meas : ∀ i, Measurable (fun t ↦ β t i))
    (hβ_mem : ∀ t i, β t i ∈ Set.Icc 0 1)
    (hK_nonneg : ∀ i k, 0 ≤ popSimilarityKernel p K_d (μ₀ (grp i)) (μ₀ k) (σ i))
    {δK : ℝ} (hδK : 0 < δK) (hK_diag : ∀ i, δK ≤ K_d 0 (σ i))
    (hκ_pc : ∀ i, IsPiecewiseContinuous (fun q : ℝ × ℝ ↦ κ_d q.1 q.2 (ε i)))
    (hκ_nonneg : ∀ i x y, 0 ≤ κ_d x y (ε i))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hκ_diag : ∀ i, ∀ x ∈ opinionSpace, δ₀ ≤ κ_d x x (ε i))
    {X₀ : Fin N → ℝ} (hX₀ : X₀ ∈ opinionCube N) :
    (∃ X : ℝ → Fin N → ℝ, X 0 = X₀ ∧
      IsNonautFilippovSolution (identityInvariantField p grp μ₀ K_d α β σ ε κ_d) 0 X ∧
      (∀ t ≥ 0, X t ∈ opinionCube N) ∧
      (∀ t ≥ 0, ∀ i, δK * δ₀ ≤ identityInvariantNorm p grp μ₀ K_d σ ε κ_d (X t) i)) ∧
    (∀ Y : ℝ → Fin N → ℝ, Y 0 ∈ opinionCube N →
      IsNonautFilippovSolution (identityInvariantField p grp μ₀ K_d α β σ ε κ_d) 0 Y →
      ∀ t ≥ 0, Y t ∈ opinionCube N) := by
  let W : ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ := fun _ Z i j ↦
    popSimilarityKernel p K_d (μ₀ (grp i)) (μ₀ (grp j)) (σ i) * κ_d (Z i) (Z j) (ε i)
  have hW_meas : ∀ i j, Measurable (Function.uncurry fun t Z ↦ W t Z i j) := fun i j ↦ by
    have hcomp : Measurable ((fun q : ℝ × ℝ ↦ κ_d q.1 q.2 (ε i)) ∘
        fun q : ℝ × (Fin N → ℝ) ↦ (q.2 i, q.2 j)) :=
      (isPiecewiseContinuous_iff.mp (hκ_pc i)).1.comp
        (((measurable_pi_apply i).comp measurable_snd).prodMk
          ((measurable_pi_apply j).comp measurable_snd))
    exact measurable_const.mul hcomp
  have hW_nn : ∀ t Z i j, 0 ≤ W t Z i j := fun _ Z i j ↦
    mul_nonneg (hK_nonneg i (grp j)) (hκ_nonneg i (Z i) (Z j))
  have hW_diag : ∀ T > 0, ∃ δ > 0, ∀ t ∈ Set.Icc 0 T, ∀ Z ∈ opinionCube N, ∀ i,
      δ ≤ W t Z i i := fun _ _ ↦ by
    refine ⟨δK * δ₀, mul_pos hδK hδ₀, fun _ _ Z hZ i ↦ ?_⟩
    dsimp only [W]
    rw [popSimilarityKernel_self]
    exact mul_le_mul (hK_diag i) (hκ_diag i (Z i) (mem_opinionCube_iff.mp hZ i))
      hδ₀.le ((hδK.le).trans (hK_diag i))
  obtain ⟨X, hX0, hXsol, hXcube, _⟩ :=
    exists_global_nonautFilippovSolution_consensusField hα hβ_meas hβ_mem hW_meas hW_nn hW_diag hX₀
  have hnorm_ge : ∀ t ≥ 0, ∀ i, δK * δ₀ ≤ identityInvariantNorm p grp μ₀ K_d σ ε κ_d (X t) i := by
    intro t ht i
    rw [identityInvariantNorm_def]
    have hdiag : δK * δ₀ ≤
        popSimilarityKernel p K_d (μ₀ (grp i)) (μ₀ (grp i)) (σ i) * κ_d (X t i) (X t i) (ε i) := by
      rw [popSimilarityKernel_self]
      exact mul_le_mul (hK_diag i) (hκ_diag i (X t i) (mem_opinionCube_iff.mp (hXcube t ht) i))
        hδ₀.le ((hδK.le).trans (hK_diag i))
    exact hdiag.trans (Finset.single_le_sum (fun j _ ↦ hW_nn t (X t) i j) (Finset.mem_univ i))
  exact ⟨⟨X, hX0, hXsol, hXcube, hnorm_ge⟩, fun Y hY0 hYsol ↦
    opinionCube_invariant_of_nonautFilippovSolution_consensusField hα hβ_mem hW_nn hY0 hYsol⟩

/-- **Autonomous well-posedness and convex-hull monotonicity for `β ≡ 1`.**
When the time-decaying scaling is constantly `1`, the identity-invariant system defines an
autonomous Filippov flow on `opinionCube N` whose coordinatewise minimum `sMin ∘ X` is monotone
nondecreasing and coordinatewise maximum `sMax ∘ X` is antitone nonincreasing on `[0, ∞)`. -/
theorem identityInvariant_const_wellPosed (p : ℝ≥0∞) {N P : ℕ} [NeZero N] (grp : Fin N → Fin P)
    (μ₀ : Fin P → Measure ℝ) (K_d : ℝ → ℝ → ℝ)
    {α σ ε : Fin N → ℝ} {κ_d : ℝ → ℝ → ℝ → ℝ}
    (hα : ∀ i, 0 ≤ α i)
    (hK_nonneg : ∀ i k, 0 ≤ popSimilarityKernel p K_d (μ₀ (grp i)) (μ₀ k) (σ i))
    {δK : ℝ} (hδK : 0 < δK) (hK_diag : ∀ i, δK ≤ K_d 0 (σ i))
    (hκ_pc : ∀ i, IsPiecewiseContinuous (fun q : ℝ × ℝ ↦ κ_d q.1 q.2 (ε i)))
    (hκ_nonneg : ∀ i x y, 0 ≤ κ_d x y (ε i))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hκ_diag : ∀ i, ∀ x ∈ opinionSpace, δ₀ ≤ κ_d x x (ε i))
    {X₀ : Fin N → ℝ} (hX₀ : X₀ ∈ opinionCube N) :
    (∃ X : ℝ → Fin N → ℝ, X 0 = X₀ ∧
      IsFilippovSolution (identityInvariantField p grp μ₀ K_d α (fun _ _ ↦ 1) σ ε κ_d 0) 0 X ∧
      (∀ t ≥ 0, X t ∈ opinionCube N) ∧
      (∀ t ≥ 0, ∀ i, δK * δ₀ ≤ identityInvariantNorm p grp μ₀ K_d σ ε κ_d (X t) i) ∧
      MonotoneOn (sMin ∘ X) (Set.Ici 0) ∧
      AntitoneOn (sMax ∘ X) (Set.Ici 0)) ∧
    (∀ Y : ℝ → Fin N → ℝ, Y 0 ∈ opinionCube N →
      IsFilippovSolution (identityInvariantField p grp μ₀ K_d α (fun _ _ ↦ 1) σ ε κ_d 0) 0 Y →
      ∀ t ≥ 0, Y t ∈ opinionCube N) := by
  let W₀ : (Fin N → ℝ) → Fin N → Fin N → ℝ := fun Z i j ↦
    popSimilarityKernel p K_d (μ₀ (grp i)) (μ₀ (grp j)) (σ i) * κ_d (Z i) (Z j) (ε i)
  have hF_eq :
      identityInvariantField p grp μ₀ K_d α (fun _ _ ↦ 1) σ ε κ_d 0 = consensusField α W₀ := by
    ext Z i
    simp [identityInvariantField_def, identityInvariantNorm_def, consensusField_def,
      consensusNorm_def, W₀]
  have hnorm_eq : identityInvariantNorm p grp μ₀ K_d σ ε κ_d = consensusNorm W₀ := by
    ext Z i
    simp [identityInvariantNorm_def, consensusNorm_def, W₀]
  have hW_meas : ∀ i j, Measurable (fun Z ↦ W₀ Z i j) := fun i j ↦ by
    have hcomp : Measurable ((fun q : ℝ × ℝ ↦ κ_d q.1 q.2 (ε i)) ∘
        fun Z : Fin N → ℝ ↦ (Z i, Z j)) :=
      (isPiecewiseContinuous_iff.mp (hκ_pc i)).1.comp
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    exact measurable_const.mul hcomp
  have hW_nn : ∀ Z i j, 0 ≤ W₀ Z i j := fun Z i j ↦
    mul_nonneg (hK_nonneg i (grp j)) (hκ_nonneg i (Z i) (Z j))
  have hW_diag : ∀ Z ∈ opinionCube N, ∀ i, δK * δ₀ ≤ W₀ Z i i := fun Z hZ i ↦ by
    dsimp only [W₀]
    rw [popSimilarityKernel_self]
    exact mul_le_mul (hK_diag i) (hκ_diag i (Z i) (mem_opinionCube_iff.mp hZ i))
      hδ₀.le ((hδK.le).trans (hK_diag i))
  rw [hF_eq, hnorm_eq]
  exact ⟨exists_global_filippovSolution_consensusField hα hW_meas hW_nn (mul_pos hδK hδ₀) hW_diag
      hX₀,
    fun Y hY0 hYsol ↦ opinionCube_invariant_of_filippovSolution_consensusField hα hW_nn hY0 hYsol⟩

/-- **Sharpness of `β ≤ 1` for $\Omega^N$ invariance.**
When `β ≡ 2 > 1` with `N = 1`, `P = 1`, `α = ![1]`, `K_d ≡ 1`, `κ_d ≡ 1`, and
`X₀ = ![1] ∈ opinionCube 1`, the explicit trajectory `X t = ![exp t]` is a global
Filippov (in fact classical smooth) solution of `identityInvariantField` that strictly leaves
`opinionCube 1` for every `t > 0`. -/
theorem identityInvariant_escape_of_beta_gt_one :
    let grp : Fin 1 → Fin 1 := fun _ ↦ 0
    let μ₀ : Fin 1 → Measure ℝ := fun _ ↦ Measure.dirac 0
    let K_d : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let α : Fin 1 → ℝ := ![1]
    let β : ℝ → Fin 1 → ℝ := fun _ _ ↦ 2
    let σ : Fin 1 → ℝ := ![1]
    let ε : Fin 1 → ℝ := ![1]
    let κ_d : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 1
    let X : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.exp t
    X 0 ∈ opinionCube 1 ∧
      IsNonautFilippovSolution (identityInvariantField 1 grp μ₀ K_d α β σ ε κ_d) 0 X ∧
      ∀ t > 0, X t ∉ opinionCube 1 := by
  intro grp μ₀ K_d α β σ ε κ_d X
  let F := identityInvariantField 1 grp μ₀ K_d α β σ ε κ_d
  have hF_eq : F = fun _ Z _ ↦ Z 0 := by
    ext t Z i
    fin_cases i
    simp [F, identityInvariantField_def, identityInvariantNorm_def, popSimilarityKernel_def,
      K_d, κ_d, α, β]
    ring
  have hF_cont : Continuous (Function.uncurry F) := by
    rw [hF_eq]
    exact continuous_pi fun _ ↦ (continuous_apply 0).comp continuous_snd
  have hX_cont : Continuous X :=
    continuous_pi fun _ ↦ Real.continuous_exp
  have hX_deriv : ∀ t : ℝ, HasDerivAt X (F t (X t)) t := fun t ↦ by
    rw [hF_eq]
    exact hasDerivAt_pi.mpr fun _ ↦ Real.hasDerivAt_exp t
  have hX_sol : IsNonautFilippovSolution F 0 X := by
    refine ⟨hF_cont.measurable, ODE.isNonautDiffInclusionSolFrom_iff.mpr
      ⟨hX_cont.continuousOn, fun T _ ↦ ODE.isNonautDiffInclusionSolOn_iff.mpr
        ⟨fun t ↦ F t (X t), ?_, fun t _ ↦ ?_, ?_⟩⟩⟩
    · exact (hF_cont.comp (continuous_id.prodMk hX_cont)).intervalIntegrable 0 T
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
        (fun s _ ↦ hX_deriv s)
        ((hF_cont.comp (continuous_id.prodMk hX_cont)).intervalIntegrable 0 t)
      ext i
      have hftc_i := congrFun hftc i
      simp only [Pi.sub_apply, Pi.add_apply] at hftc_i ⊢
      linarith
    · refine Eventually.of_forall fun s ↦ ?_
      refine ⟨timeAugmentedField F (s, X s), ?_, by rw [timeAugmentedField_def]⟩
      have haug_cont : ContinuousAt (timeAugmentedField F) (s, X s) := by
        have haug_eq : timeAugmentedField F = fun p : ℝ × (Fin 1 → ℝ) ↦ ((1 : ℝ), F p.1 p.2) := by
          ext p <;> simp [timeAugmentedField_def]
        rw [haug_eq]
        exact continuousAt_const.prodMk (hF_cont.continuousAt)
      rw [filippovConvexification_eq_singleton_of_continuousAt haug_cont, Set.mem_singleton_iff]
  have hX0 : X 0 ∈ opinionCube 1 := fun _ ↦ ⟨by norm_num [X], by norm_num [X]⟩
  refine ⟨hX0, hX_sol, fun t ht hmem ↦ ?_⟩
  have hlt : (1 : ℝ) < Real.exp t := Real.one_lt_exp_iff.mpr ht
  have hle : X t 0 ≤ 1 := (mem_opinionCube_iff.mp hmem 0).2
  change Real.exp t ≤ 1 at hle
  linarith

/-- **Escape from $\Omega^N$ under a smooth, strictly decreasing positive decaying factor
$\beta(t) = 2 e^{-t} \to 0$ when $\beta(0) > 1$.**
With `N = 1`, `P = 1`, `α = ![1] ∈ [0, 1]`, `μ₀ 0 = Measure.dirac 0` supported in `opinionSpace`,
`K_d ≡ 1`, `κ_d ≡ 1`, `X₀ = ![1] ∈ opinionCube 1`, and strictly decreasing positive decaying
factor `β t 0 = 2 * exp (-t)` (`β t 0 → 0` as `t → ∞`), the closed-form trajectory
`X t = ![exp (2 * (1 - exp (-t)) - t)]` is a global non-autonomous Filippov solution starting in
`opinionCube 1` that strictly leaves `opinionCube 1` at `t₁ = log (3 / 2) > 0`. -/
theorem identityInvariant_escape_of_strictAnti_beta :
    let grp : Fin 1 → Fin 1 := fun _ ↦ 0
    let μ₀ : Fin 1 → Measure ℝ := fun _ ↦ Measure.dirac 0
    let K_d : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let α : Fin 1 → ℝ := ![1]
    let β : ℝ → Fin 1 → ℝ := fun t _ ↦ 2 * Real.exp (-t)
    let σ : Fin 1 → ℝ := ![1]
    let ε : Fin 1 → ℝ := ![1]
    let κ_d : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 1
    let X : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.exp (2 * (1 - Real.exp (-t)) - t)
    let t₁ : ℝ := Real.log (3 / 2)
    (∀ t, 0 < β t 0) ∧
      StrictAnti (fun t ↦ β t 0) ∧
      Tendsto (fun t ↦ β t 0) atTop (𝓝 0) ∧
      X 0 ∈ opinionCube 1 ∧
      IsNonautFilippovSolution (identityInvariantField 1 grp μ₀ K_d α β σ ε κ_d) 0 X ∧
      0 < t₁ ∧ X t₁ ∉ opinionCube 1 := by
  intro grp μ₀ K_d α β σ ε κ_d X t₁
  let F := identityInvariantField 1 grp μ₀ K_d α β σ ε κ_d
  have hF_eq : F = fun t Z _ ↦ (2 * Real.exp (-t) - 1) * Z 0 := by
    ext t Z i
    fin_cases i
    simp [F, identityInvariantField_def, identityInvariantNorm_def, popSimilarityKernel_def,
      K_d, κ_d, α, β]
    ring
  have hF_cont : Continuous (Function.uncurry F) := by
    rw [hF_eq]
    refine continuous_pi fun _ ↦ ?_
    exact (((continuous_const.mul (Real.continuous_exp.comp
      (continuous_fst.neg))).sub continuous_const).mul ((continuous_apply 0).comp continuous_snd))
  have hX_cont : Continuous X :=
    continuous_pi fun _ ↦ by dsimp only [X]; fun_prop
  have hX_deriv : ∀ t : ℝ, HasDerivAt X (F t (X t)) t := fun t ↦ by
    rw [hF_eq]
    refine hasDerivAt_pi.mpr fun _ ↦ ?_
    have hg : HasDerivAt (fun s : ℝ ↦ 2 * (1 - Real.exp (-s)) - s)
        (2 * Real.exp (-t) - 1) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_neg t).exp).congr_deriv (by ring)
      exact ((h1.const_mul 2).sub (hasDerivAt_id t)).congr_deriv (by ring)
    exact hg.exp.congr_deriv (by dsimp only [X]; ring)
  have hX_sol : IsNonautFilippovSolution F 0 X := by
    refine ⟨hF_cont.measurable, ODE.isNonautDiffInclusionSolFrom_iff.mpr
      ⟨hX_cont.continuousOn, fun T _ ↦ ODE.isNonautDiffInclusionSolOn_iff.mpr
        ⟨fun t ↦ F t (X t),
          (hF_cont.comp (continuous_id.prodMk hX_cont)).intervalIntegrable 0 T,
          fun t _ ↦ ?_, ?_⟩⟩⟩
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
        (fun s _ ↦ hX_deriv s)
        ((hF_cont.comp (continuous_id.prodMk hX_cont)).intervalIntegrable 0 t)
      ext i
      have hftc_i := congrFun hftc i
      simp only [Pi.sub_apply, Pi.add_apply] at hftc_i ⊢
      linarith
    · refine Eventually.of_forall fun s ↦ ?_
      refine ⟨timeAugmentedField F (s, X s), ?_, by rw [timeAugmentedField_def]⟩
      have haug_cont : ContinuousAt (timeAugmentedField F) (s, X s) := by
        have haug_eq : timeAugmentedField F = fun p : ℝ × (Fin 1 → ℝ) ↦ ((1 : ℝ), F p.1 p.2) := by
          ext p <;> simp [timeAugmentedField_def]
        rw [haug_eq]
        exact continuousAt_const.prodMk hF_cont.continuousAt
      rw [filippovConvexification_eq_singleton_of_continuousAt haug_cont, Set.mem_singleton_iff]
  have hβ_pos : ∀ t, 0 < β t 0 := fun t ↦ by dsimp only [β]; positivity
  have hβ_anti : StrictAnti (fun t ↦ β t 0) := fun a b hab ↦ by
    dsimp only [β]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg hab)) zero_lt_two
  have hβ_lim : Tendsto (fun t ↦ β t 0) atTop (𝓝 0) := by
    simpa [β] using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 2
  have hX0 : X 0 ∈ opinionCube 1 := fun _ ↦ ⟨by norm_num [X], by norm_num [X]⟩
  have ht₁_pos : 0 < t₁ := Real.log_pos (by norm_num)
  have ht₁_le : t₁ ≤ 1 / 2 :=
    (Real.log_le_iff_le_exp (by norm_num)).mpr
      (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)])
  have hexp_t₁ : Real.exp (-t₁) = 2 / 3 := by
    dsimp only [t₁]
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  refine ⟨hβ_pos, hβ_anti, hβ_lim, hX0, hX_sol, ht₁_pos, fun hmem ↦ ?_⟩
  have hle : X t₁ 0 ≤ 1 := (mem_opinionCube_iff.mp hmem 0).2
  have hgt : (1 : ℝ) < X t₁ 0 := by
    dsimp only [X]
    rw [hexp_t₁]
    exact Real.one_lt_exp_iff.mpr (by linarith)
  linarith

end IdentityInvariantModel

/-! ## 2. In-Group Favoritism and Asymmetric Group Bias -/

section BiasExamples

/-- In-group favoritism population-similarity kernel:
$K(\mu, \nu, \sigma) = \exp(-\Gamma W_p(\mu, \nu))$ if $W_p(\mu, \nu) \le \sigma$, and $0$
otherwise. -/
noncomputable def inGroupFavoritismKernel (p : ℝ≥0∞) (Γ : ℝ)
    (μ ν : Measure ℝ) (σ : ℝ) : ℝ :=
  if multiPopDist p μ ν ≤ σ then Real.exp (-Γ * multiPopDist p μ ν) else 0

/-- Definitional unfolding of `inGroupFavoritismKernel`. -/
theorem inGroupFavoritismKernel_def (p : ℝ≥0∞) (Γ : ℝ) (μ ν : Measure ℝ) (σ : ℝ) :
    inGroupFavoritismKernel p Γ μ ν σ =
      if multiPopDist p μ ν ≤ σ then Real.exp (-Γ * multiPopDist p μ ν) else 0 := by
  rfl

/-- Agreement with `popSimilarityKernel` when `K_d w s := if w ≤ s then exp (-Γ * w) else 0`. -/
theorem inGroupFavoritismKernel_eq_popSimilarityKernel (p : ℝ≥0∞) (Γ : ℝ)
    (μ ν : Measure ℝ) (σ : ℝ) :
    inGroupFavoritismKernel p Γ μ ν σ =
      popSimilarityKernel p (fun w s ↦ if w ≤ s then Real.exp (-Γ * w) else 0) μ ν σ := by
  rfl

/-- Nonnegativity of `inGroupFavoritismKernel` for arbitrary parameters. -/
theorem inGroupFavoritismKernel_nonneg (p : ℝ≥0∞) (Γ : ℝ) (μ ν : Measure ℝ) (σ : ℝ) :
    0 ≤ inGroupFavoritismKernel p Γ μ ν σ := by
  rw [inGroupFavoritismKernel_def]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- On identical populations `μ = ν`, `inGroupFavoritismKernel p Γ μ μ σ = 1` whenever `0 ≤ σ`. -/
@[simp, grind =]
theorem inGroupFavoritismKernel_self (p : ℝ≥0∞) (Γ : ℝ) (μ : Measure ℝ)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    inGroupFavoritismKernel p Γ μ μ σ = 1 := by
  simp [inGroupFavoritismKernel_def, multiPopDist_def, hσ]

/-- When `0 ≤ Γ`, `inGroupFavoritismKernel p Γ μ ν σ` takes values in `[0, 1]`. -/
theorem inGroupFavoritismKernel_mem (p : ℝ≥0∞) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (μ ν : Measure ℝ) (σ : ℝ) :
    inGroupFavoritismKernel p Γ μ ν σ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨inGroupFavoritismKernel_nonneg p Γ μ ν σ, ?_⟩
  rw [inGroupFavoritismKernel_def]
  split_ifs
  · have hdist : 0 ≤ multiPopDist p μ ν := by
      rw [multiPopDist_def]; exact ENNReal.toReal_nonneg
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  · exact zero_le_one

/-- Increasing the bias exponent `Γ` decreases inter-group interaction weights:
if `Γ₁ ≤ Γ₂`, then `inGroupFavoritismKernel p Γ₂ μ ν σ ≤ inGroupFavoritismKernel p Γ₁ μ ν σ`. -/
theorem inGroupFavoritismKernel_anti_gamma (p : ℝ≥0∞) {Γ₁ Γ₂ : ℝ} (hΓ : Γ₁ ≤ Γ₂)
    (μ ν : Measure ℝ) (σ : ℝ) :
    inGroupFavoritismKernel p Γ₂ μ ν σ ≤ inGroupFavoritismKernel p Γ₁ μ ν σ := by
  rw [inGroupFavoritismKernel_def, inGroupFavoritismKernel_def]
  split_ifs
  · have hdist : 0 ≤ multiPopDist p μ ν := by
      rw [multiPopDist_def]; exact ENNReal.toReal_nonneg
    exact Real.exp_le_exp.mpr (by nlinarith)
  · exact le_rfl

/-- **Global non-autonomous Filippov well-posedness and $\Omega^N$ invariance for the in-group
favoritism model.** -/
theorem inGroupFavoritism_wellPosed (p : ℝ≥0∞) {N P : ℕ} [NeZero N] (grp : Fin N → Fin P)
    (μ₀ : Fin P → Measure ℝ) (Γ : ℝ)
    {α : Fin N → ℝ} {β : ℝ → Fin N → ℝ} {σ ε : Fin N → ℝ} {κ_d : ℝ → ℝ → ℝ → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ_meas : ∀ i, Measurable (fun t ↦ β t i))
    (hβ_mem : ∀ t i, β t i ∈ Set.Icc 0 1) (hσ : ∀ i, 0 ≤ σ i)
    (hκ_pc : ∀ i, IsPiecewiseContinuous (fun q : ℝ × ℝ ↦ κ_d q.1 q.2 (ε i)))
    (hκ_nonneg : ∀ i x y, 0 ≤ κ_d x y (ε i))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hκ_diag : ∀ i, ∀ x ∈ opinionSpace, δ₀ ≤ κ_d x x (ε i))
    {X₀ : Fin N → ℝ} (hX₀ : X₀ ∈ opinionCube N) :
    let K_d : ℝ → ℝ → ℝ := fun w s ↦ if w ≤ s then Real.exp (-Γ * w) else 0
    (∃ X : ℝ → Fin N → ℝ, X 0 = X₀ ∧
      IsNonautFilippovSolution (identityInvariantField p grp μ₀ K_d α β σ ε κ_d) 0 X ∧
      (∀ t ≥ 0, X t ∈ opinionCube N) ∧
      (∀ t ≥ 0, ∀ i, δ₀ ≤ identityInvariantNorm p grp μ₀ K_d σ ε κ_d (X t) i)) ∧
    (∀ Y : ℝ → Fin N → ℝ, Y 0 ∈ opinionCube N →
      IsNonautFilippovSolution (identityInvariantField p grp μ₀ K_d α β σ ε κ_d) 0 Y →
      ∀ t ≥ 0, Y t ∈ opinionCube N) := by
  intro K_d
  have hK_nn : ∀ i k, 0 ≤ popSimilarityKernel p K_d (μ₀ (grp i)) (μ₀ k) (σ i) := fun i k ↦ by
    change 0 ≤ inGroupFavoritismKernel p Γ (μ₀ (grp i)) (μ₀ k) (σ i)
    exact inGroupFavoritismKernel_nonneg p Γ (μ₀ (grp i)) (μ₀ k) (σ i)
  have hK_diag : ∀ i, (1 : ℝ) ≤ K_d 0 (σ i) := fun i ↦ by
    simp [K_d, hσ i]
  simpa only [one_mul] using identityInvariant_wellPosed p grp μ₀ K_d hα hβ_meas hβ_mem
    hK_nn zero_lt_one hK_diag hκ_pc hκ_nonneg hδ₀ hκ_diag hX₀

/-- Asymmetric group bias population weight for privileged sub-populations `priv : Set (Fin P)`:
within-group pairs `(g₁ = g₂)` receive weight `1`, privileged groups `g₁ ∈ priv` interact
with out-group `g₂` via `inGroupFavoritismKernel`, and unprivileged groups `g₁ ∉ priv` assign
zero out-group weight. -/
noncomputable def asymmetricGroupBiasWeight (p : ℝ≥0∞) {P : ℕ} (priv : Set (Fin P))
    (Γ : ℝ) (μ₀ : Fin P → Measure ℝ) (g₁ g₂ : Fin P) (σ : ℝ) : ℝ := by
  classical
  exact if g₁ = g₂ then 1
    else if g₁ ∈ priv then inGroupFavoritismKernel p Γ (μ₀ g₁) (μ₀ g₂) σ else 0

/-- Definitional unfolding of `asymmetricGroupBiasWeight`. -/
theorem asymmetricGroupBiasWeight_def (p : ℝ≥0∞) {P : ℕ} (priv : Set (Fin P))
    (Γ : ℝ) (μ₀ : Fin P → Measure ℝ) (g₁ g₂ : Fin P) (σ : ℝ) [Decidable (g₁ = g₂)]
    [Decidable (g₁ ∈ priv)] :
    asymmetricGroupBiasWeight p priv Γ μ₀ g₁ g₂ σ =
      if g₁ = g₂ then 1
      else if g₁ ∈ priv then inGroupFavoritismKernel p Γ (μ₀ g₁) (μ₀ g₂) σ else 0 := by
  classical
  dsimp only [asymmetricGroupBiasWeight]
  congr

/-- Within the same sub-population (`g₁ = g₂`), `asymmetricGroupBiasWeight` equals `1`. -/
@[simp, grind =]
theorem asymmetricGroupBiasWeight_self (p : ℝ≥0∞) {P : ℕ} (priv : Set (Fin P))
    (Γ : ℝ) (μ₀ : Fin P → Measure ℝ) (g : Fin P) (σ : ℝ) :
    asymmetricGroupBiasWeight p priv Γ μ₀ g g σ = 1 := by
  classical
  simp [asymmetricGroupBiasWeight]

/-- Nonnegativity of `asymmetricGroupBiasWeight`. -/
theorem asymmetricGroupBiasWeight_nonneg (p : ℝ≥0∞) {P : ℕ} (priv : Set (Fin P))
    (Γ : ℝ) (μ₀ : Fin P → Measure ℝ) (g₁ g₂ : Fin P) (σ : ℝ) :
    0 ≤ asymmetricGroupBiasWeight p priv Γ μ₀ g₁ g₂ σ := by
  classical
  dsimp only [asymmetricGroupBiasWeight]
  split_ifs
  · exact zero_le_one
  · exact inGroupFavoritismKernel_nonneg p Γ (μ₀ g₁) (μ₀ g₂) σ
  · exact le_rfl

/-- **Non-reciprocity of asymmetric group bias.**
When `g₁ ≠ g₂`, `g₁ ∈ priv`, `g₂ ∉ priv`, and `multiPopDist p (μ₀ g₁) (μ₀ g₂) ≤ σ`, group `g₁`
attaches strictly positive influence weight to group `g₂`, whereas group `g₂` attaches zero
weight to group `g₁`. -/
theorem asymmetricGroupBiasWeight_nonreciprocal (p : ℝ≥0∞) {P : ℕ} (priv : Set (Fin P))
    (Γ : ℝ) (μ₀ : Fin P → Measure ℝ) {g₁ g₂ : Fin P} (hne : g₁ ≠ g₂)
    (h1 : g₁ ∈ priv) (h2 : g₂ ∉ priv) {σ : ℝ} (hle : multiPopDist p (μ₀ g₁) (μ₀ g₂) ≤ σ) :
    0 < asymmetricGroupBiasWeight p priv Γ μ₀ g₁ g₂ σ ∧
      asymmetricGroupBiasWeight p priv Γ μ₀ g₂ g₁ σ = 0 := by
  classical
  refine ⟨?_, ?_⟩
  · dsimp only [asymmetricGroupBiasWeight]
    rw [ite_eq_right hne, ite_eq_left h1, inGroupFavoritismKernel_def, ite_eq_left hle]
    exact Real.exp_pos _
  · dsimp only [asymmetricGroupBiasWeight]
    rw [ite_eq_right hne.symm, ite_eq_right h2]

/-- **Global non-autonomous Filippov well-posedness and $\Omega^N$ invariance for the asymmetric
group-bias multi-population model.** -/
theorem asymmetricGroupBias_wellPosed (p : ℝ≥0∞) {N P : ℕ} [NeZero N] (grp : Fin N → Fin P)
    (priv : Set (Fin P)) (Γ : ℝ) (μ₀ : Fin P → Measure ℝ)
    {α : Fin N → ℝ} {β : ℝ → Fin N → ℝ} {σ ε : Fin N → ℝ} {κ_d : ℝ → ℝ → ℝ → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ_meas : ∀ i, Measurable (fun t ↦ β t i))
    (hβ_mem : ∀ t i, β t i ∈ Set.Icc 0 1)
    (hκ_pc : ∀ i, IsPiecewiseContinuous (fun q : ℝ × ℝ ↦ κ_d q.1 q.2 (ε i)))
    (hκ_nonneg : ∀ i x y, 0 ≤ κ_d x y (ε i))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hκ_diag : ∀ i, ∀ x ∈ opinionSpace, δ₀ ≤ κ_d x x (ε i))
    {X₀ : Fin N → ℝ} (hX₀ : X₀ ∈ opinionCube N) :
    let W : ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ := fun _ Z i j ↦
      asymmetricGroupBiasWeight p priv Γ μ₀ (grp i) (grp j) (σ i) * κ_d (Z i) (Z j) (ε i)
    (∃ X : ℝ → Fin N → ℝ, X 0 = X₀ ∧
      IsNonautFilippovSolution (nonautConsensusField α β W) 0 X ∧
      (∀ t ≥ 0, X t ∈ opinionCube N) ∧
      (∀ t ≥ 0, ∀ i, δ₀ ≤ nonautConsensusNorm W t (X t) i)) ∧
    (∀ Y : ℝ → Fin N → ℝ, Y 0 ∈ opinionCube N →
      IsNonautFilippovSolution (nonautConsensusField α β W) 0 Y →
      ∀ t ≥ 0, Y t ∈ opinionCube N) := by
  intro W
  have hW_meas : ∀ i j, Measurable (Function.uncurry fun t Z ↦ W t Z i j) := fun i j ↦ by
    have hcomp : Measurable ((fun q : ℝ × ℝ ↦ κ_d q.1 q.2 (ε i)) ∘
        fun q : ℝ × (Fin N → ℝ) ↦ (q.2 i, q.2 j)) :=
      (isPiecewiseContinuous_iff.mp (hκ_pc i)).1.comp
        (((measurable_pi_apply i).comp measurable_snd).prodMk
          ((measurable_pi_apply j).comp measurable_snd))
    exact measurable_const.mul hcomp
  have hW_nn : ∀ t Z i j, 0 ≤ W t Z i j := fun _ Z i j ↦
    mul_nonneg (asymmetricGroupBiasWeight_nonneg p priv Γ μ₀ (grp i) (grp j) (σ i))
      (hκ_nonneg i (Z i) (Z j))
  have hW_diag : ∀ T > 0, ∃ δ > 0, ∀ t ∈ Set.Icc 0 T, ∀ Z ∈ opinionCube N, ∀ i,
      δ ≤ W t Z i i := fun _ _ ↦ by
    refine ⟨δ₀, hδ₀, fun _ _ Z hZ i ↦ ?_⟩
    dsimp only [W]
    rw [asymmetricGroupBiasWeight_self, one_mul]
    exact hκ_diag i (Z i) (mem_opinionCube_iff.mp hZ i)
  obtain ⟨X, hX0, hXsol, hXcube, _⟩ :=
    exists_global_nonautFilippovSolution_consensusField hα hβ_meas hβ_mem hW_meas hW_nn hW_diag hX₀
  have hnorm_ge : ∀ t ≥ 0, ∀ i, δ₀ ≤ nonautConsensusNorm W t (X t) i := fun t ht i ↦ by
    rw [nonautConsensusNorm_def]
    have hdiag : δ₀ ≤ W t (X t) i i := by
      dsimp only [W]
      rw [asymmetricGroupBiasWeight_self, one_mul]
      exact hκ_diag i (X t i) (mem_opinionCube_iff.mp (hXcube t ht) i)
    exact hdiag.trans (Finset.single_le_sum (fun j _ ↦ hW_nn t (X t) i j) (Finset.mem_univ i))
  exact ⟨⟨X, hX0, hXsol, hXcube, hnorm_ge⟩, fun Y hY0 hYsol ↦
    opinionCube_invariant_of_nonautFilippovSolution_consensusField hα hβ_mem hW_nn hY0 hYsol⟩

/-- **Concrete `N = 4, P = 2` asymmetric group-bias witness.**
Two populations with distinct initial Dirac distributions `δ_{-1/2}` (privileged group `0`, agents
`0, 1`) and `δ_{1/2}` (unprivileged group `1`, agents `2, 3`) at `W_1`-distance `1`, with
`σ = ![3 / 2, 3 / 2, 3 / 2, 3 / 2]`, `Γ = 1`, `ε = ![2, 2, 2, 2]`, and `uniformKernel`:
1. `group 0` assigns strictly positive weight `exp (-1)` to `group 1`, while `group 1` assigns `0`
   to `group 0`;
2. agents in `group 0` (`X₀ = ![-3/4, -1/4, 1/4, 3/4]`) experience active attraction from `group 1`
   while `group 1` remains decoupled from `group 0`; and
3. a global non-autonomous Filippov solution exists on `[0, ∞)` inside `opinionCube 4`. -/
theorem identityInvariant_asymmetric_fin4_witness :
    let grp : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    let priv : Set (Fin 2) := {(0 : Fin 2)}
    let μ₀ : Fin 2 → Measure ℝ := ![Measure.dirac (-1 / 2), Measure.dirac (1 / 2)]
    let α : Fin 4 → ℝ := ![1, 1, 1, 1]
    let β : ℝ → Fin 4 → ℝ := fun _ _ ↦ 1
    let σ : Fin 4 → ℝ := ![3 / 2, 3 / 2, 3 / 2, 3 / 2]
    let ε : Fin 4 → ℝ := ![2, 2, 2, 2]
    let X₀ : Fin 4 → ℝ := ![-3 / 4, -1 / 4, 1 / 4, 3 / 4]
    let W : ℝ → (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ := fun _ Z i j ↦
      asymmetricGroupBiasWeight 1 priv 1 μ₀ (grp i) (grp j) (σ i) * uniformKernel (Z i) (Z j) (ε i)
    X₀ ∈ opinionCube 4 ∧
      multiPopDist 1 (μ₀ 0) (μ₀ 1) = 1 ∧
      0 < asymmetricGroupBiasWeight 1 priv 1 μ₀ 0 1 (3 / 2) ∧
      asymmetricGroupBiasWeight 1 priv 1 μ₀ 1 0 (3 / 2) = 0 ∧
      nonautConsensusField α β W 0 X₀ 0 ≠ nonautConsensusField α β W 0 X₀ 2 + 1 ∧
      (0 < nonautConsensusField α β W 0 X₀ 0) ∧
      (∃ X : ℝ → Fin 4 → ℝ, X 0 = X₀ ∧
        IsNonautFilippovSolution (nonautConsensusField α β W) 0 X ∧
        (∀ t ≥ 0, X t ∈ opinionCube 4) ∧
        (∀ t ≥ 0, ∀ i, 1 ≤ nonautConsensusNorm W t (X t) i)) := by
  intro grp priv μ₀ α β σ ε X₀ W
  have hX₀ : X₀ ∈ opinionCube 4 := fun i ↦ by
    fin_cases i <;> exact ⟨by norm_num [X₀], by norm_num [X₀]⟩
  have hdist : multiPopDist 1 (μ₀ 0) (μ₀ 1) = 1 := by
    rw [multiPopDist_def]
    change (TauCeti.wassersteinEDist 1 (Measure.dirac (-1 / 2 : ℝ))
      (Measure.dirac (1 / 2 : ℝ))).toReal = 1
    rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, Real.dist_eq]
    norm_num
  have hnonrec : 0 < asymmetricGroupBiasWeight 1 priv 1 μ₀ 0 1 (3 / 2) ∧
      asymmetricGroupBiasWeight 1 priv 1 μ₀ 1 0 (3 / 2) = 0 :=
    asymmetricGroupBiasWeight_nonreciprocal 1 priv 1 μ₀ (by decide : (0 : Fin 2) ≠ 1)
      (Set.mem_singleton 0) (by simp [priv]) (by rw [hdist]; norm_num)
  have hα : ∀ i, 0 ≤ α i := fun i ↦ by fin_cases i <;> norm_num [α]
  have hβ_meas : ∀ i, Measurable (fun t ↦ β t i) := fun _ ↦ measurable_const
  have hβ_mem : ∀ t i, β t i ∈ Set.Icc (0 : ℝ) 1 := fun _ _ ↦ ⟨zero_le_one, le_rfl⟩
  have hκ_pc : ∀ i, IsPiecewiseContinuous (fun q : ℝ × ℝ ↦ uniformKernel q.1 q.2 (ε i)) :=
    fun i ↦ isPiecewiseContinuous_uniformKernel (ε i)
  have hκ_nn : ∀ i x y, 0 ≤ uniformKernel x y (ε i) := fun i x y ↦ (uniformKernel_mem x y (ε i)).1
  have hκ_diag : ∀ i, ∀ x ∈ opinionSpace, (1 : ℝ) ≤ uniformKernel x x (ε i) := fun i x _ ↦ by
    have hεi : 0 ≤ ε i := by fin_cases i <;> norm_num [ε]
    rw [uniformKernel_of_le (by rw [opinionDist_self]; exact hεi)]
  obtain ⟨⟨X, hX0, hXsol, hXcube, hnorm⟩, _⟩ :=
    asymmetricGroupBias_wellPosed 1 grp priv 1 μ₀ hα hβ_meas hβ_mem hκ_pc hκ_nn zero_lt_one
      hκ_diag (σ := σ) hX₀
  have h02 : asymmetricGroupBiasWeight 1 priv 1 μ₀ (grp 0) (grp 2) (σ 0) = Real.exp (-1) := by
    classical
    change asymmetricGroupBiasWeight 1 priv 1 μ₀ 0 1 (3 / 2) = Real.exp (-1)
    dsimp only [asymmetricGroupBiasWeight]
    rw [ite_eq_right (by decide : (0 : Fin 2) ≠ 1), ite_eq_left (Set.mem_singleton 0),
      inGroupFavoritismKernel_def, ite_eq_left (by rw [hdist]; norm_num), hdist]
    norm_num
  have h03 : asymmetricGroupBiasWeight 1 priv 1 μ₀ (grp 0) (grp 3) (σ 0) = Real.exp (-1) := h02
  have h00 : asymmetricGroupBiasWeight 1 priv 1 μ₀ (grp 0) (grp 0) (σ 0) = 1 :=
    asymmetricGroupBiasWeight_self 1 priv 1 μ₀ 0 (σ 0)
  have h01 : asymmetricGroupBiasWeight 1 priv 1 μ₀ (grp 0) (grp 1) (σ 0) = 1 :=
    asymmetricGroupBiasWeight_self 1 priv 1 μ₀ 0 (σ 0)
  have hu0 : ∀ j : Fin 4, uniformKernel (X₀ 0) (X₀ j) (ε 0) = 1 := fun j ↦ by
    apply uniformKernel_of_le
    rw [opinionDist_def]
    fin_cases j <;> norm_num [X₀, ε]
  have hden0 : nonautConsensusNorm W 0 X₀ 0 = 2 + 2 * Real.exp (-1) := by
    rw [nonautConsensusNorm_def, Fin.sum_univ_four]
    dsimp only [W]
    rw [hu0 0, hu0 1, hu0 2, hu0 3, h00, h01, h02, h03]
    ring
  have hnum0 : ∑ j : Fin 4, W 0 X₀ 0 j * X₀ j = -1 + Real.exp (-1) := by
    rw [Fin.sum_univ_four]
    dsimp only [W]
    rw [hu0 0, hu0 1, hu0 2, hu0 3, h00, h01, h02, h03]
    change 1 * 1 * (-3 / 4) + 1 * 1 * (-1 / 4) +
      Real.exp (-1) * 1 * (1 / 4) + Real.exp (-1) * 1 * (3 / 4) = -1 + Real.exp (-1)
    ring
  have hfield0_eq : nonautConsensusField α β W 0 X₀ 0 =
      (2 + 10 * Real.exp (-1)) / (4 * (2 + 2 * Real.exp (-1))) := by
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have hden_pos : 0 < 2 + 2 * Real.exp (-1) := by linarith
    rw [nonautConsensusField_def, hden0, hnum0]
    change -(1 : ℝ) * (-3 / 4) + 1 * (1 / (2 + 2 * Real.exp (-1))) * (-1 + Real.exp (-1)) =
      (2 + 10 * Real.exp (-1)) / (4 * (2 + 2 * Real.exp (-1)))
    field_simp [hden_pos.ne']
    ring
  have hfield0 : 0 < nonautConsensusField α β W 0 X₀ 0 := by
    rw [hfield0_eq]
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    positivity
  have hfield2 : nonautConsensusField α β W 0 X₀ 2 = 1 / 4 := by
    have h20 : asymmetricGroupBiasWeight 1 priv 1 μ₀ (grp 2) (grp 0) (σ 2) = 0 := hnonrec.2
    have h21 : asymmetricGroupBiasWeight 1 priv 1 μ₀ (grp 2) (grp 1) (σ 2) = 0 := hnonrec.2
    have h22 : asymmetricGroupBiasWeight 1 priv 1 μ₀ (grp 2) (grp 2) (σ 2) = 1 :=
      asymmetricGroupBiasWeight_self 1 priv 1 μ₀ 1 (σ 2)
    have h23 : asymmetricGroupBiasWeight 1 priv 1 μ₀ (grp 2) (grp 3) (σ 2) = 1 :=
      asymmetricGroupBiasWeight_self 1 priv 1 μ₀ 1 (σ 2)
    have hu2 : ∀ j : Fin 4, uniformKernel (X₀ 2) (X₀ j) (ε 2) = 1 := fun j ↦ by
      apply uniformKernel_of_le
      rw [opinionDist_def]
      fin_cases j <;> norm_num [X₀, ε]
    have hden2 : nonautConsensusNorm W 0 X₀ 2 = 2 := by
      rw [nonautConsensusNorm_def, Fin.sum_univ_four]
      dsimp only [W]
      rw [hu2 0, hu2 1, hu2 2, hu2 3, h20, h21, h22, h23]
      ring
    have hnum2 : ∑ j : Fin 4, W 0 X₀ 2 j * X₀ j = 1 := by
      rw [Fin.sum_univ_four]
      dsimp only [W]
      rw [hu2 0, hu2 1, hu2 2, hu2 3, h20, h21, h22, h23]
      change 0 * 1 * (-3 / 4) + 0 * 1 * (-1 / 4) + 1 * 1 * (1 / 4) + 1 * 1 * (3 / 4) = 1
      ring
    rw [nonautConsensusField_def, hden2, hnum2]
    change -(1 : ℝ) * (1 / 4) + 1 * (1 / 2) * 1 = 1 / 4
    ring
  have hne : nonautConsensusField α β W 0 X₀ 0 ≠ nonautConsensusField α β W 0 X₀ 2 + 1 := by
    rw [hfield2, hfield0_eq]
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have hlt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hle1 : (2 + 10 * Real.exp (-1)) / (4 * (2 + 2 * Real.exp (-1))) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  exact ⟨hX₀, hdist, hnonrec.1, hnonrec.2, hne, hfield0, X, hX0, hXsol, hXcube, hnorm⟩

end BiasExamples

/-! ## 3. Decaying Effects Case Study -/

section DecayingEffects

/-- Time-decaying population interaction weight for the decaying-effects case study:
$K_t(i, j) = \exp(-\Gamma(t) W_p(\mu_0^{\Lambda(i)}, \mu_0^{\Lambda(j)}))$ if
$W_p(\mu_0^{\Lambda(i)}, \mu_0^{\Lambda(j)}) \le \sigma_i$, and $0$ otherwise. -/
noncomputable def decayingEffectsWeight (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (μ₀ : Fin P → Measure ℝ) (σ : Fin N → ℝ) (Γ : ℝ → ℝ) (t : ℝ) (i j : Fin N) : ℝ :=
  if multiPopDist p (μ₀ (grp i)) (μ₀ (grp j)) ≤ σ i then
    Real.exp (-Γ t * multiPopDist p (μ₀ (grp i)) (μ₀ (grp j)))
  else 0

/-- Definitional unfolding of `decayingEffectsWeight`. -/
theorem decayingEffectsWeight_def (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (μ₀ : Fin P → Measure ℝ) (σ : Fin N → ℝ) (Γ : ℝ → ℝ) (t : ℝ) (i j : Fin N) :
    decayingEffectsWeight p grp μ₀ σ Γ t i j =
      if multiPopDist p (μ₀ (grp i)) (μ₀ (grp j)) ≤ σ i then
        Real.exp (-Γ t * multiPopDist p (μ₀ (grp i)) (μ₀ (grp j)))
      else 0 := by
  rfl

/-- Normalization factor for the decaying-effects multi-population model. -/
noncomputable def decayingEffectsNorm (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (μ₀ : Fin P → Measure ℝ) (σ ε : Fin N → ℝ) (Γ : ℝ → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (t : ℝ) (X : Fin N → ℝ) (i : Fin N) : ℝ :=
  nonautConsensusNorm
    (fun s Z r j ↦ decayingEffectsWeight p grp μ₀ σ Γ s r j * κ_d (Z r) (Z j) (ε r)) t X i

/-- Non-autonomous vector field for the decaying-effects multi-population model. -/
noncomputable def decayingEffectsField (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (μ₀ : Fin P → Measure ℝ) (α σ ε : Fin N → ℝ) (Γ : ℝ → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (t : ℝ) (X : Fin N → ℝ) : Fin N → ℝ :=
  nonautConsensusField α (fun _ _ ↦ 1)
    (fun s Z r j ↦ decayingEffectsWeight p grp μ₀ σ Γ s r j * κ_d (Z r) (Z j) (ε r)) t X

/-- Definitional unfolding of `decayingEffectsNorm`. -/
theorem decayingEffectsNorm_def (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (μ₀ : Fin P → Measure ℝ) (σ ε : Fin N → ℝ) (Γ : ℝ → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (t : ℝ) (X : Fin N → ℝ) (i : Fin N) :
    decayingEffectsNorm p grp μ₀ σ ε Γ κ_d t X i =
      ∑ j : Fin N, decayingEffectsWeight p grp μ₀ σ Γ t i j * κ_d (X i) (X j) (ε i) := by
  rw [decayingEffectsNorm, nonautConsensusNorm_def]

/-- Definitional unfolding of `decayingEffectsField`. -/
theorem decayingEffectsField_def (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (μ₀ : Fin P → Measure ℝ) (α σ ε : Fin N → ℝ) (Γ : ℝ → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (t : ℝ) (X : Fin N → ℝ) (i : Fin N) :
    decayingEffectsField p grp μ₀ α σ ε Γ κ_d t X i =
      -α i * X i + (α i / decayingEffectsNorm p grp μ₀ σ ε Γ κ_d t X i) *
        ∑ j : Fin N, decayingEffectsWeight p grp μ₀ σ Γ t i j * κ_d (X i) (X j) (ε i) * X j := by
  simp [decayingEffectsField, decayingEffectsNorm, nonautConsensusField_def]

/-- Nonnegativity of `decayingEffectsWeight` for every time `t : ℝ` and arbitrary `Γ`. -/
theorem decayingEffectsWeight_nonneg (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (μ₀ : Fin P → Measure ℝ) (σ : Fin N → ℝ) (Γ : ℝ → ℝ) (t : ℝ) (i j : Fin N) :
    0 ≤ decayingEffectsWeight p grp μ₀ σ Γ t i j := by
  rw [decayingEffectsWeight_def]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- Same-group invariance: whenever `grp i = grp j` and `0 ≤ σ i`,
`decayingEffectsWeight p grp μ₀ σ Γ t i j = 1` for all times `t : ℝ`. -/
@[grind =]
theorem decayingEffectsWeight_eq_one_of_grp_eq (p : ℝ≥0∞) {N P : ℕ} {grp : Fin N → Fin P}
    (μ₀ : Fin P → Measure ℝ) {σ : Fin N → ℝ} (Γ : ℝ → ℝ) (t : ℝ) {i j : Fin N}
    (hgrp : grp i = grp j) (hσ : 0 ≤ σ i) :
    decayingEffectsWeight p grp μ₀ σ Γ t i j = 1 := by
  simp [decayingEffectsWeight_def, hgrp, multiPopDist_def, hσ]

/-- Diagonal invariance: when `0 ≤ σ i`, `decayingEffectsWeight p grp μ₀ σ Γ t i i = 1` for
all `t : ℝ`. -/
@[simp, grind =]
theorem decayingEffectsWeight_self (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (μ₀ : Fin P → Measure ℝ) {σ : Fin N → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (Γ : ℝ → ℝ) (t : ℝ) (i : Fin N) :
    decayingEffectsWeight p grp μ₀ σ Γ t i i = 1 :=
  decayingEffectsWeight_eq_one_of_grp_eq p μ₀ Γ t rfl (hσ i)

/-- When `Γ` is monotone nondecreasing on `[0, ∞)`, `t ↦ decayingEffectsWeight p grp μ₀ σ Γ t i j`
is antitone nonincreasing on `[0, ∞)`. -/
theorem decayingEffectsWeight_antitone (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (μ₀ : Fin P → Measure ℝ) (σ : Fin N → ℝ) {Γ : ℝ → ℝ}
    (hΓ : MonotoneOn Γ (Set.Ici 0)) (i j : Fin N) :
    AntitoneOn (fun t ↦ decayingEffectsWeight p grp μ₀ σ Γ t i j) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  dsimp only
  rw [decayingEffectsWeight_def, decayingEffectsWeight_def]
  split_ifs
  · have hΓ_le : Γ t₁ ≤ Γ t₂ := hΓ ht₁ ht₂ hle
    have hdist : 0 ≤ multiPopDist p (μ₀ (grp i)) (μ₀ (grp j)) := by
      rw [multiPopDist_def]; exact ENNReal.toReal_nonneg
    exact Real.exp_le_exp.mpr (by nlinarith)
  · exact le_rfl

/-- When `0 < multiPopDist p (μ₀ (grp i)) (μ₀ (grp j))` and `Γ t → ∞` as `t → ∞`, the
inter-group interaction weight `decayingEffectsWeight p grp μ₀ σ Γ t i j` tends to `0` as
`t → ∞`. -/
theorem tendsto_decayingEffectsWeight_zero (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (μ₀ : Fin P → Measure ℝ) (σ : Fin N → ℝ) {Γ : ℝ → ℝ}
    (hΓ_top : Tendsto Γ atTop atTop) {i j : Fin N}
    (hdist : 0 < multiPopDist p (μ₀ (grp i)) (μ₀ (grp j))) :
    Tendsto (fun t ↦ decayingEffectsWeight p grp μ₀ σ Γ t i j) atTop (𝓝 0) := by
  simp_rw [decayingEffectsWeight_def]
  split_ifs with hle
  · have hmul : Tendsto (fun t ↦ Γ t * multiPopDist p (μ₀ (grp i)) (μ₀ (grp j))) atTop atTop :=
      hΓ_top.atTop_mul_const hdist
    have hexp : Tendsto (fun t ↦ Real.exp (-(Γ t * multiPopDist p (μ₀ (grp i)) (μ₀ (grp j)))))
        atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
    simpa [neg_mul] using hexp
  · exact tendsto_const_nhds

/-- **Global non-autonomous Filippov well-posedness and $\Omega^N$ invariance for the
decaying-effects model.**
Notice that `decayingEffectsWeight` is nonnegative everywhere in `t : ℝ`, so measurability of
`Γ` together with `0 ≤ σ i`, `0 ≤ α i`, and standard local-kernel hypotheses gives global
non-autonomous Filippov existence and universal `opinionCube N` invariance on `[0, ∞)`. -/
theorem decayingEffects_wellPosed (p : ℝ≥0∞) {N P : ℕ} [NeZero N] (grp : Fin N → Fin P)
    (μ₀ : Fin P → Measure ℝ) {α σ ε : Fin N → ℝ} {Γ : ℝ → ℝ} {κ_d : ℝ → ℝ → ℝ → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hσ : ∀ i, 0 ≤ σ i) (hΓ_meas : Measurable Γ)
    (hκ_pc : ∀ i, IsPiecewiseContinuous (fun q : ℝ × ℝ ↦ κ_d q.1 q.2 (ε i)))
    (hκ_nonneg : ∀ i x y, 0 ≤ κ_d x y (ε i))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hκ_diag : ∀ i, ∀ x ∈ opinionSpace, δ₀ ≤ κ_d x x (ε i))
    {X₀ : Fin N → ℝ} (hX₀ : X₀ ∈ opinionCube N) :
    (∃ X : ℝ → Fin N → ℝ, X 0 = X₀ ∧
      IsNonautFilippovSolution (decayingEffectsField p grp μ₀ α σ ε Γ κ_d) 0 X ∧
      (∀ t ≥ 0, X t ∈ opinionCube N) ∧
      (∀ t ≥ 0, ∀ i, δ₀ ≤ decayingEffectsNorm p grp μ₀ σ ε Γ κ_d t (X t) i)) ∧
    (∀ Y : ℝ → Fin N → ℝ, Y 0 ∈ opinionCube N →
      IsNonautFilippovSolution (decayingEffectsField p grp μ₀ α σ ε Γ κ_d) 0 Y →
      ∀ t ≥ 0, Y t ∈ opinionCube N) := by
  let W : ℝ → (Fin N → ℝ) → Fin N → Fin N → ℝ := fun t Z i j ↦
    decayingEffectsWeight p grp μ₀ σ Γ t i j * κ_d (Z i) (Z j) (ε i)
  have hW_meas : ∀ i j, Measurable (Function.uncurry fun t Z ↦ W t Z i j) := fun i j ↦ by
    have hK_meas : Measurable (fun q : ℝ × (Fin N → ℝ) ↦
        decayingEffectsWeight p grp μ₀ σ Γ q.1 i j) := by
      dsimp only [decayingEffectsWeight]
      split_ifs
      · exact Real.continuous_exp.measurable.comp
          ((hΓ_meas.comp measurable_fst).neg.mul measurable_const)
      · exact measurable_const
    have hκ_meas : Measurable ((fun q : ℝ × ℝ ↦ κ_d q.1 q.2 (ε i)) ∘
        fun q : ℝ × (Fin N → ℝ) ↦ (q.2 i, q.2 j)) :=
      (isPiecewiseContinuous_iff.mp (hκ_pc i)).1.comp
        (((measurable_pi_apply i).comp measurable_snd).prodMk
          ((measurable_pi_apply j).comp measurable_snd))
    exact hK_meas.mul hκ_meas
  have hW_nn : ∀ t Z i j, 0 ≤ W t Z i j := fun t Z i j ↦
    mul_nonneg (decayingEffectsWeight_nonneg p grp μ₀ σ Γ t i j) (hκ_nonneg i (Z i) (Z j))
  have hW_diag : ∀ T > 0, ∃ δ > 0, ∀ t ∈ Set.Icc 0 T, ∀ Z ∈ opinionCube N, ∀ i,
      δ ≤ W t Z i i := fun _ _ ↦ by
    refine ⟨δ₀, hδ₀, fun t _ Z hZ i ↦ ?_⟩
    dsimp only [W]
    rw [decayingEffectsWeight_self p grp μ₀ hσ Γ t i, one_mul]
    exact hκ_diag i (Z i) (mem_opinionCube_iff.mp hZ i)
  obtain ⟨X, hX0, hXsol, hXcube, _⟩ := exists_global_nonautFilippovSolution_consensusField
    (β := fun _ _ ↦ 1) hα (fun _ ↦ measurable_const) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
    hW_meas hW_nn hW_diag hX₀
  have hnorm_ge : ∀ t ≥ 0, ∀ i, δ₀ ≤ decayingEffectsNorm p grp μ₀ σ ε Γ κ_d t (X t) i :=
    fun t ht i ↦ by
      rw [decayingEffectsNorm_def]
      have hdiag : δ₀ ≤ decayingEffectsWeight p grp μ₀ σ Γ t i i * κ_d (X t i) (X t i) (ε i) := by
        rw [decayingEffectsWeight_self p grp μ₀ hσ Γ t i, one_mul]
        exact hκ_diag i (X t i) (mem_opinionCube_iff.mp (hXcube t ht) i)
      exact hdiag.trans (Finset.single_le_sum (fun j _ ↦ hW_nn t (X t) i j) (Finset.mem_univ i))
  exact ⟨⟨X, hX0, hXsol, hXcube, hnorm_ge⟩, fun Y hY0 hYsol ↦
    opinionCube_invariant_of_nonautFilippovSolution_consensusField hα
      (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) hW_nn hY0 hYsol⟩

/-- Decoupled within-group opinion dynamics vector field where each agent interacts only with
peers belonging to its own sub-population (`K g₁ g₂ = if g₁ = g₂ then 1 else 0`). -/
noncomputable def withinGroupField {N P : ℕ} (grp : Fin N → Fin P) (α ε : Fin N → ℝ)
    (κ_d : ℝ → ℝ → ℝ → ℝ) : (Fin N → ℝ) → (Fin N → ℝ) :=
  consensusField α (fun Z k j ↦ (if grp k = grp j then (1 : ℝ) else 0) * κ_d (Z k) (Z j) (ε k))

/-- Agreement of `withinGroupField` with `staticMultiPopField` for `K g₁ g₂ = if g₁ = g₂ then 1
else 0`. -/
theorem withinGroupField_eq_staticMultiPopField {N P : ℕ} (grp : Fin N → Fin P)
    (α ε : Fin N → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ) :
    withinGroupField grp α ε κ_d =
      staticMultiPopField grp (fun g₁ g₂ ↦ if g₁ = g₂ then 1 else 0) α ε (fun _ ↦ κ_d) := by
  ext X i
  simp [withinGroupField, staticMultiPopField_def, staticMultiPopNorm_def,
    consensusField_def, consensusNorm_def]

/-- Definitional unfolding of `withinGroupField`. -/
theorem withinGroupField_def {N P : ℕ} (grp : Fin N → Fin P) (α ε : Fin N → ℝ)
    (κ_d : ℝ → ℝ → ℝ → ℝ) (X : Fin N → ℝ) (i : Fin N) :
    withinGroupField grp α ε κ_d X i =
      -α i * X i +
        (α i / ∑ j : Fin N, (if grp i = grp j then (1 : ℝ) else 0) * κ_d (X i) (X j) (ε i)) *
        ∑ j : Fin N, (if grp i = grp j then (1 : ℝ) else 0) * κ_d (X i) (X j) (ε i) * X j := by
  rw [withinGroupField, consensusField_def, consensusNorm_def]

/-- **Asymptotic reversion to original social identities under decaying effects.**
Suppose `0 ≤ σ i`, all distinct sub-populations are positively separated in `W_p`-distance
(`∀ g₁ ≠ g₂, 0 < multiPopDist p (μ₀ g₁) (μ₀ g₂)`), `Γ t → ∞` as `t → ∞`, and at profile `X` each
agent has nonnegative local weights with strictly positive self-weight `0 < κ_d (X i) (X i) (ε i)`.
Then as `t → ∞`, `decayingEffectsField p grp μ₀ α σ ε Γ κ_d t X` converges to the decoupled
within-group field `withinGroupField grp α ε κ_d X`. -/
theorem tendsto_decayingEffectsField_withinGroup (p : ℝ≥0∞) {N P : ℕ} (grp : Fin N → Fin P)
    (μ₀ : Fin P → Measure ℝ) (α σ ε : Fin N → ℝ) (Γ : ℝ → ℝ) (κ_d : ℝ → ℝ → ℝ → ℝ)
    (X : Fin N → ℝ) (hσ : ∀ i, 0 ≤ σ i) (hΓ_top : Tendsto Γ atTop atTop)
    (hsep : ∀ g₁ g₂, g₁ ≠ g₂ → 0 < multiPopDist p (μ₀ g₁) (μ₀ g₂))
    (hκ_nn : ∀ i j, 0 ≤ κ_d (X i) (X j) (ε i))
    (hκ_pos : ∀ i, 0 < κ_d (X i) (X i) (ε i)) :
    Tendsto (fun t ↦ decayingEffectsField p grp μ₀ α σ ε Γ κ_d t X) atTop
      (𝓝 (withinGroupField grp α ε κ_d X)) := by
  rw [tendsto_pi_nhds]
  intro i
  have hwt : ∀ j : Fin N,
      Tendsto (fun t ↦ decayingEffectsWeight p grp μ₀ σ Γ t i j) atTop
        (𝓝 (if grp i = grp j then (1 : ℝ) else 0)) := fun j ↦ by
    by_cases hgrp : grp i = grp j
    · rw [ite_eq_left hgrp]
      simp_rw [decayingEffectsWeight_eq_one_of_grp_eq p μ₀ Γ _ hgrp (hσ i)]
      exact tendsto_const_nhds
    · rw [ite_eq_right hgrp]
      exact tendsto_decayingEffectsWeight_zero p grp μ₀ σ hΓ_top (hsep (grp i) (grp j) hgrp)
  have hden : Tendsto (fun t ↦ decayingEffectsNorm p grp μ₀ σ ε Γ κ_d t X i) atTop
      (𝓝 (∑ j : Fin N, (if grp i = grp j then (1 : ℝ) else 0) * κ_d (X i) (X j) (ε i))) := by
    simp_rw [decayingEffectsNorm_def]
    exact tendsto_finsetSum Finset.univ fun j _ ↦ (hwt j).mul_const (κ_d (X i) (X j) (ε i))
  have hnum : Tendsto (fun t ↦
      ∑ j : Fin N, decayingEffectsWeight p grp μ₀ σ Γ t i j * κ_d (X i) (X j) (ε i) * X j)
      atTop
      (𝓝 (∑ j : Fin N,
        (if grp i = grp j then (1 : ℝ) else 0) * κ_d (X i) (X j) (ε i) * X j)) :=
    tendsto_finsetSum Finset.univ fun j _ ↦ ((hwt j).mul_const _).mul_const _
  have hden_pos :
      0 < ∑ j : Fin N, (if grp i = grp j then (1 : ℝ) else 0) * κ_d (X i) (X j) (ε i) := by
    have hnonneg : ∀ j : Fin N,
        (0 : ℝ) ≤ (if grp i = grp j then (1 : ℝ) else 0) * κ_d (X i) (X j) (ε i) := fun j ↦ by
      by_cases h : grp i = grp j
      · rw [ite_eq_left h, one_mul]; exact hκ_nn i j
      · rw [ite_eq_right h, zero_mul]
    have hterm : κ_d (X i) (X i) (ε i) ≤
        ∑ j : Fin N, (if grp i = grp j then (1 : ℝ) else 0) * κ_d (X i) (X j) (ε i) := by
      have hself : (if grp i = grp i then (1 : ℝ) else 0) * κ_d (X i) (X i) (ε i) =
          κ_d (X i) (X i) (ε i) := by simp
      calc κ_d (X i) (X i) (ε i)
          = (if grp i = grp i then (1 : ℝ) else 0) * κ_d (X i) (X i) (ε i) := hself.symm
        _ ≤ ∑ j : Fin N, (if grp i = grp j then (1 : ℝ) else 0) * κ_d (X i) (X j) (ε i) :=
          Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)
    exact (hκ_pos i).trans_le hterm
  have hquot : Tendsto (fun t ↦ α i / decayingEffectsNorm p grp μ₀ σ ε Γ κ_d t X i) atTop
      (𝓝 (α i / ∑ j : Fin N,
        (if grp i = grp j then (1 : ℝ) else 0) * κ_d (X i) (X j) (ε i))) :=
    tendsto_const_nhds.div hden hden_pos.ne'
  simp_rw [decayingEffectsField_def, withinGroupField_def]
  exact tendsto_const_nhds.add (hquot.mul hnum)

/-- **Three-population decaying-effects witness (`P = 3`: two extreme groups and one neutral
group).**
For `N = 3, P = 3` with extreme initial distributions `δ_{-3/4}`, `δ_{3/4}` and neutral initial
distribution `δ_0`, `Γ t = 1 + t`, `σ = ![2, 2, 2]`, `ε = ![2, 2, 2]`, `α = ![1, 1, 1]`, and
`uniformKernel`:
1. global non-autonomous Filippov well-posedness and `opinionCube 3` invariance hold from `X₀`;
2. at `t = 0` and neutral-centered perturbed state `X₁ = ![-3/4, 1/4, 0]`, the neutral agent `2`
   experiences strictly nonzero transient cross-population drift (`decayingEffectsField ... 0 X₁ 2
   ≠ withinGroupField ... X₁ 2`); and
3. `decayingEffectsField ... t X₁ → withinGroupField ... X₁` as `t → ∞`. -/
theorem decayingEffects_threePop_witness :
    let grp : Fin 3 → Fin 3 := ![0, 1, 2]
    let μ₀ : Fin 3 → Measure ℝ :=
      ![Measure.dirac (-3 / 4), Measure.dirac (3 / 4), Measure.dirac 0]
    let α : Fin 3 → ℝ := ![1, 1, 1]
    let σ : Fin 3 → ℝ := ![2, 2, 2]
    let ε : Fin 3 → ℝ := ![2, 2, 2]
    let Γ : ℝ → ℝ := fun t ↦ 1 + t
    let X₀ : Fin 3 → ℝ := ![-3 / 4, 3 / 4, 0]
    let X₁ : Fin 3 → ℝ := ![-3 / 4, 1 / 4, 0]
    X₀ ∈ opinionCube 3 ∧
      (∀ g₁ g₂ : Fin 3, g₁ ≠ g₂ → 0 < multiPopDist 1 (μ₀ g₁) (μ₀ g₂)) ∧
      decayingEffectsField 1 grp μ₀ α σ ε Γ uniformKernel 0 X₁ 2 ≠
        withinGroupField grp α ε uniformKernel X₁ 2 ∧
      Tendsto (fun t ↦ decayingEffectsField 1 grp μ₀ α σ ε Γ uniformKernel t X₁) atTop
        (𝓝 (withinGroupField grp α ε uniformKernel X₁)) ∧
      (∃ X : ℝ → Fin 3 → ℝ, X 0 = X₀ ∧
        IsNonautFilippovSolution
          (decayingEffectsField 1 grp μ₀ α σ ε Γ uniformKernel) 0 X ∧
        (∀ t ≥ 0, X t ∈ opinionCube 3) ∧
        (∀ t ≥ 0, ∀ i, 1 ≤ decayingEffectsNorm 1 grp μ₀ σ ε Γ uniformKernel t (X t) i)) := by
  intro grp μ₀ α σ ε Γ X₀ X₁
  have hX₀ : X₀ ∈ opinionCube 3 := fun i ↦ by
    fin_cases i <;> exact ⟨by norm_num [X₀], by norm_num [X₀]⟩
  have hdist_val : ∀ (a b : ℝ),
      multiPopDist 1 (Measure.dirac a) (Measure.dirac b) = |a - b| := fun a b ↦ by
    rw [multiPopDist_def, TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist,
      Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hsep : ∀ g₁ g₂ : Fin 3, g₁ ≠ g₂ → 0 < multiPopDist 1 (μ₀ g₁) (μ₀ g₂) := by
    intro g₁ g₂ hne
    fin_cases g₁ <;> fin_cases g₂
    · exact absurd rfl hne
    · change 0 < multiPopDist 1 (Measure.dirac (-3 / 4)) (Measure.dirac (3 / 4))
      rw [hdist_val]; norm_num
    · change 0 < multiPopDist 1 (Measure.dirac (-3 / 4)) (Measure.dirac 0)
      rw [hdist_val]; norm_num
    · change 0 < multiPopDist 1 (Measure.dirac (3 / 4)) (Measure.dirac (-3 / 4))
      rw [hdist_val]; norm_num
    · exact absurd rfl hne
    · change 0 < multiPopDist 1 (Measure.dirac (3 / 4)) (Measure.dirac 0)
      rw [hdist_val]; norm_num
    · change 0 < multiPopDist 1 (Measure.dirac 0) (Measure.dirac (-3 / 4))
      rw [hdist_val]; norm_num
    · change 0 < multiPopDist 1 (Measure.dirac 0) (Measure.dirac (3 / 4))
      rw [hdist_val]; norm_num
    · exact absurd rfl hne
  have hα : ∀ i, 0 ≤ α i := fun i ↦ by fin_cases i <;> norm_num [α]
  have hσ : ∀ i, 0 ≤ σ i := fun i ↦ by fin_cases i <;> norm_num [σ]
  have hΓ_meas : Measurable Γ := (continuous_const.add continuous_id).measurable
  have hΓ_top : Tendsto Γ atTop atTop := tendsto_const_nhds.add_atTop tendsto_id
  have hκ_pc : ∀ i, IsPiecewiseContinuous (fun q : ℝ × ℝ ↦ uniformKernel q.1 q.2 (ε i)) :=
    fun i ↦ isPiecewiseContinuous_uniformKernel (ε i)
  have hκ_nn : ∀ i x y, 0 ≤ uniformKernel x y (ε i) := fun i x y ↦ (uniformKernel_mem x y (ε i)).1
  have hκ_diag : ∀ i, ∀ x ∈ opinionSpace, (1 : ℝ) ≤ uniformKernel x x (ε i) := fun i x _ ↦ by
    rw [uniformKernel_of_le (by rw [opinionDist_self]; exact hσ i)]
  have hlim : Tendsto (fun t ↦ decayingEffectsField 1 grp μ₀ α σ ε Γ uniformKernel t X₁) atTop
      (𝓝 (withinGroupField grp α ε uniformKernel X₁)) :=
    tendsto_decayingEffectsField_withinGroup 1 grp μ₀ α σ ε Γ uniformKernel X₁
      hσ hΓ_top hsep (fun i j ↦ (uniformKernel_mem (X₁ i) (X₁ j) (ε i)).1) fun i ↦ by
      rw [uniformKernel_of_le (by rw [opinionDist_self]; exact hσ i)]
      exact zero_lt_one
  have htransient : decayingEffectsField 1 grp μ₀ α σ ε Γ uniformKernel 0 X₁ 2 ≠
      withinGroupField grp α ε uniformKernel X₁ 2 := by
    have hwithin : withinGroupField grp α ε uniformKernel X₁ 2 = 0 := by
      rw [withinGroupField_def, Fin.sum_univ_three, Fin.sum_univ_three]
      have h0 : (if grp 2 = grp 0 then (1 : ℝ) else 0) = 0 := ite_eq_right (by decide)
      have h1 : (if grp 2 = grp 1 then (1 : ℝ) else 0) = 0 := ite_eq_right (by decide)
      have h2 : (if grp 2 = grp 2 then (1 : ℝ) else 0) = 1 := ite_eq_left rfl
      have hα2 : α 2 = 1 := by simp [α]
      have hX2 : X₁ 2 = 0 := by simp [X₁]
      have hε2 : ε 2 = 2 := by simp [ε]
      rw [h0, h1, h2, hα2, hX2, hε2]
      simp
    have hw20 : decayingEffectsWeight 1 grp μ₀ σ Γ 0 2 0 = Real.exp (-3 / 4) := by
      rw [decayingEffectsWeight_def]
      have hd : multiPopDist 1 (μ₀ (grp 2)) (μ₀ (grp 0)) = 3 / 4 := by
        change multiPopDist 1 (Measure.dirac (0 : ℝ)) (Measure.dirac (-3 / 4 : ℝ)) = 3 / 4
        rw [hdist_val]; norm_num
      rw [hd, ite_eq_left (by norm_num [σ])]
      simp [Γ]; ring_nf
    have hw21 : decayingEffectsWeight 1 grp μ₀ σ Γ 0 2 1 = Real.exp (-3 / 4) := by
      rw [decayingEffectsWeight_def]
      have hd : multiPopDist 1 (μ₀ (grp 2)) (μ₀ (grp 1)) = 3 / 4 := by
        change multiPopDist 1 (Measure.dirac (0 : ℝ)) (Measure.dirac (3 / 4 : ℝ)) = 3 / 4
        rw [hdist_val]; norm_num
      rw [hd, ite_eq_left (by norm_num [σ])]
      simp [Γ]; ring_nf
    have hw22 : decayingEffectsWeight 1 grp μ₀ σ Γ 0 2 2 = 1 :=
      decayingEffectsWeight_self 1 grp μ₀ hσ Γ 0 2
    have hu : ∀ j : Fin 3, uniformKernel (X₁ 2) (X₁ j) (ε 2) = 1 := fun j ↦ by
      apply uniformKernel_of_le
      rw [opinionDist_def]
      fin_cases j <;> norm_num [X₁, ε]
    have hnorm2 : decayingEffectsNorm 1 grp μ₀ σ ε Γ uniformKernel 0 X₁ 2 =
        1 + 2 * Real.exp (-3 / 4) := by
      rw [decayingEffectsNorm_def, Fin.sum_univ_three, hw20, hw21, hw22, hu 0, hu 1, hu 2]
      ring
    have hnum2 :
        ∑ j : Fin 3, decayingEffectsWeight 1 grp μ₀ σ Γ 0 2 j *
          uniformKernel (X₁ 2) (X₁ j) (ε 2) * X₁ j = -1 / 2 * Real.exp (-3 / 4) := by
      rw [Fin.sum_univ_three, hw20, hw21, hw22, hu 0, hu 1, hu 2]
      change Real.exp (-3 / 4) * 1 * (-3 / 4) + Real.exp (-3 / 4) * 1 * (1 / 4) +
        1 * 1 * 0 = -1 / 2 * Real.exp (-3 / 4)
      ring
    have hval2 : decayingEffectsField 1 grp μ₀ α σ ε Γ uniformKernel 0 X₁ 2 =
        (-1 / 2 * Real.exp (-3 / 4)) / (1 + 2 * Real.exp (-3 / 4)) := by
      rw [decayingEffectsField_def, hnorm2, hnum2]
      change -(1 : ℝ) * 0 + (1 / (1 + 2 * Real.exp (-3 / 4))) * (-1 / 2 * Real.exp (-3 / 4)) =
        (-1 / 2 * Real.exp (-3 / 4)) / (1 + 2 * Real.exp (-3 / 4))
      ring
    rw [hwithin, hval2]
    have hexp_pos : 0 < Real.exp (-3 / 4) := Real.exp_pos (-3 / 4)
    have hneg : (-1 / 2 * Real.exp (-3 / 4)) / (1 + 2 * Real.exp (-3 / 4)) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by linarith)
    exact hneg.ne
  obtain ⟨⟨X, hX0, hXsol, hXcube, hnorm⟩, _⟩ :=
    decayingEffects_wellPosed 1 grp μ₀ hα hσ hΓ_meas hκ_pc hκ_nn zero_lt_one hκ_diag hX₀
  exact ⟨hX₀, hsep, htransient, hlim, X, hX0, hXsol, hXcube, hnorm⟩

end DecayingEffects

end Papers.arxiv_2311_16986
