module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lernik Asserian, Susan E. Luczak, I. G.
   Rosen, "A Nonparametric, Mixed Effect, Maximum Likelihood Estimator for the Distribution of
   Random Parameters in Discrete-Time Abstract Parabolic Systems with Application to the
   Transdermal Transport of Alcohol", arXiv:2304.12327 (v1), https://arxiv.org/abs/2304.12327v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12327.ParabolicConvergence
public import Papers.arxiv_2304_12327.TransdermalSplines

import Mathlib.Topology.MetricSpace.Basic

/-!
# End-to-End Application to the Transdermal Transport of Alcohol

Completes Section 7 (`main.tex`, lines 540–563)
by combining the transdermal diffusion abstract parabolic system (`TransdermalSystem.lean`) and
the linear-spline approximation property **C1** (`TransdermalSplines.lean`) with the abstract
parabolic Galerkin convergence and **A1–A3** theory (`ParabolicConvergence.lean`).

## Main declarations

- `transdermalApproxSubspaces`: `ApproxSubspaces TransdermalV` built from the uniform-mesh
  linear spline spaces `transdermalSplineSubspace N`.
- `transdermal_galerkin_convergence`: uniform convergence of the spline-Galerkin states
  $x_k^N(\mathbf{q}) \to x_k(\mathbf{q})$ in $H^1(0, 1; \mathbb{C})$ and TAC outputs
  $y_k^N(\mathbf{q}) \to y_k(\mathbf{q})$ in $\mathbb{R}$ across any compact
  $Q \subseteq (0, \infty) \times (0, \infty)$ under any $L^p$ metric ($1 \le p \le \infty$) and
  $k \in \{1, \dots, K\}$.
- `transdermal_approxLikelihoodAssumptions`: verification of Section 5 assumptions **A1–A3** for
  the transdermal alcohol diffusion PDE (`main.tex`, line 562).
- `transdermal_exists_measurable_mle`: Section 4, Theorem 1 instantiated for the transdermal PDE.
- `transdermal_exists_approx_mle_and_convergence`: Section 5, Theorem 3 instantiated for the
  transdermal PDE.
- `transdermal_paramBox_end_to_end_witness`: unconditional joint non-vacuity and convergence
  witness on `ParamBoxLp p = [1/4, 2] × [1/4, 2]` (for every `p ≥ 1`) with `stdNormalPdf` and
  zero initial concentration $x_0 = 0$.

## Source correspondence

- Asserian, Luczak, and Rosen (2023), Section 7 (lines 540–563): linear-spline
  Galerkin approximation of the 1D transdermal alcohol diffusion PDE and verification of **A1–A3**
  and Theorems 1 and 3.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2304_12327

section TransdermalEndToEnd

/-- The linear-spline Galerkin subspace sequence $V^N \le H^1(0, 1; \mathbb{C})$ packaged as an
`ApproxSubspaces` structure satisfying **C1** (`main.tex`, line 562). -/
@[expose] def transdermalApproxSubspaces : ApproxSubspaces TransdermalV where
  subspace := transdermalSplineSubspace
  finiteDim := finiteDimensional_transdermalSplineSubspace
  approx := exists_tendsto_transdermalSpline

theorem transdermalApproxSubspaces_subspace (N : ℕ) :
    transdermalApproxSubspaces.subspace N = transdermalSplineSubspace N := rfl

/-- **Section 7 Uniform Spline-Galerkin Convergence (`main.tex`, lines 555–563)**: on any nonempty
compact parameter set $Q \subseteq (0, \infty) \times (0, \infty)$ equipped with any $L^p$ metric
($1 \le p \le \infty$), sampling interval $\tau > 0$, initial concentration profile
$x_0 \in H^1(0, 1; \mathbb{C})$, BrAC input sequence $u : \mathbb{N} \to \mathbb{R}^1$, and
horizon $K \in \mathbb{N}$, the linear-spline Galerkin states $x_k^N(\mathbf{q})$ and TAC outputs
$y_k^N(\mathbf{q})$ converge uniformly in $\mathbf{q} \in Q$ and $k \in \{1, \dots, K\}$ to the
infinite-dimensional transdermal diffusion solution $x_k(\mathbf{q})$ and output
$y_k(\mathbf{q})$. -/
theorem transdermal_galerkin_convergence {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Q : Set (WithLp p (ℝ × ℝ))} [CompactSpace Q]
    (hQ_pos : ∀ q ∈ Q, 0 < q.fst ∧ 0 < q.snd) (hQ_ne : Nonempty Q)
    {τ : ℝ} (hτ : 0 < τ) (x₀ : TransdermalV) (u : ℕ → Fin 1 → ℝ) (K : ℕ) :
    let P := transdermalFormFamily hQ_pos hQ_ne
    (∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ q : Q, ∀ k ∈ Finset.Icc 1 K,
      ‖(P.galerkinState q τ (transdermalApproxSubspaces.subspace N) x₀ u k : TransdermalV) -
        P.discreteState q τ x₀ u k‖ < ε) ∧
    (∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ q : Q, ∀ k ∈ Finset.Icc 1 K,
      |P.galerkinOutput q τ (transdermalApproxSubspaces.subspace N) x₀ u k -
        P.discreteOutput q τ x₀ u k| < ε) :=
  (transdermalFormFamily hQ_pos hQ_ne).tendstoUniformly_galerkinState_and_output_finset
    transdermalApproxSubspaces hτ x₀ u K

/-- **Section 7 Verification of Assumptions A1–A3 (`main.tex`, line 562)**: for any nonempty
compact parameter set $Q \subseteq (0, \infty) \times (0, \infty)$ equipped with any $L^p$ metric
($1 \le p \le \infty$), sampling interval $\tau > 0$, continuous error density
$\varphi : \mathbb{R} \to \mathbb{R}$, initial states $x_{0,i}$, BrAC inputs $u_i$, and observed
TAC realizations $Y_i$, the linear-spline Galerkin approximation of the transdermal alcohol
diffusion system satisfies **A1–A3**. -/
theorem transdermal_approxLikelihoodAssumptions {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Q : Set (WithLp p (ℝ × ℝ))} [CompactSpace Q]
    (hQ_pos : ∀ q ∈ Q, 0 < q.fst ∧ 0 < q.snd) (hQ_ne : Nonempty Q)
    {τ : ℝ} (hτ : 0 < τ) {m : ℕ} {n : Fin m → ℕ}
    (x₀ : Fin m → TransdermalV) (u : Fin m → ℕ → Fin 1 → ℝ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (Y : ∀ i : Fin m, Fin (n i) → ℝ) :
    ApproxLikelihoodAssumptions
      (galerkinObsDensity (transdermalFormFamily hQ_pos hQ_ne)
        transdermalApproxSubspaces τ x₀ u φ)
      (parabolicObsDensity (transdermalFormFamily hQ_pos hQ_ne) τ x₀ u φ) Y :=
  parabolic_approxLikelihoodAssumptions (transdermalFormFamily hQ_pos hQ_ne)
    transdermalApproxSubspaces hτ x₀ u hφ Y

/-- **Section 7 Instantiation of Theorem 1 (`main.tex`, lines 355–363 and 540–563)**: existence of
a measurable nonparametric maximum likelihood estimator for the transdermal alcohol diffusion
model on any nonempty compact parameter space $Q \subseteq (0, \infty) \times (0, \infty)$
equipped with any $L^p$ metric ($1 \le p \le \infty$). -/
theorem transdermal_exists_measurable_mle {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Q : Set (WithLp p (ℝ × ℝ))} [CompactSpace Q]
    (hQ_pos : ∀ q ∈ Q, 0 < q.fst ∧ 0 < q.snd) (hQ_ne : Nonempty Q)
    {τ : ℝ} (hτ : 0 < τ) {m : ℕ} {n : Fin m → ℕ}
    (x₀ : Fin m → TransdermalV) (u : Fin m → ℕ → Fin 1 → ℝ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    let P := transdermalFormFamily hQ_pos hQ_ne
    ∃ P_hat : (∀ i : Fin m, Fin (n i) → ℝ) → ProbabilityMeasure Q,
      Measurable P_hat ∧
      ∀ Y : ∀ i : Fin m, Fin (n i) → ℝ,
        IsGlobalMLE (parabolicObsDensity P τ x₀ u φ) Y (P_hat Y) ∧
          mixedJointLikelihood (parabolicObsDensity P τ x₀ u φ) (P_hat Y) Y =
            sSup (Set.range fun μ : ProbabilityMeasure Q ↦
              mixedJointLikelihood (parabolicObsDensity P τ x₀ u φ) μ Y) := by
  have : Nonempty Q := hQ_ne
  exact parabolic_exists_measurable_mle (transdermalFormFamily hQ_pos hQ_ne) hτ x₀ u hφ

/-- **Section 7 Instantiation of Theorem 3 (`main.tex`, lines 399–424 and 562)**: existence and
subsequential Prohorov-metric convergence of the linear-spline finite-dimensional Dirac-mixture
maximum likelihood estimators to a global nonparametric MLE of the transdermal alcohol diffusion
system under any $L^p$ metric ($1 \le p \le \infty$) on $Q$. -/
theorem transdermal_exists_approx_mle_and_convergence {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Q : Set (WithLp p (ℝ × ℝ))} [CompactSpace Q]
    (hQ_pos : ∀ q ∈ Q, 0 < q.fst ∧ 0 < q.snd) (hQ_ne : Nonempty Q)
    {τ : ℝ} (hτ : 0 < τ) {m : ℕ} {n : Fin m → ℕ}
    (x₀ : Fin m → TransdermalV) (u : Fin m → ℕ → Fin 1 → ℝ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (Y : ∀ i : Fin m, Fin (n i) → ℝ) :
    let P := transdermalFormFamily hQ_pos hQ_ne
    (∀ (N : ℕ) {M : ℕ} (_hM : 0 < M) (nodes : Fin M → Q),
      ∃ P_hat : ProbabilityMeasure Q,
        IsApproxMLE (galerkinObsDensity P transdermalApproxSubspaces τ x₀ u φ)
          N (diracMixtureSet nodes) Y P_hat) ∧
    (∀ {q_seq : ℕ → Q} (_hq_dense : DenseRange q_seq)
      {N_seq M_seq : ℕ → ℕ}
      (_hN_tendsto : Tendsto N_seq atTop atTop)
      (_hM_tendsto : Tendsto M_seq atTop atTop)
      (_hM_pos : ∀ r : ℕ, 0 < M_seq r)
      {P_hat : ℕ → ProbabilityMeasure Q}
      (_hP_hat : ∀ r : ℕ, IsApproxMLE (galerkinObsDensity P transdermalApproxSubspaces τ x₀ u φ)
        (N_seq r) (prefixDiracMixtures q_seq (M_seq r)) Y (P_hat r)),
      ∃ (P_star : ProbabilityMeasure Q) (ψ : ℕ → ℕ),
        StrictMono ψ ∧
        IsGlobalMLE (parabolicObsDensity P τ x₀ u φ) Y P_star ∧
        Tendsto (fun j ↦ prohorovDist (P_hat (ψ j)) P_star) atTop (nhds 0)) :=
  parabolic_exists_approx_mle_and_convergence (transdermalFormFamily hQ_pos hQ_ne)
    transdermalApproxSubspaces hτ x₀ u hφ Y

/-- **Unconditional end-to-end transdermal witness on `ParamBoxLp p = [1/4, 2] × [1/4, 2]`**:
for every `p ≥ 1`, instantiates the full pipeline—1D transdermal diffusion PDE
(`transdermalParamBoxFamily p`), linear spline Galerkin spaces (`transdermalApproxSubspaces`),
zero initial epidermal alcohol concentration (`x₀ = 0`), positive BrAC input (`u = 1`),
standard Gaussian observation error (`stdNormalPdf`), **A1–A3**, measurable global MLE existence
(Theorem 1), finite-dimensional maximizer existence, and subsequential Prohorov convergence
(Theorem 3)—simultaneously with zero unproved hypotheses. -/
theorem transdermal_paramBox_end_to_end_witness (p : ℝ≥0∞) (hp : 1 ≤ p) :
    let _ : Fact (1 ≤ p) := ⟨hp⟩
    let n : Fin 1 → ℕ := fun _ ↦ 2
    let x₀ : Fin 1 → TransdermalV := fun _ ↦ 0
    let u : Fin 1 → ℕ → Fin 1 → ℝ := fun _ _ _ ↦ 1
    let Y : ∀ i : Fin 1, Fin (n i) → ℝ := fun _ _ ↦ 0.05
    let f := parabolicObsDensity (transdermalParamBoxFamily p) 1 x₀ u stdNormalPdf
    let fN := galerkinObsDensity (transdermalParamBoxFamily p) transdermalApproxSubspaces
      1 x₀ u stdNormalPdf
    ApproxLikelihoodAssumptions fN f Y ∧
      (∃ P_hat : (∀ i : Fin 1, Fin (n i) → ℝ) → ProbabilityMeasure (ParamBoxLp p),
        Measurable P_hat ∧ ∀ Y', IsGlobalMLE f Y' (P_hat Y')) ∧
      (∃ q_seq : ℕ → ParamBoxLp p, DenseRange q_seq ∧
        ∀ P_hat : ℕ → ProbabilityMeasure (ParamBoxLp p),
          (∀ r : ℕ, IsApproxMLE fN (r + 1) (prefixDiracMixtures q_seq (r + 1)) Y (P_hat r)) →
          ∃ (P_star : ProbabilityMeasure (ParamBoxLp p)) (ψ : ℕ → ℕ),
            StrictMono ψ ∧ IsGlobalMLE f Y P_star ∧
            Tendsto (fun j ↦ prohorovDist (P_hat (ψ j)) P_star) atTop (nhds 0)) := by
  intro _ n x₀ u Y f fN
  have : CompactSpace (ParamBoxLp p) := compactSpace_paramBoxLp p
  have : Nonempty (ParamBoxLp p) := ⟨paramBoxLpPt₁ p⟩
  have hA : ApproxLikelihoodAssumptions fN f Y :=
    parabolic_approxLikelihoodAssumptions (transdermalParamBoxFamily p)
      transdermalApproxSubspaces zero_lt_one x₀ u continuous_stdNormalPdf Y
  obtain ⟨P_mle, hP_meas, hP_spec⟩ :=
    parabolic_exists_measurable_mle (transdermalParamBoxFamily p)
      zero_lt_one x₀ u continuous_stdNormalPdf
  obtain ⟨q_seq, hq_dense⟩ := TopologicalSpace.exists_dense_seq (ParamBoxLp p)
  refine ⟨hA, ⟨P_mle, hP_meas, fun Y' ↦ (hP_spec Y').1⟩,
    ⟨q_seq, hq_dense, fun P_hat hP_hat ↦ ?_⟩⟩
  exact (parabolic_exists_approx_mle_and_convergence (transdermalParamBoxFamily p)
    transdermalApproxSubspaces zero_lt_one x₀ u continuous_stdNormalPdf Y).2 hq_dense
    (tendsto_add_atTop_nat 1) (tendsto_add_atTop_nat 1) (fun r ↦ Nat.succ_pos r) hP_hat

end TransdermalEndToEnd

end Papers.arxiv_2304_12327

end
