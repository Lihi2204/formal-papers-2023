# FedSpeed: Larger Local Interval, Less Communication Round, and Higher Generalization Accuracy

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results in `arXiv:2302.10429v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms.

## Source & Attribution

- **Title**: *FedSpeed: Larger Local Interval, Less Communication Round, and Higher Generalization Accuracy*
- **Author(s)**: Yan Sun, Li Shen, Tiansheng Huang, Liang Ding, Dacheng Tao
- **Copyright**: Copyright © 2023 Yan Sun, Li Shen, Tiansheng Huang, Liang Ding, Dacheng Tao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.10429 (`arXiv:2302.10429v2`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

All formalizable compiled theoretical results of `arXiv:2302.10429v2` are verified in Lean 4 inside `namespace Papers.arxiv_2302_10429` on `EuclideanSpace ℝ (Fin d)` using canonical `TauCeti` / `PaperLib` optimization (`TauCeti.finiteSumObj`, `TauCeti.HasLipschitzGrad`, `TauCeti.HasLipschitzHessian`, `TauCeti.hessianOperator`) and `Mathlib` / `PaperLib` probability and martingale-difference (`Filtration`, `MeasureTheory.condExp`, `MemLp`, `MeasureTheory.IsMartingaleDifference`) carriers under standard Lean axioms:

- **Gradient Perturbation Analysis (Appendix A)**: Penalized gradient-norm objective `gradPenalizedLoss`, deterministic quasi-gradient `detQuasiGrad`, finite-difference Hessian approximation `hessianGradApprox`, exact chain-rule gradient formula, `O(ρ^2)` Lipschitz-Hessian Taylor remainder bounds, zero-error exactness on quadratic losses, and sharpness on rank-one cubic losses (`Perturbation.lean`).
- **FedSpeed Dynamics & Auxiliary Sequences (Section 3, Appendix C.1–C.3)**: Finite-sum global objective, clientwise `L`-smoothness (`IsSmoothClientFamily`, Assumption 4.1) and bounded gradient heterogeneity (`HasBoundedHeterogeneity`, Assumption 4.3), exponential prox-decay weights (`proxWeight`, `proxWeightSum`), both partial-participation (`fedSpeedPartialRound`, `fedSpeedPartialRun`) and full-participation (`fedSpeedGlobal`, `fedSpeedLocal`, `fedSpeedProxControl`, `fedSpeedExtraPoint`) dynamics, closed-form local offset, prox-correction momentum, virtual iterates (`uVirtual`), and momentum-eliminated auxiliary sequence (`Algorithm.lean`). Following Section 4 and Appendix C of the preprint, `Algorithm.lean` proves partial-participation identities and full-participation stationary fixed-point invariance (`fedSpeedPartialRound_univ_fixedPoint`), while the stochastic convergence analysis covers full client participation.
- **Stochastic Bounds & Repaired Recursions (Section 4, Appendix C.4)**: Filtered unbiasedness and `σ_l^2` variance bound (`HasBoundedStochasticGrad`, Assumption 4.2), adaptedness and `L^2` integrability (`StochasticTrajectory.lean`), martingale-difference noise decomposition (`≤ 3 σ_l^2`, `MartingaleNoise.lean`), Lemma C.4, and repaired Lemma C.5 (`StochasticLemmas.lean`).
- **Convergence Rates & Repaired Main Theorem (Section 4, Appendix C.4)**: Smooth expected descent and step-drift bound `R1.a` (`SmoothDescent.lean`), uniform-over-`k` local-offset bound and `13 / 40` controller-drift contraction (`DriftContraction.lean`), quadratic Lyapunov descent, repaired Theorem 4.4 (`fedSpeed_stationarity_rate_range`, `fedSpeed_stationarity_rate`), and `O(1 / T)` Corollary 4.5 rates (`fedSpeed_fast_rate_inv_T`, `fedSpeed_fast_rate_inv_T_Ico`, `fedSpeed_fast_rate_of_interval`, `fedSpeed_fast_rate_of_interval_Ico`) (`Convergence.lean`).
- **Intended-Domain Witness & Counterexamples**: Jointly inhabited non-convex heterogeneous multi-client Rademacher witness (`fedSpeed_nonconvex_witness`, `Witness.lean`) and compiling counterexamples on `EuclideanSpace ℝ (Fin 1)` for four statement discrepancies in `arXiv:2302.10429v2` (`CounterexampleCarriers.lean`, `Counterexamples.lean`).
- **Empirical evaluations**: Section 5 and Appendix B contain CIFAR-10/100 and TinyImageNet experimental benchmarks and figures without mathematical theorem statements.

## Formalization Notes

Every discrepancy below refers strictly to the compiled source of `arXiv:2302.10429v2` and is paired with compiling standard-Lean-axioms counterexamples on `EuclideanSpace ℝ (Fin 1)` satisfying all standing assumptions (`CounterexampleCarriers.lean`, `Counterexamples.lean`) together with sharp repaired theorems (`Algorithm.lean`, `StochasticLemmas.lean`, `DriftContraction.lean`, `Convergence.lean`):

1. **Prox-decay weight range `η_l ≤ 2λ` vs. `η_l ≤ λ` (Theorem 4.4 at `text/convergence_analysis.tex:30`, Lemma C.4 at `text/appendix.tex:419-441, 655`, `arXiv:2302.10429v2`)**:
   - Under `η_l ≤ 2λ` and `K ≥ λ / η_l`, `1 - η_l / λ` can be negative, so `γ = 1 - (1 - η_l / λ)^K` need not stay in `(0, 1]` and Jensen convexity of `‖·‖²` fails: `Papers.arxiv_2302_10429.proxWeightSum_eq_zero_at_two_lambda` (`γ = 0` at `η_l = 2, λ = 1, K = 2`), `Papers.arxiv_2302_10429.proxWeightSum_gt_one_at_two_lambda_step_one` (`γ = 2 > 1` at `η_l = 2, λ = 1, K = 1`), `Papers.arxiv_2302_10429.counterexample_global_update_two_lambda`, and `Papers.arxiv_2302_10429.counterexample_true_global_update_condExp` (`η_l = 3 / 2, λ = 1, K = 1` on `quadClient` with `L = 1, σ_g = 0, σ_l = 0`).
   - **Repair**: Strengthened to `0 < η_l ≤ λ` in `Algorithm.lean` (`proxWeightSum_pos`, `proxWeightSum_le_one`, `half_lt_proxWeightSum`, `inv_proxWeightSum_lt_two`) and `StochasticLemmas.lean` (`true_global_update_condExp`, `true_global_update_integral`).
2. **Local-update variance constant in Lemma C.5 (`text/appendix.tex:443-493`, `arXiv:2302.10429v2`)**:
   - Expanding `‖(1 - α) g_{i,k,1}^t + α g_{i,k,2}^t‖²` with only a single `+ σ_l^2` omits the variance contribution of `g_{i,k,2}^t` and the perturbation noise in `x̆_{i,k}^t = x_{i,k}^t + ρ g_{i,k,1}^t`. On `quadClient` (`x^0 = 0, η_l = λ = 1 / 100, K = 1, α = 1, ρ = 1 / √6, L = 1, σ_g = 0, σ_l = 1`), both independent two-coin and shared single-coin noise refute the stated `P(12 σ_g^2 + σ_l^2)` bound: `Papers.arxiv_2302_10429.counterexample_local_update_variance_two_coin`, `Papers.arxiv_2302_10429.counterexample_local_update_variance_filtered`, and `Papers.arxiv_2302_10429.counterexample_local_update_variance_one_coin`.
   - **Repair**: `StochasticLemmas.lean` (`repaired_local_update_condExp`, `repaired_local_update_integral`) proves the sharp constant `P(12 σ_g^2 + 3 σ_l^2)` under `0 ≤ α ≤ 1` and `α^2 L^2 ρ^2 ≤ 1 / 6`.
3. **Young parameter `a = 1` in the local-drift recursion (`text/appendix.tex:587, 603-606`, `arXiv:2302.10429v2`)**:
   - Setting `a = 1` in `(1 + a)(1 - η_l / λ)^2 + (1 + 1/a) 16 η_l^2 L^2 ≤ 1 - η_l / λ` fails whenever `0 ≤ η_l < λ / 2` (`Papers.arxiv_2302_10429.not_local_drift_step_contraction_at_one`), and the resulting `c^t` estimate fails on two linear heterogeneous clients `F_0(x) = ⟪e_0, x⟫, F_1(x) = -⟪e_0, x⟫` (`L = 1 / 10000, σ_g = 1, σ_l = 0, λ = 1, K = 10000, η_l = 1 / 10000`) with `c^0 ≥ 1 / 18 > 8 / 625` (`Papers.arxiv_2302_10429.counterexample_local_drift_offset_bound`).
   - **Repair**: `DriftContraction.lean` (`localOffsetRoundMeanSq_le`) replaces the `a = 1` step contraction by direct cumulative-weight summation over `k < K` under `λ L ≤ 1 / 64`.
4. **Omitted mini-batch variance term, missing `λ` division in `Φ`, and unbounded `λ` in Theorem 4.4 (`text/convergence_analysis.tex:29-40`, `text/appendix.tex:45, 506, 628-660`, `arXiv:2302.10429v2`)**:
   - Bounding `R2 = E_t‖z^{t+1} - z^t‖^2` with only the conditional-mean term omits the `O((η_l / λ) σ_l^2)` variance contribution inside `z^{t+1} - z^t` (yielding `O(L η_l σ_l^2)` after dividing by `λ`); additionally, `text/convergence_analysis.tex:37` retains an uncancelled `λ` inside `Φ` when passing from `text/appendix.tex:632` to `639-645`, and omits an explicit `λ L` upper bound corresponding to `text/appendix.tex:635`. On `quadClient` (`L = 1, F^* = 0, σ_g = 0, σ_l = 1`) with `K = 1, α = 1, ρ = 0, λ = η_l = 1 / 1000, T = 10^8` on `coinTapeMeasure T` (which also satisfies full filtered `HasBoundedStochasticGrad` in `Papers.arxiv_2302_10429.hasBoundedStochasticGrad_tape`), `Papers.arxiv_2302_10429.counterexample_unrepaired_main_convergence` refutes the displayed Theorem 4.4 inequality.
   - **Repair**: `Convergence.lean` (`fedSpeedLyapunov_succ_le`, `fedSpeed_stationarity_rate_range`, `fedSpeed_stationarity_rate`, `fedSpeed_fast_rate_inv_T`, `fedSpeed_fast_rate_inv_T_Ico`, `fedSpeed_fast_rate_of_interval`, `fedSpeed_fast_rate_of_interval_Ico`) restores `λ L ≤ 1 / 64` (corresponding to `text/appendix.tex:635`), `0 < η_l ≤ λ`, `0 ≤ α ≤ 1` (following `0 ≤ β ≤ ρ` with `α = β / ρ` in `text/appendix.tex:45`), `α^2 L^2 ρ^2 ≤ 1 / 12` (so `repairedKappa α ρ L ≥ 1 / 6`), and the explicit `340 L η_l σ_l^2 / repairedKappa` variance term (with `λ` properly cancelled), preserving the `O(1 / T)` Corollary 4.5 rate.

## Module & Source Correspondence

| Lean module | Source sections / labels (`arXiv:2302.10429v2`) | Key declarations |
| :--- | :--- | :--- |
| `Perturbation.lean` | Appendix A | `gradPenalizedLoss`, `detQuasiGrad`, `hessianGradApprox`, `norm_gradient_gradPenalizedLoss_sub_detQuasiGrad_le`, `exists_lipschitzHessian_perturbation_gap` |
| `Algorithm.lean` | Sec. 3, Alg. 1, Assump. 4.1 & 4.3, Lemmas C.1–C.3 | `IsSmoothClientFamily`, `HasBoundedHeterogeneity`, `proxWeightSum_eq`, `fedSpeedPartialRun`, `fedSpeedPartialRun_offset_eq`, `fedSpeedPartialRun_proxControl_succ_eq_of_mem`, `fedSpeedGlobal`, `fedSpeedProxControl`, `uSeq`, `uVirtual`, `zSeq` |
| `StochasticTrajectory.lean` | Assump. 4.2, sample-path dynamics & regularity | `stochGlobal`, `stochLocal`, `stochZSeq`, `roundFiltration`, `HasBoundedStochasticGrad`, `memLp_stochZSeq` |
| `MartingaleNoise.lean` | Martingale-difference decomposition & `≤ 3 σ_l^2` variance bounds | `stochQuasiGradMean`, `stochQuasiGradNoise`, `isMartingaleDifference_stochQuasiGradNoise`, `condVar_stochQuasiGradNoise_le` |
| `StochasticLemmas.lean` | Lemma C.4, Lemma C.5 | `true_global_update_integral`, `localUpdateFactor`, `repaired_local_update_integral` |
| `SmoothDescent.lean` | Sec. 4 (`κ`), Appendix C.4 (`text/appendix.tex:496-547, 635-636`, `R1.a`) | `convergenceKappa`, `repairedKappa`, `one_sixth_le_repairedKappa`, `stochRoundQuasiMean`, `fedSpeed_smooth_descent_integral`, `step_drift_mean_integral_le` |
| `DriftContraction.lean` | Appendix C.4 (`text/appendix.tex:555-605`) | `controllerDriftSq`, `avgProxControlNormSq`, `localOffsetRoundMeanSq`, `localOffsetRoundMeanSq_le`, `controllerDriftSq_succ_le` |
| `Convergence.lean` | Theorem 4.4, Corollary 4.5 (`text/convergence_analysis.tex:29-44`, `text/appendix.tex:625-661`) | `fedSpeedLyapunov`, `fedSpeedLyapunov_succ_le`, `fedSpeed_stationarity_rate_range`, `fedSpeed_stationarity_rate`, `fedSpeed_fast_rate_inv_T`, `fedSpeed_fast_rate_of_interval` |
| `CounterexampleCarriers.lean` | `text/convergence_analysis.tex:30`, `text/appendix.tex:419-493, 655` | `unitBasisVec`, `quadClient`, `oneCoinMeasure`, `twoCoinMeasure`, `coinTapeMeasure`, `counterexample_global_update_two_lambda`, `counterexample_local_update_variance_two_coin` |
| `Counterexamples.lean` | `text/convergence_analysis.tex:29-38`, `text/appendix.tex:587-660` | `not_local_drift_step_contraction_at_one`, `counterexample_local_drift_offset_bound`, `counterexample_unrepaired_main_convergence` |
| `Witness.lean` | Intended-domain non-convex stochastic witness & filtered tape verification | `witnessClient`, `prefixFiltration`, `hasBoundedStochasticGrad_witness`, `fedSpeed_nonconvex_witness`, `hasBoundedStochasticGrad_tape` |

## Verification

Build and check axioms and linters for the formalization with:

```bash
lake build
lake exe runLinter --no-build
```
