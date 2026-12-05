# Formalization of `arXiv:2303.13345v1` (Liu–Ni–Liu–Sun)

Lean 4 formalization of *A new subspace minimization conjugate gradient method for unconstrained minimization* by Zexian Liu, Yan Ni, Hongwei Liu, and Wumei Sun (`arXiv:2303.13345v1`, compiled source `ProSMCG.tex`).

All theorems and disproofs in `Papers.arxiv_2303_13345` are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`. Alongside all sound definitions, algebraic/projection results, two-dimensional quadratic termination, and untruncated descent and Zoutendijk lemmas, three key convergence results in the paper are formally refuted under all standing and local hypotheses; see [`## Refuted Key Results`](#refuted-key-results) and [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *A new subspace minimization conjugate gradient method for unconstrained minimization*
- **Author(s)**: Zexian Liu, Yan Ni, Hongwei Liu, Wumei Sun
- **Copyright**: Copyright © 2023 Zexian Liu, Yan Ni, Hongwei Liu, Wumei Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.13345 (`arXiv:2303.13345v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Three key claims in `ProSMCG.tex` (`arXiv:2303.13345v1`) are false under all standing hypotheses and are formally disproved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Lemma 2 (`ProSMCG.tex:667-673`, `arXiv:2303.13345v1`)**: Disproved by `Papers.arxiv_2303_13345.not_lemmaSuffDesc2_all_tau` (simultaneously for all three scaling choices `τ_k ∈ {τ_k^B, τ_k^H, 1}` under full `IsSMCGAssumption` and `0 < ⟪s_0, y_0⟫_ℝ`) and `Papers.arxiv_2303_13345.not_lemmaSuffDesc2_trajectory` (along an infinite improved-Wolfe trajectory with `τ_k = 1`). See [Formalization Notes](#formalization-notes).
- **Lemma 3 (`ProSMCG.tex:938-944`, `arXiv:2303.13345v1`)**: Disproved by `Papers.arxiv_2303_13345.not_lemmaUkbound` on a five-periodic improved-Wolfe trajectory on `EuclideanSpace ℝ (Fin 2)` satisfying `IsSMCGAssumption`, `smcgDir2` with `τ_k = 1`, `0 < ⟪s_k, y_k⟫_ℝ`, and `‖∇ f (x_k)‖ ≥ 1 / 2000 > 0`. See [Formalization Notes](#formalization-notes).
- **Theorem 3.1 (`ProSMCG.tex:1066-1071`, `arXiv:2303.13345v1`)**: Disproved by `Papers.arxiv_2303_13345.not_thm31`, showing `Filter.liminf (fun k ↦ ‖∇ f (x k)‖) Filter.atTop ≠ 0` along the same improved-Wolfe trajectory. See [Formalization Notes](#formalization-notes).
- **Standing-hypothesis non-vacuity**: `Papers.arxiv_2303_13345.standingHypotheses_nonvacuous` proves that all standing §1–§3 hypotheses (`IsSMCGAssumption`, `smcgDir2`, `IsImprovedWolfeStep`, parameter bounds, and `0 < ⟪s_k, y_k⟫_ℝ`) are jointly inhabited on `f(x) = (1 / 2) * ‖x‖ ^ 2`.

Downstream results not formalized (depend on refuted Theorem 3.1): the unlabelled Convex Remark (`ProSMCG.tex:1252-1257`), whose proof at `ProSMCG.tex:1260` explicitly invokes Theorem 3.1.

## Module Map

| File | Mathematical scope | Key declarations |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2303_13345/Defs.lean) | Core SMCG directions, parameters, improved Wolfe line search, and `Assumption 2.1` | `TauChoice`, `smcgPSDir`, `smcgOmegaBar`, `smcgDelta`, `smcgU`, `smcgV`, `smcgUAlt`, `smcgVAlt`, `smcgDir0`, `smcgDir1`, `smcgEta`, `smcgVBar`, `smcgRestartCond`, `smcgDir2`, `smcgTau`, `smcgAdaptiveTau`, `smcgAlpha0`, `smcgBarAlpha0`, `IsImprovedWolfeStep`, `smcgLevelSet`, `IsSMCGAssumption` |
| [Projection.lean](Papers/arxiv_2303_13345/Projection.lean) | Projection optimality, algebraic equivalences, HS/PRP reductions, repaired Dai–Liao identity + counterexample, `τ_k^B ≤ τ_k^H` | `smcgPSDir_inner_y`, `smcgU_eq_alt`, `smcgV_eq_alt`, `smcgDir0_isMinOn_subspace`, `smcgDir0_exact_line_search_hs`, `smcgDir0_exact_line_search_prp`, `smcgDir0_daiLiao_repaired`, `not_smcgDir0_daiLiao_literal`, `smcgTau_B_le_H` |
| [QuadraticTermination.lean](Papers/arxiv_2303_13345/QuadraticTermination.lean) | 2D SPD quadratic finite termination (Theorem 2.1) + literal `d_0 = -α_0 g_0` counterexample | `hasGradientAt_smcgQuadratic`, `exactLineSearch_of_isMinOn_cauchyStep`, `cauchyStep_isMinOn`, `quadratic_two_dim_finite_termination`, `quadratic_two_dim_finite_termination_of_isMinOn`, `not_quadratic_finite_termination_literal_d0` |
| [Descent.lean](Papers/arxiv_2303_13345/Descent.lean) | Spectral lower bound `smcgLambdaMin`, untruncated descent & strong-convexity sufficient descent, improved-Wolfe Zoutendijk | `smcgDir0_inner_grad`, `smcgLambdaMin`, `smcgLambdaMin_mul_norm_sq_le_neg_inner_smcgDir0`, `smcgDir1_descent`, `smcgDir1_suffDesc_tauH`, `smcgDir1_suffDesc_strongConvex`, `smcgDir1_suffDesc_strongConvexOn`, `improvedWolfe_alpha_lower`, `improvedWolfe_summable_neg_alpha_inner`, `improvedWolfe_zoutendijk` |
| [Refutation.lean](Papers/arxiv_2303_13345/Refutation.lean) | Non-vacuity witness and standard-Lean-axioms refutations of Lemma 2, Lemma 3, and Theorem 3.1 | `standingHypotheses_nonvacuous`, `not_lemmaSuffDesc2_all_tau`, `not_lemmaSuffDesc2_trajectory`, `not_lemmaUkbound`, `not_thm31` |

## Scope & Verification Notes

- **Canonical shared carriers**: General inner-product statements use Mathlib `[NormedAddCommGroup E] [InnerProductSpace ℝ E]`, `TauCeti.HasLipschitzGrad`, `TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn`, and `Optimization.IsSPD` / `Optimization.quadraticEnergy` on `EuclideanSpace ℝ (Fin 2)` (for Theorem 2.1 and explicit counterexamples).
- **Repaired minor statement typos**: Remark 2 (`‖g_{k-1}‖^2` vs `‖g_k‖^2`) and Theorem 2.1 (`d_0 = -α_0 g_0` vs `d_0 = -g_0`, plus explicit unit steps `α_1 = α_2 = 1` and the missing proof of `0 < Δ_2`) are both repaired and accompanied by concrete counterexamples to the literal printed wording in [Formalization Notes](#formalization-notes).
- **Non-theorem sections**: Section 4 (`ProSMCG.tex:1293-1427`, CUTEst numerical experiments and performance profiles) and Section 5 (`ProSMCG.tex:1428-1434`, conclusion) contain no mathematical theorems.

## Formalization Notes

Mathematical discrepancies and refutations identified during formalization of Zexian Liu, Yan Ni, Hongwei Liu, and Wumei Sun, *A new subspace minimization conjugate gradient method for unconstrained minimization* (`arXiv:2303.13345v1`, `ProSMCG.tex`). Every counterexample and disproof below is formally proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

### 1. Non-Vacuity of Standing Hypotheses

All standing §1–§3 hypotheses (Assumption 2.1, equation (2.35), the improved Wolfe line search conditions, admissible parameter bounds `0 < ξ_1 < 1`, `0 < ξ_2 < 1`, `0 < ξ̄_2 < 1`, `0 < ξ̄̄_2 ≤ ξ̄_2`, `0 < η_2 < 1`, `η_2 < η_1`, `0 < δ < σ < 1`, `0 < ε`, and `0 < s_k^T y_k`) are jointly satisfiable on `f(x) = (1 / 2) * ‖x‖ ^ 2` over `EuclideanSpace ℝ (Fin 2)`:

- Witness theorem: `Papers.arxiv_2303_13345.standingHypotheses_nonvacuous` (`Papers/arxiv_2303_13345/Refutation.lean`).

### 2. Repairable Statement Discrepancies

#### Remark 2 (`ProSMCG.tex:353-355`, `arXiv:2303.13345v1`)

- **Source statement**: Claims that equation (2.4) satisfies `d_k^T y_{k-1} = t_k g_k^T s_{k-1}` with numerator term `+ ‖g_{k-1}‖^2 s_{k-1}^T y_{k-1}` inside the bracket divided by `Δ_k`.
- **Discrepancy**: Expanding `d_k^T y_{k-1} = u_k (g_k^T y_{k-1}) + v_k (s_{k-1}^T y_{k-1})` yields `+ ‖g_k‖^2 s_{k-1}^T y_{k-1}`, not `+ ‖g_{k-1}‖^2 s_{k-1}^T y_{k-1}`.
- **Counterexample to literal statement**: `Papers.arxiv_2303_13345.not_smcgDir0_daiLiao_literal` (`EuclideanSpace ℝ (Fin 2)` with `g = (2, 1)`, `gPrev = (1, 0)`, `s = (1, 0)`, `τ = 1`, satisfying `0 < ⟪s, g - gPrev⟫_ℝ` and `smcgOmegaBar g s < 1`).
- **Repaired formalization**: `Papers.arxiv_2303_13345.smcgDir0_daiLiao_repaired` (`Papers/arxiv_2303_13345/Projection.lean`).

#### Theorem 2.1 (`ProSMCG.tex:359-403`, `arXiv:2303.13345v1`)

- **Source statement**: States finite termination (`g_j = 0` for some `j ≤ 3`) on a 2D SPD quadratic under equations (1.1) and (2.4) with `τ_k = 1`, assuming literally `d_0 = -α_0 g_0` (`α_0` exact Cauchy stepsize) and leaving `α_1, α_2` unstated (while Remark 3 at `ProSMCG.tex:405-407` clarifies no line search is used after step `0`, and `ProSMCG.tex:370, 395` use `s_1 = d_1`, `s_2 = d_2`, i.e., `α_1 = α_2 = 1`).
- **Discrepancies**:
  1. Under equation (1.1) (`x_{k+1} = x_k + α_k d_k`), taking `d_0 = -α_0 g_0` produces `x_1 = x_0 - α_0^2 g_0` rather than the Cauchy iterate `x_1 = x_0 - α_0 g_0` (`d_0 = -g_0`, `s_0 = -α_0 g_0`).
  2. The proof at `ProSMCG.tex:385-394` divides by `Δ_2 = ‖g_2‖^2 ‖s_1‖^2 - (g_2^T s_1)^2` without proving `Δ_2 > 0` (`g_2` not collinear with `s_1`), and `ProSMCG.tex:392` prints `‖g_1‖^2` in place of `‖g_2‖^2` in the simplified expression for `v_2`.
- **Counterexample to literal `d_0 = -α_0 g_0`**: `Papers.arxiv_2303_13345.not_quadratic_finite_termination_literal_d0` (`A = diag(1, 3)`, `b = (1, 1)`, `x_0 = 0`, `α_0 = 1/2`, `d_0 = -α_0 g_0`, giving `g(x_j) ≠ 0` for all `j ≤ 3`).
- **Repaired formalization**: `Papers.arxiv_2303_13345.quadratic_two_dim_finite_termination` and `Papers.arxiv_2303_13345.quadratic_two_dim_finite_termination_of_isMinOn` (`Papers/arxiv_2303_13345/QuadraticTermination.lean`), establishing `0 < Δ_2` unconditionally via two-dimensional orthogonal-complement collinearity when `g_0, g_1, g_2 ≠ 0`.

#### Parameter Consistency Notes (Lemma 1, Section 4)

- In Lemma 1 (`ProSMCG.tex:440`, equation (2.16)), strict inequality `g_k^T d_k < 0` requires `g_k ≠ 0` (the non-strict inequality holds unconditionally, formalized as `smcgDir1_descent_le`, and strict `< 0` for `g_k ≠ 0` as `smcgDir1_descent`).
- In Section 4 (`ProSMCG.tex:1298-1299`), the numerical test settings list `ξ̄_2 = 10` and `η_2 = 3`, outside the theoretical Section 2.1 intervals `0 < ξ̄_2 < 1` (`ProSMCG.tex:627`) and `0 < η_2 < 1, η_1 > η_2` (`ProSMCG.tex:642`). All counterexamples in Section 3 below satisfy the stricter theoretical Section 2.1 intervals.

### 3. Refuted Key Results (Standard Lean Axioms)

#### Lemma 2 (`ProSMCG.tex:667-673`, `arXiv:2303.13345v1`)

- **Source statement**: Claims that under Assumption 2.1 (iii) (`L`-Lipschitz gradient), equation (1.1), and the truncated restarted direction (2.35) with any `τ_k ∈ {τ_k^B, τ_k^H, 1}` in (2.8), whenever `s_{k-1}^T y_{k-1} > 0` there exists `c > 0` such that `g_k^T d_k ≤ -c ‖g_k‖^2`.
- **Mathematical reason for failure**:
  1. In Case (ii) when `g_k^T s_{k-1} > 0`, the proof (`ProSMCG.tex:690-694`) claims `-u_k + l_k ω̄_k ≥ 1 - ω̄_k` from equation (2.32). However, (2.32) truncates `l_k` above at `ξ̄_2 < 1`:
     `l_k = min(max(ξ̄̄_2, -1 + (1 + u_k) / ω̄_k), ξ̄_2)`.
     Whenever `-1 + (1 + u_k) / ω̄_k > ξ̄_2`, `l_k` saturates at `ξ̄_2` and `-u_k + l_k ω̄_k` can become negative.
  2. Moreover, `u_k` contains `g_k^T y_{k-1} g_k^T s_{k-1} / (s_{k-1}^T y_{k-1} ‖g_k‖^2)`, which is not bounded by equation (2.33) when `s_{k-1}^T y_{k-1} > 0` is small relative to `‖g_k‖ · ‖s_{k-1}‖`.
  3. Notice that equation (2.35) restarts with `-g_k` only when `-η_1 ‖g_k‖^2 ≤ g_k^T g_{k-1} ≤ η_2 ‖g_k‖^2`, so negative correlations `g_k^T g_{k-1} < -η_1 ‖g_k‖^2` do not trigger a restart.
- **Disproofs**:
  - `Papers.arxiv_2303_13345.not_lemmaSuffDesc2_all_tau`: constructs a two-bump `C^1` globally Lipschitz-gradient coercive objective on `EuclideanSpace ℝ (Fin 2)` satisfying all three parts of `IsSMCGAssumption` and `0 < ⟪x_1 - x_0, ∇ f x_1 - ∇ f x_0⟫_ℝ` (`x_0 = (0, 0)`, `x_1 = (1, 0)`, `g_0 = (-1/100, -493/500)`, `g_1 = (1/100, 7/500)`), where for every `choice : TauChoice` and every `k ≥ 1`, `v_k ≤ η_k` so truncation activates and `0 < ⟪∇ f x_1, smcgDir2 ...⟫_ℝ`.
  - `Papers.arxiv_2303_13345.not_lemmaSuffDesc2_trajectory`: exhibits `0 < ⟪∇ f (x 2), d 2⟫_ℝ` along an infinite five-periodic improved-Wolfe trajectory (`τ_k = 1`, `0 < ⟪s_k, y_k⟫_ℝ` for all `k`) for arbitrary `ε > 0`.

#### Lemma 3 (`ProSMCG.tex:938-944`, `arXiv:2303.13345v1`)

- **Source statement**: Claims that under Assumption 2.1, equations (1.1) and (2.35) with any `τ_k ∈ {τ_k^B, τ_k^H, 1}` in (2.8), and the improved Wolfe line search, if `‖g_k‖ ≥ γ_1 > 0` for all `k ≥ 1`, then `∑_k ‖ũ_k - ũ_{k-1}‖^2 < +∞` where `ũ_k = d_k / ‖d_k‖`.
- **Mathematical reason for failure**: The proof (`ProSMCG.tex:951-990`) depends directly on Lemma 2 (which fails) and estimates `|g_k^T s_{k-1} / (s_{k-1}^T y_{k-1})|` by `|g_k^T d_{k-1}| / (y_{k-1}^T d_{k-1})` using `g_k^T d_{k-1} < y_{k-1}^T d_{k-1}`, which fails whenever `g_{k-1}^T d_{k-1} > 0`.
- **Disproof**: `Papers.arxiv_2303_13345.not_lemmaUkbound` constructs, for every `ε > 0`, a `C^1` coercive `L`-Lipschitz-gradient objective on `EuclideanSpace ℝ (Fin 2)` satisfying all of `IsSMCGAssumption` and a five-periodic improved-Wolfe trajectory `(x_k, d_k, α_k)` generated by `smcgDir2` with `τ_k = 1`, `0 < ⟪s_k, y_k⟫_ℝ`, `d_k ≠ 0`, and `‖∇ f (x_k)‖ ≥ 1 / 2000` for all `k`, on which `d_0 / ‖d_0‖` and `d_1 / ‖d_1‖` are distinct five-periodic directions so `∑_k ‖(‖d (k + 1)‖⁻¹ • d (k + 1)) - (‖d k‖⁻¹ • d k)‖ ^ 2` diverges.

#### Theorem 3.1 (`ProSMCG.tex:1066-1071`, `arXiv:2303.13345v1`)

- **Source statement**: Claims that under Assumption 2.1, equations (1.1) and (2.35) with any `τ_k ∈ {τ_k^B, τ_k^H, 1}` in (2.8) (without the periodic `MaxRestart` fallback of Algorithm 1 Step 5.1, cf. `ProSMCG.tex:864-865`), and the improved Wolfe line search, `liminf_{k → ∞} ‖g_k‖ = 0`.
- **Mathematical reason for failure**: Because Lemma 2 fails along the five-periodic cycle, `g_2^T d_2 > 0` permits positive energy gain in step 2 (`f(x_3) - f(x_2) = 1.12 > 0`) that is offset by strict decrease across the other four steps of the cycle while satisfying both the Armijo-type sufficient decrease condition (for arbitrary `ε > 0`, choosing `C_0 = 2/ε + 2`) and the curvature condition of the improved Wolfe line search, as well as positive curvature `0 < s_k^T y_k` at every step.
- **Disproof**: `Papers.arxiv_2303_13345.not_thm31` proves `Filter.liminf (fun k ↦ ‖∇ f (x k)‖) Filter.atTop ≠ 0` along the same five-periodic improved-Wolfe trajectory.

### 4. Omitted Strictly Dependent Downstream Result

- **Unlabelled Convex Remark (`ProSMCG.tex:1252-1257`, `arXiv:2303.13345v1`)**: Claims `lim_{k → ∞} ‖g_k‖ = 0` when `f` is convex. Its proof (`ProSMCG.tex:1260`) explicitly relies on Theorem 3.1 to extract a convergent subsequence with `g(x̂) = 0`, and is omitted without conditional wrappers.
