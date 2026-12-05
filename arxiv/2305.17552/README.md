# Online Nonstochastic Model-Free Reinforcement Learning (`arXiv:2305.17552v1`)

Lean 4 formalization of the mathematical definitions, pseudo-disturbance linear-system recovery
theorems, continuous/discrete MF-GPC algorithms, dimension-efficient Bandit GPC analysis, and
end-to-end MF-GPC regret bounds from *Online Nonstochastic Model-Free Reinforcement Learning*
(`arXiv:2305.17552v1`, compiled LaTeX root `neurips_2023.tex`).

## Source & Attribution

- **Title**: *Online Nonstochastic Model-Free Reinforcement Learning*
- **Author(s)**: Udaya Ghai, Arushi Gupta, Wenhan Xia, Karan Singh, Elad Hazan
- **Copyright**: Copyright © 2023 Udaya Ghai, Arushi Gupta, Wenhan Xia, Karan Singh, Elad Hazan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.17552 (`arXiv:2305.17552v1`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Compiled Mathematical Coverage

All formal mathematical definitions, algorithms, lemmas, and theorems in the compiled LaTeX
document (`neurips_2023.tex`, including `rl-gpc.tex`, `signals.tex`, `algorithm.tex`,
`discrete.tex`, `pdproof.tex`, and `proofs.tex`) are formalized in
`namespace Papers.arxiv_2305_17552`. Empirical MuJoCo/OpenAI Gym and sinusoidal LDS experiment
sections (`experimental.tex`, `experiment-extra.tex`) and the prose conclusion (`conclusion.tex`)
contain empirical plots and hyperparameter protocols without formal mathematical theorems;
un-`\input`ed legacy files (`old-stuff/main.tex`) are excluded. Six compiled statement
discrepancies identified during formalization are documented with self-contained counterexamples
in `Papers/arxiv_2305_17552/ErrataCounterexamples.lean` and detailed under
`## Formalization Notes` below, and their repaired statements are proved in the main formalization.

## Paper Modules (`Papers.arxiv_2305_17552`)

| Module | Summary of Contents |
| :--- | :--- |
| `Papers/arxiv_2305_17552.lean` | Public umbrella exporting all paper modules (`Papers.arxiv_2305_17552`). |
| `PseudoDisturbance.lean` | Setting (`nextState`, `linearPolicy`, `quadCost`), discounted LQR Bellman–Lyapunov evaluation (`lqrValueMatrix`), PD Class I Gaussian Stein recovery (`pd1GradEstimator`, `pd1TDEstimator`), PD Class II vector value functions & rank preservation (Lemma 2, `lem:pd2`), PD Class III simulator bounds (Lemma 3, `lem:pd3`), and `Fin 2` witnesses. |
| `DiscreteControl.lean` | Continuous MF-GPC outer-product gradient update (`algo:generic`, `sec:grad_deriv`, `eq:stoch_grad`), multivariate/scalar Gaussian score identities, discrete action probability simplex & softmax policies (`eq:discrete_policy`), discrete PD-1 signal (`eq:pd1_discrete`), DMF-GPC (`algo:discrete`), and REINFORCE policy-gradient identities. |
| `ErrataCounterexamples.lean` | `dacComparatorSetScaled`, `frobEquiv`, `paperTransferPsi`, and six formal counterexample theorems on canonical Euclidean and matrix carriers for the compiled statement discrepancies documented in `## Formalization Notes` (Theorem 8 / `thm:main_appendix`, Equation (10) / `eq:state_bound`, Lemma 13 / `lem:lem6-cassel`, Lemma 14 / `lem:smooth`, Equation (9) / `eq:state_unroll`, Lemma 2 / `lem:pd2`). |
| `BanditGPCProb.lean` | Product probability space (`BanditSampleSpace`, `banditMeasure`), clamped hybrid ball/sphere noise (`stepNoise`, `banditNoise`), selector importance weights (`banditSelWeight`), exact hybrid smoothing expectation identity, `O(δ^2 h)` hybrid Taylor bound, and past-window Fubini filtration (`banditFiltration`). |
| `BanditGPC.lean` | Frobenius radius (`frobRadius`), uniform control/state envelopes (`controlEnvelope`, `stateEnvelope`, Lemma 13 / `lem:lem6-cassel`), finite-window evaluator (`windowCostEval`), ball-smoothed idealized cost (`smoothedIdealCost`), exact Frobenius gradient (Lemma 14 / `lem:smooth`), Lipschitz smoothing bounds (Lemma 18 / `lem:smooth2`), and delayed tracking bounds (Lemma 15 / `lem:cost_track`, Lemma 17 / `lem:cost_tracking`). |
| `BanditGPCBias.lean` | Causal closed-loop Bandit GPC stochastic process (`banditGpcGrad`, `banditGpcPolicy`, `banditGpcControl`, `banditGpcState`), filtration adaptedness, almost-sure conditional gradient bias (Lemma 14 / `lem:smooth`), and time-truncated biased delayed OGD expected regret (Lemma 16 / `lem:ogd`). |
| `BanditGPCSmoothness.lean` | Noise transfer matrices (`noiseTransferPhi`), `(h + 1)`-step causal state unrolling (Equation (9) / `eq:state_unroll`), linear-feedback stabilizability (`stabilizedPlant`), partial-gradient-to-Lipschitz bridge, and `ℓ²`/Frobenius gradient smoothness of `smoothedIdealCost` (Lemma 19 / `cassel2020bandit` Lemma 7.2). |
| `BanditGPCRegret.lean` | Unit-scale equivalence (`dacComparatorSetScaled_one_eq`), counterfactual comparator tracking bounds, boundedness below (`bddBelow_sum_dacTraj_cost`), pointwise/expected online cost tracking (`O(δ^2)` for `L`-smooth costs), and Bochner integrability. |
| `BanditGPCUntunedRegret.lean` | Master unoptimized-`(η, δ)` convex and `L`-smooth Bandit GPC expected regret bounds against `sInf` over `dacComparatorSetScaled`. |
| `BanditGPCTunedConsts.lean` | Logarithmic memory length `canonicalMemoryLength`, `banditGpcConvexPrefactor`, `banditGpcSmoothPrefactor`, monotonicity, and pure algebraic 9-term scaling lemmas. |
| `BanditGPCTunedRegret.lean` | Tuned `O(√(du d_min) T^(3/4))` convex and `O((du d_min T)^(2/3))` `L`-smooth Bandit GPC regret bounds (Theorem 9 / `thm:34`) on scaled and unscaled DAC comparator sets. |
| `BanditGPCCanonical.lean` | Canonical instantiation of Theorem 9 (`thm:34`) at `canonicalMemoryLength κ α T` under Assumption 3 growth hypotheses, plus a joint underactuated (`du = 2 < dx = 3`) non-vacuity witness. |
| `MFGPCReduction.lean` | Spectral condition number `condMat`, counterfactual DAC invariance (`transformDacPolicy`), normalized similarity plant/cost (`similarityPlant`, `similarityCost`), stability/growth/smoothness transfer, causal MF-GPC process, and exact samplewise isomorphism (`mfgpc_eq_similarity_banditGpc`). |
| `MFGPCRegret.lean` | Unrescaled and condition-number-rescaled convex/`L`-smooth MF-GPC expected regret bounds (Theorem 4 / `thm`, Theorem 8 / `thm:main_appendix`). |
| `MFGPCSpecializations.lean` | Exact specializations of the MF-GPC regret bounds to PD Class II (Lemma 2 / `lem:pd2`, `pd2Matrix`, `mfgpc_pd2_regret_{convex,smooth}`) and PD Class III (Lemma 3 / `lem:pd3`, `mfgpc_pd3_regret_{convex,smooth}`), plus a concrete non-degenerate `Fin 2` joint witness. |

## Reusable Infrastructure Modules (`PaperLib.Optimization.*`)

- `PaperLib.Optimization.FirstOrder.BanditSmoothing.Measure`: Multi-block product uniform unit-ball (`unitBallPiMeasure`) and unit-sphere (`unitSpherePiMeasure`) probability measures on `EuclideanSpace ℝ (Fin d)` built on `TauCeti.Probability.{uniformBallMeasure,uniformSphereMeasure}`.
- `PaperLib.Optimization.FirstOrder.BanditSmoothing.Smoothing`: Multi-block randomized ball smoothing (`multiBallSmooth`), convexity and Lipschitz preservation, and smooth Taylor remainder bounds (`O(δ^2 h)`), reusing `TauCeti.ballSmooth` and `NonsmoothOptimization.sphereSmoothedFun`.
- `PaperLib.Optimization.FirstOrder.BanditSmoothing.Gradient`: Multi-block Stokes/divergence gradient identity for unit-ball smoothing (built on `TauCeti.integral_ball_inner_grad_eq_toSphere`) and coordinatewise sharpness counterexamples for unit-sphere smoothing.
- `PaperLib.Optimization.FirstOrder.DelayedGradient.Basic`: Deterministic projected online gradient descent with delay `h` (`delayedOGDTraj`) in Hilbert spaces and telescoping inner-product regret (`sum_inner_delayedOGDTraj_sub_le`).
- `PaperLib.Optimization.FirstOrder.DelayedGradient.Stochastic`: Stochastic biased delayed OGD expected regret under martingale-difference filtrations.
- `PaperLib.Optimization.Control.Disturbance.Basic`: Canonical discrete-time linear plant (`LinearPlant`), strongly stable matrices (`IsStronglyStable`), DAC policies (`dacControl`, `dacComparatorSet`), transfer matrices (`transferPsi`), `(h + 1)`-step state unrolling, and comparator invariance.
- `PaperLib.Optimization.Control.Disturbance.Envelope`: Uniform DAC trajectory norm envelopes and finite-window `O(κ^2 (1 - α)^(h-1))` truncation bounds.
- `PaperLib.Optimization.Control.DiscreteLyapunov.Stein`: Schur stability and Stein series `X = Aᵀ X A + Q` for discounted LQR value matrices.

## Source Correspondence

| Source Identifier (`arXiv:2305.17552v1`, compiled `neurips_2023.tex`) | Primary Lean Formalization |
| :--- | :--- |
| Setting (`rl-gpc.tex:2-16`) | `PseudoDisturbance.lean` (`nextState`, `linearPolicy`, `quadCost`, `lqrValueMatrix`) |
| Lemma 1 (`lem:pd1`, `signals.tex:39-43`, restated as Lemma 5 in `pdproof.tex:5-41`) | `PseudoDisturbance.lean` (`integral_pd1GradEstimator_eq`, `integral_pd1TDEstimator_eq`) |
| Lemma 2 (`lem:pd2`, `signals.tex:76-83`, restated as Lemma 6 in `pdproof.tex:43-76`) | `PseudoDisturbance.lean` (`vectorValueMatrix_eq_mul_inv`, `pd2Signal_eq_mulVec`, `injective_pd2Matrix_of_injective`, `isUnit_pd2Matrix_of_isUnit`), `MFGPCSpecializations.lean` (`mfgpc_pd2_regret_{convex,smooth}`) |
| Lemma 3 (`lem:pd3`, `signals.tex:96-98`, restated as Lemma 7 in `pdproof.tex:78-85`) | `PseudoDisturbance.lean` (`norm_pd3Signal_sub_le`, `pd3Signal_eq_of_eq`), `MFGPCSpecializations.lean` (`mfgpc_pd3_regret_{convex,smooth}`) |
| Algorithm 1 & Score Gradient (`algo:generic`, `eq:stoch_grad`, `algorithm.tex:13-72`) | `DiscreteControl.lean` (`mfgpcAction`, `mfgpcGradTerm`, `mfgpcUpdate`, `gaussianScoreGradient_eq`) |
| Discrete Policy, PD-1 & Algorithm 3 (`eq:discrete_policy`, `eq:pd1_discrete`, `algo:discrete`, `discrete.tex:4-36`) | `DiscreteControl.lean` (`actionSimplex`, `softmaxPolicy`, `discretePd1Signal`, `dmfgpcUpdate`, `softmax_reinforce_gradient_eq`, `sum_prod_prob_smul_sum_gradient_log_eq_gradient`) |
| Algorithm 2 (`algo:banditgpc`, `proofs.tex:29-46`) | `BanditGPCProb.lean`, `BanditGPCBias.lean` (`banditGpcGrad`, `banditGpcPolicy`, `banditGpcControl`, `banditGpcState`) |
| Equation (9) (`eq:state_unroll`, `proofs.tex:88-90`) | `BanditGPCSmoothness.lean` (`noiseTransferPhi`, `banditGpcState_unroll`), `Control.Disturbance.Basic` (`ldsTraj_add_eq_unroll`) |
| Equation (10) & Lemma 13 (`eq:state_bound`, `lem:lem6-cassel`, `proofs.tex:120-131`) | `BanditGPC.lean` (`stateEnvelope`, `norm_ldsTraj_scaled_le`, `abs_cost_sub_windowCostEval_le`), `BanditGPCRegret.lean`, `BanditGPCTunedConsts.lean` (`canonicalMemoryLength`) |
| Lemma 14 (`lem:smooth`, `proofs.tex:133-139, 207-235`) | `BanditGPC.lean` (`convexOn_smoothedIdealCost`, `abs_smoothedIdealCost_sub_windowCostEval_le`, `hasGradientAt_smoothedIdealCost`), `BanditGPCBias.lean` (`condExp_banditGpcGrad_sub_smoothedIdealCostGrad_ae_le`) |
| Lemma 15 (`lem:cost_track`, `proofs.tex:147-149, 239-264`) | `BanditGPC.lean` (`abs_cost_sub_windowCostEval_le`) |
| Lemma 16 (`lem:ogd`, `proofs.tex:162-167, 267-285`) | `BanditGPCBias.lean` (`integral_sum_Ico_sub_delayedOGDTraj_le`), `FirstOrder.DelayedGradient.Basic` (`sum_inner_delayedOGDTraj_sub_le`) |
| Lemma 17 (`lem:cost_tracking`, `proofs.tex:175-178, 288-293`) | `BanditGPC.lean` (`norm_frobEquiv_banditGradEst_le`), `BanditGPCBias.lean` (`norm_banditGpcGrad_le`) |
| Lemmas 18–19 (`lem:smooth2`, `proofs.tex:183-186, 296-310`) | `BanditGPCSmoothness.lean` (`l2_grad_lipschitz_multiBallSmooth_windowCostEval`, `frob_grad_lipschitz_smoothedIdealCost`), `BanditGPC.lean` (`abs_smoothedIdealCost_sub_windowCostEval_le_of_smooth`) |
| Theorem 9 (`thm:34`, `proofs.tex:63-68`) | `BanditGPCTunedRegret.lean` (`banditGpc_regret_convex`, `banditGpc_regret_smooth`), `BanditGPCCanonical.lean` (`banditGpc_regret_convex_canonical`, `banditGpc_regret_smooth_canonical`, `exists_banditGpc_underactuated_witness`) |
| Theorem 4 & Theorem 8 (`thm`, `thm:main_appendix`, `algorithm.tex:39-49`, `proofs.tex:7-20`) | `MFGPCReduction.lean` (`mfgpc_eq_similarity_banditGpc`), `MFGPCRegret.lean` (`mfgpc_regret_convex_unrescaled`, `mfgpc_regret_smooth_unrescaled`, `mfgpc_regret_convex`, `mfgpc_regret_smooth`), `MFGPCSpecializations.lean` (`exists_mfgpc_fin2_witness`) |

## Formalization Notes

Six minor statement discrepancies were encountered while formalizing `arXiv:2305.17552v1`
(`neurips_2023.tex`). Each item below is paired with a
self-contained counterexample theorem proved under standard Lean axioms in
`Papers/arxiv_2305_17552/ErrataCounterexamples.lean` together with the repaired statement and all
downstream proofs in the main formalization.

### 1. Comparator-Set Scaling and Step-Size Dependence on $\mathcal{T}$ in Theorem 8 (`proofs.tex:7-20`, `thm:main_appendix`, `arXiv:2305.17552v1`)

- **Compiled statement**: Theorem 8 (`proofs.tex:7-16`,
  `thm:main_appendix`; see also Theorem 4 in `algorithm.tex:39-46`, `thm`)
  states that running Algorithm 2 (`algo:banditgpc`) using $\hat{\mathbf{w}}_t = \mathcal{T}\mathbf{w}_t$
  in place of $\mathbf{w}_t$ with step size $\eta = \sqrt{d_{\min}/d_u}\,T^{-3/4}$ and exploration
  radius $\delta = \sqrt{d_u d_{\min}}\,T^{-1/4}$ achieves regret
  $\widetilde{\mathcal{O}}(\sqrt{d_u d_{\min}}\,\mathrm{poly}(\|\mathcal{T}\|\|\mathcal{T}^{-1}\|)\,T^{3/4})$
  for convex costs and $\widetilde{\mathcal{O}}(\mathrm{poly}(\|\mathcal{T}\|\|\mathcal{T}^{-1}\|)\,(d_u d_{\min} T)^{2/3})$
  for $L$-smooth costs against $\inf_{M \in \mathcal{M}} \sum_t c_t(\mathbf{x}_t^M, \mathbf{u}_t^M)$.
  Its proof (`proofs.tex:18-20`) observes that any comparator $M \in \mathcal{M}$ acting on
  $\mathbf{w}_s$ is realized on $\hat{\mathbf{w}}_s = \mathcal{T}\mathbf{w}_s$ by
  $M'_i = M_i \mathcal{T}^{-1}$ in a policy class $\mathcal{M}'$ whose radius is scaled by
  $\|\mathcal{T}^{-1}\|$ under disturbance bound $W' = \|\mathcal{T}\| W$.
- **Counterexamples**:
  1. *Unscaled projection set*: If Euclidean projection in Algorithm 2 is performed onto the
     unscaled set $\mathcal{M}$ rather than the scaled policy class $\mathcal{M}'$ with radius
     factor $R \ge \|\mathcal{T}^{-1}\|$, then for $\mathcal{T} = \frac{1}{4} I_1$
     ($\|\mathcal{T}\|\|\mathcal{T}^{-1}\| = 1$) on the $(1, 1/2)$-strongly stable plant
     $x_{t+1} = \frac{1}{2} x_t + u_t + w_t$ with $w_t = e_0$ and linear convex $0$-smooth cost
     $c(x, u) = x_0$, the comparator $M^*_1 = -1 \in \mathcal{M}$ incurs $0$ cumulative cost
     (`Papers.arxiv_2305_17552.erratumMstar_zero_traj_and_cost`), whereas every policy trajectory
     in $\mathcal{M}$ acting on $\hat{w}_t = \frac{1}{4} w_t$ with $T \ge 256$ incurs cumulative
     cost at least $T - 2$ (`Papers.arxiv_2305_17552.erratum_main_appendix_unscaled_comparator`).
  2. *Condition-number-only scaling under unrescaled $\eta$*: Even when projecting onto
     $\mathcal{M}'$ scaled by $\|\mathcal{T}^{-1}\|$, if the step size $\eta = T^{-3/4}$ is not
     rescaled by $\|\mathcal{T}\|^{-2}$, the gradient scale shrinks with $\|\mathcal{T}\|$ while the
     comparator diameter grows with $\|\mathcal{T}^{-1}\|$, so the bound depends polynomially on
     $\|\mathcal{T}\|$ and $\|\mathcal{T}^{-1}\|$ individually rather than solely on the condition
     number $\|\mathcal{T}\|\|\mathcal{T}^{-1}\|$. For $\mathcal{T} = T^{-3} I_1$
     ($\|\mathcal{T}\|\|\mathcal{T}^{-1}\| = 1$, $T \ge 256$) initialized at $M^1 = 0 \in \mathcal{M}'$,
     iterates move by at most $6 T^{-7/2}$ per round and incur cumulative cost at least
     $\frac{1}{2} T - 2$ against $0$ comparator cost
     (`Papers.arxiv_2305_17552.erratum_main_appendix_condition_number_only`).
- **Resolution**: `Papers/arxiv_2305_17552/MFGPCRegret.lean` projects onto `dacComparatorSetScaled`
  with scale factor $R \ge \|\mathcal{T}^{-1}\|$ and proves both (a) the unrescaled-$(\eta, \delta)$
  regret bounds ($\eta$ as written in `proofs.tex:8`) with explicit polynomial dependence on
  $\max(\|\mathcal{T}\|, \|\mathcal{T}^{-1}\|, 1)$ (`mfgpc_regret_convex_unrescaled`,
  `mfgpc_regret_smooth_unrescaled`), and (b) the norm-rescaled step-size bounds ($\eta$ scaled by
  $\|\mathcal{T}\|^{-2}$) whose polynomial prefactor depends purely on the condition number
  $\|\mathcal{T}\|\|\mathcal{T}^{-1}\|$ (`mfgpc_regret_convex`, `mfgpc_regret_smooth`).

### 2. Exploration-Radius Contribution to the State/Control Norm Envelope (`proofs.tex:120, 127`, Equation (10) / `eq:state_bound`, Lemma 13 / `lem:lem6-cassel`, `arXiv:2305.17552v1`)

- **Compiled statement**: Equation (10) (`proofs.tex:120`,
  `eq:state_bound`) sets $D_{x,u} = \max(10 \alpha^{-1} \kappa^4 W (h\kappa + 1), 1)$, and
  Lemma 13(1) (`proofs.tex:127`, `lem:lem6-cassel`) asserts
  $\|\mathbf{x}_t\|, \|\mathbf{u}_t\| \le D_{x,u}$ when playing
  $\mathbf{u}_t = \sum_{i=1}^h M^t_i \mathbf{w}_{t-i} + \delta \mathbf{n}_t$.
- **Counterexample**: When $W = 0$, $\max(10 \alpha^{-1} \kappa^4 W (h\kappa + 1), 1) = 1$
  regardless of $\kappa$, $\alpha$, and $\delta$. On $d_x = d_u = 1$ with $A = 0$, $B = 4 I_1$
  ($\kappa = 4, \alpha = 1/2$), $W = 0$, $\delta = 1/2$, $M^1 = 0$, and $n_1 = e_0 \in \mathbb{S}_1$,
  the state at $t = 2$ satisfies $\|x_2\| = 2 > 1 = D_{x,u}$
  (`Papers.arxiv_2305_17552.erratum_state_bound_zero_disturbance`).
- **Resolution**: `Papers/arxiv_2305_17552/BanditGPC.lean` defines
  `controlEnvelope κ α W δ R = 2 * R * κ ^ 4 * W / α + δ` and
  `stateEnvelope κ α W δ R = max (κ ^ 2 * (κ * controlEnvelope κ α W δ R + W) / α) 1`, proving
  uniform bounds $\|\mathbf{u}_t\| \le \mathrm{controlEnvelope} \le \mathrm{stateEnvelope}$ and
  $\|\mathbf{x}_t\| \le \mathrm{stateEnvelope}$ for all $t$
  (`Papers.arxiv_2305_17552.norm_ldsTraj_scaled_le`).

### 3. One-Sided vs. Two-Sided Stage-Cost Growth Bound (`proofs.tex:55-56, 127, 177`, Lemma 13 / `lem:lem6-cassel`, Lemma 17 / `lem:cost_tracking`, `arXiv:2305.17552v1`)

- **Compiled statement**: Assumption 3 (`proofs.tex:55-56`) imposes
  only the upper bound $c_t(\mathbf{x}, \mathbf{u}) \le C \max\{D^2, 1\}$ on
  $\|\mathbf{x}\|, \|\mathbf{u}\| \le D$, whereas Lemma 13(1) (`proofs.tex:127`) and Lemma 17
  (`proofs.tex:177, 291`, `lem:cost_tracking`) use the two-sided bound
  $|c_t(\mathbf{x}_t, \mathbf{u}_t)| \le C D_{x,u}^2$ to bound $\|\widehat{\nabla}_t\|$.
- **Counterexample**: The constant convex $0$-smooth function $c(x, u) = -100$ on
  $\mathbb{R}^1 \times \mathbb{R}^1$ satisfies $c(x, u) \le 1 \cdot \max\{D^2, 1\}$ and
  $\|\nabla_x c\| = \|\nabla_u c\| = 0 \le 1 \cdot \max\{D, 1\}$ at $C = G = D = 1$, while
  $|c(x, u)| = 100 > 1 = C D^2$ (`Papers.arxiv_2305_17552.erratum_one_sided_cost_bound`).
- **Resolution**: Gradient-norm and regret theorems in `BanditGPC.lean`, `BanditGPCBias.lean`,
  `BanditGPCRegret.lean`, and `MFGPCRegret.lean` assume the two-sided magnitude bound
  $|c_t(\mathbf{x}, \mathbf{u})| \le C \max(D^2, 1)$ (giving $|c_t(\mathbf{x}, \mathbf{u})| \le C D_{x,u}^2$
  for $D_{x,u} \ge 1$) and retain the explicit parameter $C$ in `banditGradBound`.

### 4. Unit-Ball vs. Unit-Sphere Smoothing in the Single-Point Gradient Identity (`proofs.tex:109-110, 216-226`, Lemma 14 / `lem:smooth`, `arXiv:2305.17552v1`)

- **Compiled statement**: `proofs.tex:109-110` defines the smoothed
  window cost $F_{t,\delta}(\mathbf{u}_{1:h}) = \mathbb{E}_{\mathbf{n}_{1:h} \sim \mathbb{S}_{d_u}}[F_t(\mathbf{u}_{1:h} + \delta \mathbf{n}_{1:h})]$
  using uniform unit-sphere perturbations and the proof of Lemma 14 (`proofs.tex:216-225`, `lem:smooth`) equates
  $\nabla_{\mathbf{u}_i} F_{t,\delta}(\mathbf{u}_{1:h})$ with
  $\mathbb{E}_{\mathbf{n}_{1:h} \sim \mathbb{S}_{d_u}}[\frac{d_u}{\delta} F_t(\mathbf{u}_{1:h} + \delta \mathbf{n}_{1:h}) \mathbf{n}_i]$
  citing Lemma 6.7 of Hazan (2016).
- **Counterexamples**: By Stokes' theorem on the unit ball, the spherical estimator
  $(d_u / \delta)\,\mathbb{E}_{v \sim \mathbb{S}_{d_u}}[f(u + \delta v) v]$ equals the gradient of
  the unit-ball smoothed function $\mathbb{E}_{z \sim \mathbb{B}_{d_u}}[f(u + \delta z)]$, not
  the unit-sphere smoothed function: for $d_u = 1$, $f(u) = u_0^3$, and $\delta = 1$ at $u = 0$,
  the derivative of the unit-sphere smoothed function is $3$ whereas the spherical estimator evaluates
  to $1 \ne 3$ (`Papers.arxiv_2305_17552.erratum_sphere_smooth_deriv_ne_estimator`; see also
  `Optimization.exists_sphereSmooth_gradient_ne_estimator` and
  `Optimization.exists_multiBallSmooth_gradient_ne_spherePi_estimator`).
- **Resolution**: `Papers/arxiv_2305_17552/BanditGPC.lean` defines `smoothedIdealCost` via
  multi-block unit-ball smoothing (`Optimization.multiBallSmooth`) and proves its exact Frobenius
  gradient (`hasGradientAt_smoothedIdealCost`), while `Papers/arxiv_2305_17552/BanditGPCProb.lean`
  defines the causal i.i.d. hybrid ball/sphere action perturbation process (`banditStepMeasure` and
  importance selector weights `banditSelWeight`) whose conditional expectation matches the exact
  gradient of `smoothedIdealCost` (`integral_hybrid_window_eq`) while preserving unit-norm action
  perturbations and the $\widetilde{\mathcal{O}}(\sqrt{d_u d_{\min}}\,T^{3/4})$ and
  $\widetilde{\mathcal{O}}((d_u d_{\min} T)^{2/3})$ regret bounds.

### 5. Transfer-Matrix Indexing in State Unrolling (`proofs.tex:77-79, 89`, Equation (9) / `eq:state_unroll`, `arXiv:2305.17552v1`)

- **Compiled statement**: `proofs.tex:78` defines
  $\Psi_i(M^{1:h}) = A^i \mathbf{1}_{i \le h} + \sum_{j=1}^h A^j B M^{h-j+1}_{i-j-1} \mathbf{1}_{i-j-1 \in [1, h]}$
  and Equation (9) (`proofs.tex:89`, `eq:state_unroll`) writes
  $\mathbf{x}_{t+1} = A^{h+1} \mathbf{x}_{t-h} + \sum_{i=0}^{2h} \Psi_i(M^{1:h}) \mathbf{w}_{t-i} + \delta \sum_{i=0}^{h-1} \Phi_i \mathbf{n}_{t-i}$.
- **Counterexample**: Because $\mathbf{u}_t = \sum_{k=1}^h M^t_k \mathbf{w}_{t-k}$ enters
  $\mathbf{x}_{t+1} = A\mathbf{x}_t + B\mathbf{u}_t + \mathbf{w}_t$ at power $A^0 B$ ($j = 0$),
  starting the sum at $j = 1$ with lag $i - j - 1 \ge 1$ omits the $j = 0$ contribution (and
  unrolling $h + 1$ steps from $\mathbf{x}_{t-h}$ to $\mathbf{x}_{t+1}$ likewise involves $h + 1$
  noise terms $i = 0, \dots, h$). For $d_x = d_u = 1$, $h = 1$, $A = 0$, $B = 1$, $M^1_1 = 1$,
  $x_0 = 0$, $w_0 = e_0$, $w_1 = 0$, and $\delta = 0$, the true state is $x_2 = e_0$ while the
  literal unrolled expression (`paperTransferPsi`) evaluates to $0 \ne e_0$
  (`Papers.arxiv_2305_17552.erratum_transfer_psi_indexing`).
- **Resolution**: `Optimization.transferPsi` sums over $j \in \{0, \dots, h\}$ with lag
  $i - j \in \{1, \dots, h\}$, and `Optimization.ldsTraj_add_eq_unroll` /
  `Papers.arxiv_2305_17552.banditGpcState_unroll` establish the exact $(h + 1)$-step state
  unrolling identity for all $t \ge h$.

### 6. Discount Factor $\gamma$ in PD Class II Linear Recovery and Rank Preservation (`signals.tex:63, 76-83`, Lemma 2 / `lem:pd2`; `pdproof.tex:55-75`, `arXiv:2305.17552v1`)

- **Compiled statement**: Lemma 2 (`signals.tex:76-83`,
  `lem:pd2`) and its proof (`pdproof.tex:55-75`) compute
  the PD-2 signal $\hat{\mathbf{w}}_t = \mathbf{c}(\mathbf{x}_t) + \gamma \mathbf{V}^{\mathbf{c}}_\pi(\mathbf{x}_{t+1}) - \mathbf{Q}^{\mathbf{c}}_\pi(\mathbf{x}_t, \mathbf{u}_t)$
  for linear cost $\mathbf{c}(x) = L x$ as $\hat{\mathbf{w}}_t = L(I - \gamma A_\pi)^{-1}\mathbf{w}_t$,
  concluding that $T$ is full rank whenever $L$ is full rank and $A_\pi$ is stable.
- **Counterexample**: Substituting the Bellman relation
  $\mathbf{Q}^{\mathbf{c}}_\pi(\mathbf{x}_t, \mathbf{u}_t) = \mathbf{c}(\mathbf{x}_t) + \gamma \mathbf{V}^{\mathbf{c}}_\pi(A\mathbf{x}_t + B\mathbf{u}_t)$
  retains the leading factor $\gamma$, giving $\hat{\mathbf{w}}_t = \gamma L(I - \gamma A_\pi)^{-1}\mathbf{w}_t$.
  On $d_x = d_u = d_w = 1$ with $A = 0$, $B = 1$, $K_\pi = 0$, $L = 1$, and $w = e_0$, at
  $\gamma = 1/2$ the PD-2 signal equals $\frac{1}{2} e_0 \ne e_0 = L(I - \frac{1}{2} A_\pi)^{-1} w$,
  and at $\gamma = 0$ the PD-2 signal vanishes identically (`0`), so $T = 0$ is not full rank
  despite $L = 1$ being invertible and $A_\pi = 0$ being Schur stable
  (`Papers.arxiv_2305_17552.erratum_pd2_missing_discount_factor`).
- **Resolution**: `Papers/arxiv_2305_17552/PseudoDisturbance.lean` proves the exact linear recovery
  formula $\hat{\mathbf{w}}_t = \gamma L(I - \gamma A_\pi)^{-1}\mathbf{w}_t$
  (`pd2Signal_eq_mulVec`) for $0 \le \gamma \le 1$ and Schur-stable $A_\pi$, and proves full-rank
  and invertibility preservation under the explicit hypothesis $\gamma \ne 0$
  (`injective_pd2Matrix_of_injective`, `isUnit_pd2Matrix_of_isUnit`).
