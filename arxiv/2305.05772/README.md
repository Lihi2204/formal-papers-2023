# Spiking Neural Networks in the Alexiewicz Topology: A New Perspective on Analysis and Error Bounds

Lean 4 formalization of Bernhard A. Moser and Michael Lunglmayr, *"Spiking Neural Networks in the Alexiewicz Topology: A New Perspective on Analysis and Error Bounds"*, `arXiv:2305.05772v1` (2023), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Spiking Neural Networks in the Alexiewicz Topology: A New Perspective on Analysis and Error Bounds*
- **Author(s)**: Bernhard A. Moser, Michael Lunglmayr
- **Copyright**: Copyright © 2023 Bernhard A. Moser, Michael Lunglmayr (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.05772 (`arXiv:2305.05772v1`); arXiv cs.NE (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Results

All theoretical definitions, lemmas, propositions, theorems, and corollaries of `arXiv:2305.05772v1` are formalized in Lean 4 under standard Lean axioms, built atop the exponentially damped Alexiewicz and discrepancy norm library in `PaperLib.Analysis.AlexiewiczNorm.{Basic,Decomposition,Continuum}` and `PaperLib.MeasureTheory.Integral.PiecewiseLeibniz`:

- **Section 2 (`Preliminaries`, `LIF.lean` & `DiscreteLIF.lean`)**:
  - Finite signed Dirac spike trains on `ℝ →₀ ℝ`, continuous-time leaky integrate-and-fire (LIF) operator `lif` with *reset-to-zero*, *reset-by-subtraction*, and *reset-to-mod* re-initialization modes (`ResetMode`, `fireSpike`), single-spike formula (`lif_single`, `lif_resetToMod_single`), oddness (`lif_neg`), joint scaling (`lif_scale`), translation and time-dilation equivariance (`lif_mapDomain_add`, `lif_mapDomain_mul`), and sub-threshold equivalence (`lif_eq_zero_iff`).
  - Discrete-time LIF models (`discreteLifPaper` for literal Algorithm 1  and `discreteLif` for the post-reset decay recurrence, proving `discreteLif_resetToMod_quantization` and `discreteLif_nonvacuity_witness`).
  - Layered feedforward spiking neural networks (`FeedforwardSNN`, `FeedforwardSNN.eval`).
- **Sections 3.1–3.2 (`Alexiewicz Topology` & `Spike Train Quantization`, `ContinuousLIF.lean`, `MeanValueGrid.lean`, & `Quantization.lean`)**:
  - Sub-threshold closure in `MeasureTheory.AlexiewiczSpace α` (`lif_preimage_zero_eq`, `closure_lif_preimage_zero_mem_iff`), Alexiewicz–discrepancy norm equivalence (`alexiewicz_discrepancy_equiv`), threshold-infimum and time-dilation norm identities (`alexiewiczNorm_eq_sInf_lif_eq_zero`, `alexiewiczNorm_lif_time_scale`), and lower bidiagonal unit-ball geometry (`unitBall_alexiewicz_zero_eq_bidiagonal_image`, Appendix B ).
  - Dirac spike-train quantization `‖LIF_{ϑ, α}(η) - η‖_{A, α} < ϑ`, integer-multiple output amplitudes, residual annihilation, and LIF idempotence (`lif_resetToMod_quantization`, `lif_resetToMod_amplitudes_int_mul`, `lif_resetToMod_sub_self_eq_zero`, `lif_resetToMod_idempotent`, Appendix C ).
  - Genuine continuous-time first-hitting-time LIF quantization (`continuousLif`, `continuousLif_pointwise_lt`, `continuousLif_quantization`, `continuousLif_finiteGrid_lt`), mean-value grid discretization (`exists_mean_value_impulse_on_Icc`, `exists_mean_value_grid_discretization`), two-spike non-vacuity witness (`continuousLif_nonvacuity_two_spikes`), and continuum strict-inequality counterexample (`continuousLif_strict_quantization_counterexample`).
  - `2ϑ`-quasi-isometry and `ϑ → 0⁺` asymptotic isometry (`lif_quasi_isometry`, `lif_asymptotic_isometry`), non-asymptotic and `O(Δt^2)` time-lag bounds (`lif_lag_bound`, `lif_lag_bound_asymp`, Appendix E ), threshold-perturbation bound (`lif_threshold_perturbation_bound`, `iSup_lif_threshold_perturbation_bound`), and unit-norm / `ϑ`-scaled spike-train decomposition (`lif_unit_decomposition_one`, `lif_scaled_unit_decomposition`, `decomposition_four_spike_witness`, `decomposition_twelve_spike_witness`, Appendix D ).
- **Section 3.3 (`Additive Spike Errors and a Resonance Phenomenon`, `Stability.lean` & `ResonanceSNN.lean`)**:
  - Additive error bound `‖LIF_{ϑ, α}(η + ν) - LIF_{ϑ, α}(η)‖_{A, α} ≤ ϑ` for `‖ν‖_{A, α} ≤ ϑ` at `α ∈ {0, ∞}` (`lif_additive_bound_zero`, `lif_additive_bound_top`, `lif_additive_bound`, Appendix F ).
  - Optimal threshold-independent Lipschitz-style amplification factor `lifLipConst` (`γ(α)`), universal bound `γ(α) ≤ 3` (`lifLipConst_le_three`), scale invariance (`lifLipConst_eq_sSup_scaled`), single-neuron Lipschitz-style bound (`lif_lipschitz_bound`, `iSup_lif_lipschitz_bound`), exact endpoints `lifLipConst_zero` (`γ(0) = 1`) and `lifLipConst_top` (`γ(∞) = 1`), and resonance lower bound `two_le_lifLipConst_of_pos` / `lifLipConst_mem_Icc_of_pos` (`γ(α) ∈ [2, 3]` for `0 < α < ∞`) via the three-spike witness (`resonance_example_nu_norm`, `resonance_example_eval`, `resonance_example_eval_zero`, `resonance_example_eval_top`).
  - Global layer-wise Lipschitz-style bound for feedforward SNNs (`FeedforwardSNN.bound`, `FeedforwardSNN.lipschitz_bound`, `FeedforwardSNN.iSup_lipschitz_bound`, `FeedforwardSNN.boundLayer_zero_or_top`), endpoint consistency (`FeedforwardSNN.bound_le_paperBound_of_zero_or_top`), literal `Γ_α` counterexample (`FeedforwardSNN.paper_eq_SNNBound_counterexample`), and the three-layer SNN witness (`threeLayerSNN`, `FeedforwardSNN.witness_threeLayer_eq_SNNexp`).

Section 4 (`Evaluation`) reports numerical simulations and plots (beyond the three-layer weight specification  formalized in `ResonanceSNN.lean`), which lie outside the scope of deductive theorem proving.

## Formalization Notes

During formalization of `arXiv:2305.05772v1` (`AlexSNN.tex`), four minor statement adjustments were identified, each documented with a Lean counterexample and a sharp repaired theorem:

1. **Post-decay discharge subtraction in Algorithm 1 (, `AlexSNN.tex:291-321, 470`)**:
   - Step 1 of Algorithm 1 updates $u_{n+1} \coloneqq \beta u_n + \hat{a}_n - \hat{b}_n$, subtracting $\hat{b}_n$ *after* multiplying $u_n$ by $\beta$ rather than *before* decaying by $\beta$. For $\vartheta = 1$, $\beta = 9/10$, and $\hat{a} = 20\,\delta_0$, `Papers.arxiv_2305_05772.discreteLifPaper_quantization_counterexample` proves that Algorithm 1 emits $\hat{b} = 20\,\delta_1 - 2\,\delta_2$ and violates the `< ϑ` bound claimed at line 470 both unshifted and under a 1-step alignment shift.
   - Using the post-reset decay recurrence $u_{n+1} \coloneqq \beta(u_n - \hat{b}_n) + \hat{a}_{n+1}$ (`Papers.arxiv_2305_05772.discreteLif`), `Papers.arxiv_2305_05772.discreteLif_resetToMod_quantization` proves the strict bound `alexiewiczSeqNorm β (discreteLif .resetToMod ϑ β a - a) < ϑ` for all $\vartheta > 0$, $\beta \in [0, 1]$, and finitely supported $\hat{a}$.

2. **Strict vs. non-strict inequality for piecewise continuous inputs (, `AlexSNN.tex:476-480`)**:
   - Theorem  states strict inequality `< ϑ` in the continuum Alexiewicz norm for piecewise continuous inputs. While strict inequality holds pointwise at every $t \ge 0$ (`Papers.arxiv_2305_05772.continuousLif_pointwise_lt`) and over any finite grid (`Papers.arxiv_2305_05772.continuousLif_finiteGrid_lt`), the continuous damped integral approaches $\vartheta$ from below just before a firing time. For $\vartheta = 1$, $\alpha = 0$, and $f = \mathbf{1}_{[0,1]}$, `Papers.arxiv_2305_05772.continuousLif_strict_quantization_counterexample` proves `continuousLif 1 0 f 1 = Finsupp.single 1 1` and `integralAlexiewiczDiscrepancy 0 (continuousLif 1 0 f 1) f = 1`.
   - The sharp non-strict continuum bound `integralAlexiewiczDiscrepancy α (continuousLif ϑ α f T) f ≤ ϑ` is proved in `Papers.arxiv_2305_05772.continuousLif_quantization`.

3. **Threshold scaling in spike train decomposition (, `AlexSNN.tex:590-602`)**:
   - Theorem  states that for general $\vartheta > 0$, $\psi = \mathrm{LIF}_{\vartheta, \alpha}(\eta)$ (with amplitudes in $\vartheta\mathbb{Z}$) decomposes into $a = \|\psi\|_{A, 0}$ spike trains $\Delta\eta_r$ of $\|\Delta\eta_r\|_{A, 0} = 1$, whereas the proof (line 606) sets $\vartheta = 1$. For general $\vartheta \ne 1$, `Papers.arxiv_2305_05772.spike_train_decomposition_nonunit_counterexample` exhibits $\vartheta = 2$ (where no $2\mathbb{Z}$-valued train has unit norm) and $\vartheta = 1/2$ (where $\|\psi\|_{A, 0} = 1/2 \notin \mathbb{N}$).
   - `Papers.arxiv_2305_05772.lif_unit_decomposition_one` proves the exact unit-norm statement at $\vartheta = 1$, and `Papers.arxiv_2305_05772.lif_scaled_unit_decomposition` proves the sharp general-$\vartheta > 0$ decomposition $\psi = \sum_{r=0}^{m-1} \vartheta \cdot \Delta_r$ with $(m : \mathbb{R}) = \|\psi\|_{A, 0} / \vartheta$ and $\|\Delta_r\|_{A, 0} = 1$.

4. **Layer-wise rounding placement in the SNN Lipschitz-style bound (, , `AlexSNN.tex:855-880`)**:
   - At $\vartheta = 1$,  writes layer-wise compositions using $\Gamma_\alpha(x) \coloneqq \lceil \gamma(\alpha)\,x \rceil$, placing $\gamma(\alpha)$ inside the ceiling rather than outside as in  ($x \mapsto \gamma(\alpha)\lceil x \rceil$). At $\alpha \in \{0, \infty\}$ (where $\gamma(\alpha) = 1$), the two expressions coincide (`Papers.arxiv_2305_05772.FeedforwardSNN.bound_le_paperBound_of_zero_or_top`). For $\alpha = 1$ (where $\gamma(1) \in [2, 3]$), `Papers.arxiv_2305_05772.FeedforwardSNN.paper_eq_SNNBound_counterexample` constructs a 1-layer SNN with weight $1/10$ for which both `paperBound` and `paperBoundNoInner` evaluate to $1$, whereas the perturbed output difference attains Alexiewicz norm $21/20 > 1$.
   - The sharp layer-wise bound using $x \mapsto \gamma(\alpha)\lceil x / \vartheta \rceil \vartheta$ is proved for arbitrary $\vartheta > 0$, $\alpha \in [0, \infty]$, and depth $L \in \mathbb{N}$ in `Papers.arxiv_2305_05772.FeedforwardSNN.lipschitz_bound` and `Papers.arxiv_2305_05772.FeedforwardSNN.iSup_lipschitz_bound`.

## Module Map

| File | Namespace | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2305_05772.lean` | `Papers.arxiv_2305_05772` | Root export importing all seven submodules |
| `Papers/arxiv_2305_05772/LIF.lean` | `Papers.arxiv_2305_05772` | `ResetMode`, `fireSpike`, continuous-time Dirac `lif`, `FeedforwardSNN` |
| `Papers/arxiv_2305_05772/DiscreteLIF.lean` | `Papers.arxiv_2305_05772` | Algorithm 1 `discreteLifPaper` counterexample & repaired `discreteLif` |
| `Papers/arxiv_2305_05772/ContinuousLIF.lean` | `Papers.arxiv_2305_05772` | First-hitting-time `continuousLif` & repaired continuum quantization |
| `Papers/arxiv_2305_05772/MeanValueGrid.lean` | `Papers.arxiv_2305_05772` | Strict-inequality counterexample, multi-spike witness, finite-grid & mean-value discretization |
| `Papers/arxiv_2305_05772/Quantization.lean` | `Papers.arxiv_2305_05772` | Sub-threshold closure, Dirac quantization, quasi-isometry, lag/threshold bounds, decomposition |
| `Papers/arxiv_2305_05772/Stability.lean` | `Papers.arxiv_2305_05772` | Additive bounds for `α ∈ {0, ∞}`, `lifLipConst`, single-neuron Lipschitz bound |
| `Papers/arxiv_2305_05772/ResonanceSNN.lean` | `Papers.arxiv_2305_05772` | Resonance witness, `γ(α) ∈ [2, 3]`, SNN bound,  counterexample, `threeLayerSNN` |
| `Papers/arxiv_2305_05772/formalization.yaml` | — | Package metadata (`v0.4`) |
