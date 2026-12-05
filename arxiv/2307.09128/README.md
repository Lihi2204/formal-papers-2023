# Formalization of *Structural sensitivity of chaotic dynamics in Hastings-Powell's model* (`arXiv:2307.09128v1`)

## Source & Attribution

- **Title**: *Structural sensitivity of chaotic dynamics in Hastings-Powell's model*
- **Author(s)**: Indrajyoti Gaine, Swadesh Pal, Poulami Chatterjee, Malay Banerjee
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2307.09128 (`arXiv:2307.09128v1`, submitted 2023-07-18); arXiv math.DS
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` and `formalization.yaml` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the analytical model, equilibrium analysis, local stability and instability theory, saddle-node and transcritical bifurcation analyses, sound Hopf spectral results, and Table 1 / Table 2 threshold and stability regime certifications of `Arxiv_submission.tex` (`arXiv:2307.09128v1`), strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external `megatheorem` axioms.

**Important scope notice**: Three local statement discrepancies in Section 3 and Section 4.2 are documented with explicit counterexamples and sharp repairs under `## Formalization Notes` below. In addition, three key analytical claims in Section 4.3 (`Arxiv_submission.tex:271, 273, 275`) and the corresponding general framing in the Abstract (`Arxiv_submission.tex:47`) do not hold as stated under the standing hypotheses of the paper; these claims are formally disproved under standard Lean axioms in `HopfRefutations.lean` (and corroborated on Table 1 in `Models.lean`), with joint satisfiability of all standing hypotheses (I)–(IV), (a)–(d), and parameter bounds on `(a₁, b₁, a₂, b₂, d₁) = (4, 2, 3, 12, 7/10)` certified by `Papers.«arxiv-2307.09128».witness_standing_hypotheses`. Numerical ODE trajectory integrations, period-doubling cascades, limit-cycle branches, boundary crises, and time-evolution plots in Section 5 (`Arxiv_submission.tex:317-375`, Figures 3–5) and Section 6 (`Arxiv_submission.tex:376-386`) are simulation observations rather than analytical theorems and are not formalized.

## Refuted Key Results

- Identity 4.3a (Arxiv_submission.tex:271) (`arXiv:2307.09128v1`): Section 4.3 derivative formula claiming $d\Delta/dd_2 = z_* f_2'(y_*)(f_1(x_*) - d_1 - z_* f_2'(y_*)) \neq 0$, disproved by `Papers.«arxiv-2307.09128».not_delta_deriv_formula_and_ne_zero`. Downstream results not formalized (depend on refuted Identity 4.3a): the general upper bound at `Arxiv_submission.tex:275` and Abstract (`Arxiv_submission.tex:47`).
- Identity 4.3b (Arxiv_submission.tex:273) (`arXiv:2307.09128v1`): Section 4.3 derivative/monotonicity formulas claiming $P_1'(d_2) = z_* f_2'(y_*) > 0$ and $P_2'(d_2) = -z_*/y_* < 0$, disproved by `Papers.«arxiv-2307.09128».not_P1_strictMono_and_P2_strictAnti` on `(0, 285/1478)`. Downstream results not formalized (depend on refuted Identity 4.3b): the general upper bound at `Arxiv_submission.tex:275` and Abstract (`Arxiv_submission.tex:47`).
- Section 4.3 Hopf Threshold Bound (Arxiv_submission.tex:275) (`arXiv:2307.09128v1`): Section 4.3 and Abstract (`Arxiv_submission.tex:47`) upper bound claiming at most two Hopf bifurcation thresholds ("Here we prove the existence of two Hopf-bifurcation thresholds", `Arxiv_submission.tex:47`; cited as prose Theorem 4.3 (Arxiv_submission.tex:275) since `Arxiv_submission.tex` uses no numbered `\begin{theorem}` environments), disproved by `Papers.«arxiv-2307.09128».not_hopf_at_most_two_thresholds` constructing three strictly ordered Hopf thresholds in `(0, 285/1478)`. Downstream results not formalized (depend on refuted Section 4.3 Hopf Threshold Bound): the general upper-bound claim itself (`Arxiv_submission.tex:275`, `Arxiv_submission.tex:47`); the independent Table 1 and Table 2 two-Hopf-threshold theorems of Section 5 are formalized in `Models.lean`.

## Formalization Notes

### Local Statement Repairs (Sections 3 and 4.1–4.2)

1. **Root count at $y_* \beta_1 = 1$ (`Arxiv_submission.tex:139, 152`, `fig:figinterior2(b)`, `arXiv:2307.09128v1`)**:
   - *Source statement*: Figure 1(b) caption (`Arxiv_submission.tex:139`) states "two roots for $y_*\beta_1=1$" in $[0, 1]$, and Section 3 (`Arxiv_submission.tex:152`) states that $1-x = y_{*}\tilde{f}_{1}(x)$ has two solutions for $x$ when $y_{*}\beta_{1} = 1$.
   - *Mathematical analysis*: Because $\tilde{f}_1(0) = \beta_1$, $y_* \beta_1 = 1$ makes $x = 0$ a boundary root. By strict concavity of $x \mapsto 1 - x - y_* \tilde{f}_1(x)$ (from condition (c) $\tilde{f}_1'' > 0$) and negativity at $x = 1$, a positive root $x_\bullet \in (0, 1)$ exists if and only if $y_* \tilde{f}_1'(0) < -1$. When $y_* \tilde{f}_1'(0) \ge -1$, $x = 0$ is the unique nonnegative root.
   - *Counterexample and repair*: `Papers.«arxiv-2307.09128».not_always_two_roots_when_yStar_mul_beta1_eq_one` (`Equilibria.lean`) constructs the Holling type II system $(a_1, b_1, a_2, b_2, d_1, d_2) = (2, 1/4, 1, 1, 1/2, 1/3)$ with $y_* = 1/2$, satisfying all standing hypotheses (I)–(IV) and (a)–(d), $0 < d_1 < f_1(1)$, $f_2(y_*) = d_2$, and $y_* \beta_1 = 1$, yet admitting zero positive roots. `Papers.«arxiv-2307.09128».pos_root_iff_of_mul_eq_one` proves that when $y_* > 0$ and $y_* \beta_1 = 1$, $x = 0$ is a root and a unique positive root exists iff $y_* \tilde{f}_1'(0) < -1$.

2. **Missing hypothesis $y_* \beta_1 > 1$ for two positive roots below $d_2^S$ (`Arxiv_submission.tex:155`, `arXiv:2307.09128v1`)**:
   - *Source statement*: Section 3 (`Arxiv_submission.tex:155`) states unconditionally that for $d_2 < d_2^S$, the equation $1-x = y_{*}\tilde{f}_{1}(x)$ has two positive solutions $x_\star < x_\bullet$.
   - *Mathematical analysis*: Since $f_2$ is strictly increasing with $f_2(0) = 0$, decreasing $d_2$ below $d_2^S$ decreases $y_*$ toward $0$. Once $d_2 \le f_2(1/\beta_1)$, one has $y_* \beta_1 \le 1$, yielding at most one positive root. Two positive roots $0 < x_\star < x_*^S < x_\bullet < 1$ require both $d_2 < d_2^S$ and $y_* \beta_1 > 1$ (equivalently $f_2(1/\beta_1) < d_2 < d_2^S$).
   - *Counterexample and repair*: `Papers.«arxiv-2307.09128».not_always_two_roots_for_all_d2_lt_d2S` (`Equilibria.lean`) evaluates Table 1's Holling type II model $(4.98, 6.2, 0.46, 2, 0.4)$ at $d_2 = 1/20 < d_2^S = 2484/23665$ ($y_* = 5/36$, $y_* \beta_1 = 83/120 < 1$), where there is a unique positive root. `Papers.«arxiv-2307.09128».exists_two_pos_roots_of_lt_saddleNode` proves existence, ordering $0 < x_\star < x_*^S < x_\bullet < 1$, slope bounds $y_* \tilde{f}_1'(x_\star) < -1 < y_* \tilde{f}_1'(x_\bullet)$, uniqueness of $\{x_\star, x_\bullet\}$, and $z_\star < z_\bullet$ under the sharp hypothesis `1 < yStar * perCapita f₁ 0`.

3. **Transcritical right null vector denominator and Sotomayor notation (`Arxiv_submission.tex:231, 248, 256, 257`, `arXiv:2307.09128v1`)**:
   - *Source statement*: Section 4.2 (`Arxiv_submission.tex:248`) prints the right eigenvector of $\mathbf{J}_{E_b^T}$ as $\mathbf{V} = [1,\, (1 - 2x_b^T - y_b^T f_1'(x_b^T)) / f_1'(x_b^T),\, y_b^T f_1'(x_b^T) / f_2(y_b^T)]^T$ and propagates that second component into line 257; line 256 omits the $d_2$ subscript on $D\mathbf{F}_{d_2}$ (and line 249 has an extra closing parenthesis).
   - *Mathematical analysis*: In the first row of $\mathbf{J}_{E_b^T}$, vanishing of $(1 - 2x_b^T - y_b^T f_1'(x_b^T)) V_1 - f_1(x_b^T) V_2$ with $V_1 = 1$ requires $V_2 = (1 - 2x_b^T - y_b^T f_1'(x_b^T)) / f_1(x_b^T)$ rather than $f_1'(x_b^T)$.
   - *Counterexample and repair*: `Papers.«arxiv-2307.09128».not_mem_ker_transcriticalRightVecLiteral` and witness `Papers.«arxiv-2307.09128».not_mem_ker_transcriticalRightVecLiteral_witness` (`Bifurcations.lean`, on Holling II $(4, 2, 1, 1, 1/2)$ at $E_b^T = (1/6, 5/18, 0)$, $d_2^T = 5/23$) refute $\mathbf{J}_{E_b^T}\mathbf{V}_{\mathrm{lit}} = 0$. `Papers.«arxiv-2307.09128».transcriticalRightVec` uses denominator $f_1(x_b^T)$, and `transcritical_mulVec_right`, `transcritical_mixed_deriv_transversality`, and `transcritical_second_deriv_transversality` verify all three Sotomayor conditions. At Section 4.1 (`Arxiv_submission.tex:231`), `saddleNode_second_deriv_transversality` additionally proves $-2 - f_1''(x_*^S) y_*^S = -x_*^S y_*^S \tilde{f}_1''(x_*^S) < 0$ via condition (c).

### Section 4.3 Hopf Derivative and Threshold Count Refutations

In Section 4.3 (`Arxiv_submission.tex:271-275`) and the Abstract (`Arxiv_submission.tex:47`), differentiating $P_1(d_2)$, $P_2(d_2)$, and $\Delta(d_2) = P_1(d_2)P_2(d_2) - P_0(d_2)$ with respect to $d_2$ omits the implicit $d_2$-dependence of the equilibrium branch $(x_*(d_2), y_*(d_2), z_*(d_2))$. On the Holling type II parameter tuple $(a_1, b_1, a_2, b_2, d_1) = (4, 2, 3, 12, 7/10)$—certified by `Papers.«arxiv-2307.09128».witness_standing_hypotheses` to satisfy all standing assumptions (I)–(IV), (a)–(d), $0 < d_1 < f_1(1)$, $\tilde{f}_1'(0)/\tilde{f}_1(0) < -1$, $d_2^T = 285/1478 < d_2^S = 27/140$, and a feasible $E_\bullet(d_2)$ branch for all $d_2 \in (0, 285/1478)$—we prove:
- `Papers.«arxiv-2307.09128».not_delta_deriv_formula_and_ne_zero`: Rolle's theorem between two Hopf roots yields $c \in (0, 285/1478)$ with $\Delta'(c) = 0$, whereas $z(c) f_2'(y(c))(f_1(x(c)) - d_1 - z(c) f_2'(y(c))) > 0$ everywhere on $(0, 285/1478)$ (independently corroborated on Table 1 in `Papers.«arxiv-2307.09128».table1_delta_deriv_zero`, where $\Delta'(d_2) < 0$ at $x = 1/2$).
- `Papers.«arxiv-2307.09128».not_P1_strictMono_and_P2_strictAnti`: $P_1(21/184) < P_1(111/2944)$ with $111/2944 < 21/184$ (refuting `MonotoneOn P₁`, `StrictMonoOn P₁`, and $P_1' = z f_2'(y)$), and $P_2(663/3452) < 0 < P_2(16863/87452)$ with $663/3452 < 16863/87452$ (refuting `AntitoneOn P₂`, `StrictAntiOn P₂`, and $P_2' = -z/y$).
- `Papers.«arxiv-2307.09128».not_hopf_at_most_two_thresholds`: constructs three strictly ordered parameter values $d_1' < d_2' < d_3'$ in $(0, 285/1478)$ (with prey coordinates in $(127/200, 16/25)$, $(47/100, 19/40)$, and $(37/125, 119/400)$) all satisfying feasibility in `interiorOctant`, $a_{11} < 0$, and Liu's Hopf criterion `liuCriterion P₂ P₁ P₀ dᵢ'`.

## Module Map

- `Papers/arxiv-2307.09128.lean` — Root export module for `Papers.«arxiv-2307.09128»`.
- `Papers/arxiv-2307.09128/Defs.lean` — Hastings–Powell ODE `hpField`, parametric field `hpFieldParam`, feasible/interior octants, equilibria `E₀` and `E₁`, Jacobian `hpJacobian`, per-capita response `perCapita`, standing hypotheses `FunctionalResponseHyp` (I)–(IV) and `PerCapitaHyp` (a)–(d), and `hollingII` / `ivlev` responses (`Arxiv_submission.tex:92-102, 128-133, 204-208`).
- `Papers/arxiv-2307.09128/Responses.lean` — Fréchet differentiability and `ContDiffAt` regularity of `hpField` and `hpFieldParam`, analytical consequences of (I)–(IV) and (a)–(d), and verification of `FunctionalResponseHyp` and `PerCapitaHyp` for `hollingII` and `ivlev`.
- `Papers/arxiv-2307.09128/Equilibria.lean` — Boundary and interior equilibrium classification (`E₀`, `E₁`, unique `E_b` iff $d_1 < \min(f_1(1), f_1^\infty)$), algebraic equivalence `interiorEquilibrium_iff`, strict concavity of `preyNullclineGap`, unique saddle-node threshold `existsUnique_saddleNodeThreshold`, and local counterexamples and sharp repairs for `Arxiv_submission.tex:139, 152, 155`.
- `Papers/arxiv-2307.09128/Stability.lean` — Jacobians, characteristic polynomials, eigenvalues, Hurwitz characterizations, local exponential decay (`exists_ball_localExpDecay_*`), and Lyapunov instability (`not_isLyapunovStable_*`) at `E₀`, `E₁`, `E_b`, and `E_*`.
- `Papers/arxiv-2307.09128/Bifurcations.lean` — Smooth `x`-parametric interior equilibrium branch and inverse derivative transfer; Section 4.1 saddle-node transversality and `C²` fold curve `saddleNode_fold_curve`; Section 4.2 transcritical rank-2 Jacobian, `V₂` denominator repair, and Sotomayor/topological bifurcation; and sound Section 4.3 Hopf spectrum, transversality, and `E_⋆`/`E_•` sign results.
- `Papers/arxiv-2307.09128/HopfRefutations.lean` — Standing-hypothesis witness `witness_standing_hypotheses` and Section 4.3 refutations `not_hopf_at_most_two_thresholds`, `not_delta_deriv_formula_and_ne_zero`, and `not_P1_strictMono_and_P2_strictAnti` (`Arxiv_submission.tex:271-275`, Abstract line 47).
- `Papers/arxiv-2307.09128/IntervalCert.lean` — Closed integer-scaled rational interval arithmetic (`RInt`), `Real.exp_bound` Taylor enclosures, and smooth branch derivative chain soundness `branch_eq_evalChainR`.
- `Papers/arxiv-2307.09128/Models.lean` — Rigorous rational and Taylor interval verification of Section 5 Table 1 (Holling type II) and Table 2 (Ivlev) parameter hypotheses, thresholds ($d_2^T$, $d_2^{H2}$, $d_2^{H1}$, $d_2^S$), local exponential stability / Lyapunov instability regimes, and Table 1 Rolle/sign witness `table1_delta_deriv_zero`.
- `Papers/arxiv-2307.09128/formalization.yaml` — Machine-readable provenance and formalization metadata (`v0.4`).

## Build and Verification

Run scoped verification from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.«arxiv-2307.09128»'
lake exe axioms --module 'Papers.«arxiv-2307.09128»'
```
