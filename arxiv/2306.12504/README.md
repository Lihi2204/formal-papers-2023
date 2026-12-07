# Accelerated Griffin-Lim Algorithm (`arXiv:2306.12504`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Accelerated Griffin-Lim algorithm: A fast and provably converging numerical method for phase retrieval* by Rossen Nenov, Dang-Khoa Nguyen, Peter Balazs, and Radu Ioan Bot.

## Formalization Notes

The notes below record boundary statement discrepancies and minor formalization notes identified while formalizing *Accelerated Griffin-Lim algorithm: A fast and provably converging numerical method for phase retrieval* by Rossen Nenov, Dang-Khoa Nguyen, Peter Balazs, and Radu Ioan Bot (`arXiv:2306.12504`, dated 2023-06-21; compiled source `_0__Main.tex`). All counterexamples below are formalized and verified in `Papers/arxiv_2306_12504/Errata.lean` on genuine injective complex-Euclidean linear operators satisfying every standing parameter and subspace hypothesis of the paper.

### Counterexample-Backed Statement Discrepancies

#### 1. Initial Step Index in Theorem `thm:Main` Part (i) (`n = 1` vs `n ≥ 2`)

- **Source location**: Section 4, Theorem `thm:Main` part (i) (`_0__Main.tex`, lines 380–383).
- **Note**: The descent inequality
  $$d_{C_2}^2(c_n) + K_1 \Delta_{t_n}^2 \leq d_{C_2}^2(c_{n-1}) + K_2 \Delta_{t_{n-1}}^2$$
  is stated for all $n \geq 1$. When $n = 1$, Algorithm `alg:AGLA` only constrains $t_0, d_0 \in C_1$, while $c_0$ is independent of $t_0$ (so the relation $c_0 - t_0 = \alpha(t_0 - t_{-1})$ used in the proof does not apply unless $c_0 = t_0 = d_0 \in C_1$). Even with $c_0, t_0, d_0 \in C_1$ and $c_0 \in C_2$, choosing $c_0 \neq t_0$ makes $d_{C_2}^2(c_0) + K_2 \Delta_{t_0}^2 = 0$ while $\Delta_{t_1} > 0$, contradicting the $n = 1$ inequality for any $K_1 > K_2 > 0$.
- **Counterexample (`Errata.lean`)**: `thmMain_part1_counterexample_at_one` uses the injective operator `witnessMap : ℂ¹ →ₗ[ℂ] ℂ²` ($z \mapsto (z, z)$), $s = (1, 1)$, $(\alpha, \beta, \gamma) = (1/4, 1, 1)$, $c_0 = (1, 1) \in C_1$, and $t_0 = d_0 = 0 \in C_1$, yielding $\Delta_{t_1}^2 = 2$ and $d_{C_2}^2(c_0) + K_2 \Delta_{t_0}^2 = 0$.
- **Amended formalization**: `agla_thmMain_descent` (`ObjectiveDescent.lean`) proves the descent inequality unconditionally for all $n \geq 2$ (`n + 1` vs `n` for $n \geq 1$), and `agla_thmMain_descent_of_eq` proves it for all $n \geq 1$ under the matching initialization $c_0 = t_0 = d_0 \in C_1$ (likewise `fgla_thmMain_descent` and `fgla_thmMain_descent_of_eq`).

#### 2. Fixed-Point Identity at Cluster Points in the Nonregularity Locus `D`

- **Source location**: Section 4, Theorem `thm:Main` part (ii) (`_0__Main.tex`, lines 385–389) and Section 5, FGLA Corollary part (ii) (`_0__Main.tex`, lines 740–744).
- **Note**: Theorem `thm:Main` part (ii) asserts that every cluster point $c^*$ of $(c_n)$ satisfies $P_{C_1}(P_{C_2}(c^*)) = c^*$. Because the single-valued selector $P_{C_2}$ is discontinuous at the nonregularity locus $D = \{c \in \mathbb{C}^M \mid \exists i,\, c_i = 0 \text{ and } s_i \neq 0\}$ (while the set-valued metric projection $\overline{P}_{C_2}$ is upper hemicontinuous), $P_{C_1}(P_{C_2}(c_n)) - c_n \to 0$ does not imply $P_{C_1}(P_{C_2}(c^*)) = c^*$ when $c^* \in D$, even when $c_0 = t_0 = d_0 \in C_1$ and no iterate $c_n$ lies in $D$. Rather, every cluster point $c^*$ satisfies the set-valued inclusion $\exists v \in \overline{P}_{C_2}(c^*),\, P_{C_1}(v) = c^*$, and $P_{C_1}(P_{C_2}(c^*)) = c^*$ whenever $c^* \notin D$.
- **Counterexample (`Errata.lean`)**: `thmMain_part2_counterexample_in_nonregSet` uses the injective operator `errataMap : ℂ² →ₗ[ℂ] ℂ³` ($(x_0, x_1) \mapsto (x_0, x_1, x_0 + x_1)$), $s = (3, 1, 1)$, $(\alpha, \beta, \gamma) = (1/8, 1/4, 1/3)$, and $c_0 = t_0 = d_0 = (2, -3, -1) \in C_1$. Every iterate $c_n \notin D$ and $c_n \to p = (2, -2, 0) \in D$, while $P_{C_1}(P_{C_2}(p)) = (8/3, -4/3, 4/3) \neq p$.
- **Amended formalization**: `agla_clusterPt_projC2Set` and `fgla_clusterPt_projC2Set` (`ObjectiveDescent.lean`) prove $\exists v \in \overline{P}_{C_2}(c^*),\, P_{C_1}(v) = c^*$ unconditionally for every cluster point $c^*$; `agla_clusterPt_fixed_of_notMem_nonregSet` and `fgla_clusterPt_fixed_of_notMem_nonregSet` deduce $P_{C_1}(P_{C_2}(c^*)) = c^*$ under $c^* \notin D$.

#### 3. Initial Step Index in Proposition `prop:Freg` Part (i) (`n = 1` vs `n ≥ 2`)

- **Source location**: Section 5, Proposition `prop:Freg` part (i) (`_0__Main.tex`, lines 639–642).
- **Note**: Inequality `\eqref{c1}`,
  $$F_{K_2}(c_n, t_n) + \kappa_1 \Delta_{t_n}^2 \leq F_{K_2}(c_{n-1}, t_{n-1}),$$
  is stated for all $n \in \mathbb{N}$ (intended $n \geq 1$). Even when $c_0 = t_0 \in C_1$ and $d_0 \in C_1$, if $d_0 \neq t_0$ then $c_0 - t_0 = 0$ and $F_{K_2}(c_0, t_0)$ can vanish while $t_1 \neq t_0$, violating the inequality at $n = 1$ for every $\kappa_1 > 0$ and $K_2 \geq 0$. Note also that $F_{K_2}$ uses the division $K_2 / (2\alpha^2)$, which requires $\alpha > 0$ (matching Section 3 and Lemma `lem:para`) rather than $\alpha = 0$.
- **Counterexample (`Errata.lean`)**: `propFreg_part1_counterexample_at_one` uses `witnessMap`, $s = (1, 1)$, $(\alpha, \beta, \gamma) = (1/4, 1/4, 1/2)$, $c_0 = t_0 = (1, 1) \in C_1$, and $d_0 = 0 \in C_1$, showing that $F_{K_2}(c_0, t_0) = 0$ while $\Delta_{t_1}^2 = 1/2 > 0$.
- **Amended formalization**: `propFreg_descent` (`IterateConvergence.lean`) proves the inequality for all $n \geq 2$ (`n + 1` vs `n` for $n \geq 1$) under `AlphaPosCond α β γ` ($\alpha > 0$), and `propFreg_descent_of_eq` proves it for all $n \geq 1$ under $c_0 = t_0 = d_0 \in C_1$.

#### 4. Initial Index in Corollary `thm:plot` Part (i) (`n = 0` vs `n ≥ 1`)

- **Source location**: Section 5, Corollary `thm:plot` part (i) (`_0__Main.tex`, lines 774–776).
- **Note**: The projected distance inequality
  $$d_{C_2}^2(y_n) \leq d_{C_2}^2(c_n) - \|y_n - c_n\|^2 \qquad (y_n = P_{C_1}(P_{C_2}(c_n)))$$
  is stated for all $n \geq 0$. The proof applies the Pythagorean identity `\eqref{orth.}` at $c_n \in C_1$. While $c_n \in C_1$ holds automatically for all $n \geq 1$ when $t_0, d_0 \in C_1$, an arbitrary initialization $c_0 \in \mathbb{C}^M \setminus C_1$ can lie in $C_2$ with $y_0 \neq c_0$, causing the right-hand side to be strictly negative at $n = 0$.
- **Counterexample (`Errata.lean`)**: `thmPlot_part1_counterexample_at_zero` uses `witnessMap`, $s = (1, 1)$, $(\alpha, \beta, \gamma) = (1/4, 1/4, 1)$, $t_0 = d_0 = 0 \in C_1$, and $c_0 = (1, i) \in C_2 \setminus C_1$ (with $c_n \notin D$ for all $n$), giving $d_{C_2}^2(c_0) - \|y_0 - c_0\|^2 = -1 < 0 \leq d_{C_2}^2(y_0)$.
- **Amended formalization**: `agla_proj_infDist_sq_le_of_pos` (`ObjectiveDescent.lean`) proves the inequality unconditionally for all $n \geq 1$, and `agla_proj_infDist_sq_le_zero` proves it at $n = 0$ under $c_0 \in C_1$.

### Minor Proof-Step and Notation Notes

- **Avoidance of division by $\alpha - \beta$ in `prop:Freg` part (ii)** (`_0__Main.tex`, line 1307): The Appendix proof rewrites $c_n - d_n = \frac{\alpha}{\alpha - \beta}(c_n - t_n)$, which divides by zero when $\alpha = \beta$. Using `norm_aglaC_sub_aglaD_succ` ($\|c_n - d_n\| = |\alpha - \beta| \Delta_{t_n}$) directly in `reg_subgrad_complex_norm_le` (`IterateConvergence.lean`) yields the same subgradient distance estimate unconditionally, including at $\alpha = \beta$.
- **Initialization space in Algorithm `alg:AGLA`** (`_0__Main.tex`, line 312): The initialization line writes $c_0 \in \mathbb{C}^L$ (a dimension-letter slip for $c_0 \in \mathbb{C}^M$, matching $t_0, d_0 \in C_1 \subseteq \mathbb{C}^M$ and $P_{C_2}(c_0)$).

## Source & Attribution

- **Title**: *Accelerated Griffin-Lim algorithm: A fast and provably converging numerical method for phase retrieval*
- **Author(s)**: Rossen Nenov, Dang-Khoa Nguyen, Peter Balazs, Radu Ioan Bot
- **Copyright**: Copyright © 2023 Rossen Nenov, Dang-Khoa Nguyen, Peter Balazs, Radu Ioan Bot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.12504 (`arXiv:2306.12504v1`, dated 2023-06-21); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, algorithms, lemmas, propositions, theorems, and corollaries from Sections 2–5 and the Appendix of `arXiv:2306.12504` (along with the SSNR monotonicity equivalence and RAAR/Difference Map algorithm definitions from Section 6) are formalized in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

Out of scope:
- Empirical numerical experiments in Section 6 (audio benchmarks on the 70 EBU Audio Test sequences using LTFAT STFT parameters, Tables 1–2, and Figures 1–4) are computational evaluations and are not formalized.
- Four boundary hypotheses in `thm:Main` (parts (i)–(ii)), `prop:Freg` (part (i)), and `thm:plot` (part (i)) admit counterexamples as literally indexed or stated without regularity exclusions; the formalization proves the amended statements and commits compiling counterexamples in `Papers/arxiv_2306_12504/Errata.lean` (documented in `## Formalization Notes`).

## Module Map

| Source Section / Labels | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2–3, 5–6 (`GOAL`, `obj`, `def:PC2`, `alg:GLA`, `alg:FGLA`, `alg:AGLA`, `alg:RAAR`, `alg:DM`, `SSNR`) | `Papers/arxiv_2306_12504/Defs.lean` | `complexToRealIso`, `coeffSubspace`, `magSet`, `nonregSet`, `projC1`, `projC2Set`, `projC2`, `signalObj`, `objFun`, `realObjFun`, `regObjFun`, `glaSeq`, `fglaSeq`, `aglaSeq`, `raarSeq`, `dmSeq`, `ssnr` |
| Sec. 3–4, App. (`Star`, `cond1`, `cond`, `lem:para`, `lem:ABC`) | `Papers/arxiv_2306_12504/ParameterRegimes.lean` | `generalized_parallelogram_complex`, `BetaGammaCond`, `AlphaCond`, `AlphaPosCond`, `lem_para_case1`, `lem_para_case2`, `lem_ABC` |
| Sec. 2–4, 6, App. (`d2`, `dc2`, `orth.`, `AGLA|_{γ=1}`, `SSNR`) | `Papers/arxiv_2306_12504/DistanceProj.lean` | `projC1_eq_starProjection`, `norm_sq_projC1_sub`, `infDist_magSet_eq_norm_abs_sub`, `projC2Set_eq_singleton_of_notMem_nonregSet`, `isMinOn_objFun_iff_signalObj`, `isLocalMin_objFun_iff_signalObj`, `aglaC_eq_fglaC_of_gamma_eq_one`, `isMaxOn_ssnr_iff_isMinOn_objFun` |
| Sec. 4–5 (`PR1.5`–`PR7.5`, `ConvCrit`, `thm:Main`, FGLA Cor. (i)–(ii), `thm:plot` (i)) | `Papers/arxiv_2306_12504/ObjectiveDescent.lean` | `agla_thmMain_descent`, `agla_thmMain_descent_of_eq`, `summable_aglaDelta_sq`, `tendsto_aglaDelta_zero`, `exists_tendsto_infDist_sq_aglaC`, `isBounded_range_aglaC`, `agla_clusterPt_projC2Set`, `agla_clusterPt_fixed_of_notMem_nonregSet`, `fgla_thmMain_descent`, `agla_proj_infDist_sq_le_of_pos`, `agla_proj_infDist_sq_le_zero` |
| Sec. 5, App. (`prop:Subdiff`, `eq:subdifF`, KL property) | `Papers/arxiv_2306_12504/SubdifferentialKL.lean` | `contDiffAt_half_infDist_realMagSet_sq`, `hasFDerivAt_half_infDist_realMagSet_sq`, `limitingSubdiff_realObjFun_eq`, `infDist_zero_limitingSubdiff_realObjFun_le`, `mem_limitingSubdiff_regObjFun_iff`, `infDist_zero_limitingSubdiff_regObjFun_le`, `isSubdiffKLFun_realObjFun`, `isSubdiffKLFun_regObjFun` |
| Sec. 5, App. (`prop:Freg`, `thm:convIT`, FGLA Cor. (ii)–(iii), `thm:plot` (ii)) | `Papers/arxiv_2306_12504/IterateConvergence.lean` | `propFreg_descent`, `propFreg_descent_of_eq`, `propFreg_subdiff_bound`, `agla_summable_delta`, `agla_thmConvIT`, `fgla_summable_delta`, `fgla_thmConvIT`, `agla_proj_converges`, `agla_intended_domain_nonvacuity` |
| Boundary counterexamples | `Papers/arxiv_2306_12504/Errata.lean` | `thmMain_part1_counterexample_at_one`, `thmMain_part2_counterexample_in_nonregSet`, `propFreg_part1_counterexample_at_one`, `thmPlot_part1_counterexample_at_zero` |
