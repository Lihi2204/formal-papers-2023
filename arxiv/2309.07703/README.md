# Causal Entropy and Information Gain for Measuring Causal Control (`arXiv:2309.07703v1`)

Lean 4 formalization of:

> Francisco Nunes Ferreira Quialheiro Simoes, Mehdi Dastani, and Thijs van Ommen,
> *Causal Entropy and Information Gain for Measuring Causal Control*,
> `arXiv:2309.07703v1` (2023), https://arxiv.org/abs/2309.07703.

## Source & Attribution

- **Title**: *Causal Entropy and Information Gain for Measuring Causal Control*
- **Authors**: Francisco Nunes Ferreira Quialheiro Simoes, Mehdi Dastani, and Thijs van Ommen (Department of Information and Computing Sciences, Utrecht University)
- **Source**: https://arxiv.org/abs/2309.07703 (`arXiv:2309.07703v1`, submitted 14 September 2023)
- **Copyright**: Copyright © 2023 Francisco Nunes Ferreira Quialheiro Simoes, Mehdi Dastani, and Thijs van Ommen (retained under the Creative Commons Attribution 4.0 International license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided "as-is" and without warranties of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2309.07703.lean` and `Papers/arxiv-2309.07703/*.lean`) and companion documentation (`Papers/arxiv-2309.07703/README.md`) constitute an AI-generated formalization in Lean 4 adapted from the source preprint `arXiv:2309.07703v1`. Mathematical definitions, statements, proofs, and worked examples from the preprint have been translated and formalized in Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, propositions, corollaries, counterexamples, and running-example derivations in `arXiv:2309.07703v1` (Sections 2–6 and Appendices A–B). Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no conditional or open-conjecture hypotheses.

## Module Structure

| Paper section | Lean module | Contents |
|:--- |:--- |:--- |
| Section 2 (Formal Setting) | `Papers.arxiv_2309_07703.StructuralCausalModel` | Discrete structural causal models (Definition 1), unique structural evaluation and entailed distributions (Definition 2), atomic interventions $\mathrm{do}(X_i = x)$ and post-intervention distributions (Definition 3), total causal effect $X \to Y$ (Definition 4) and its DAG reachability and asymmetry properties, base-$2$ Shannon entropy and conditional entropy (Definition 5), and mutual information via KL divergence and entropy reduction (Definition 6). |
| Section 4 (Causal Entropy), Section 5 (Causal Information Gain), Section 6 (Related Work), Appendix B (Proof of Proposition 1) | `Papers.arxiv_2309_07703.CausalEntropy` | Pointwise post-intervention entropy $H(Y \mid \mathrm{do}(X = x))$ and causal entropy $H_c(Y \mid \mathrm{do}(X \sim X'))$ (Definition 7), Proposition 1, Corollary 1, causal information gain $I_c(Y \mid \mathrm{do}(X \sim X'))$ (Definition 8), Proposition 2, Corollary 2, uniform-protocol causal specificity, and the three-variable binary SCM counterexample on $(M, X, Y)$ with noise parameter $q \in [0, 1] \setminus \{1/2\}$. |
| Section 3 (Running Example), Section 5.1 (Comparison of Causal Information Gain and Mutual Information in Running Example), Appendix A (Computations for the running example) | `Papers.arxiv_2309_07703.RunningExample` | The four-variable ice-cream shop SCM on $\{W, X_1, X_2, Y\}$ (Example 1, Figure 1), exact closed-form observational marginals, conditional probabilities, entropies, conditional entropies, and mutual informations (Table 1 and Appendix A), strict observational ordering $I(Y; X_2) < I(Y; X_1) < I(Y; W)$, interventional distributions, causal entropies, and causal information gains (Table 2 and Appendix A), and the strict ranking reversal $I_c(Y \mid \mathrm{do}(X_1 \sim X_1')) < I_c(Y \mid \mathrm{do}(X_2 \sim X_2'))$. |
| Umbrella export | `Papers.arxiv_2309_07703` | Public re-export of all modules for `arXiv:2309.07703v1`. |

## Highlights of Main Formalized Results

1. **Structural Causal Models and Atomic Interventions (`StructuralCausalModel.lean`)**:
   - `Papers.«arxiv_2309_07703».StructuralCausalModel`: models a discrete SCM over an arbitrary finite index type $V$ of endogenous variables with finite value ranges $R : V \to \mathrm{Type}\ u$, finite exogenous noise ranges `NoiseRange`, an acyclic causal graph `graph : Digraph V`, deterministic parent-and-noise assignments `assign`, and independent marginal noise distributions `noiseDist`.
   - `Papers.«arxiv_2309_07703».StructuralCausalModel.existsUnique_structural_solution`: proves that for every noise realization $n$, there is a unique endogenous profile $x = \text{evalNoise}(n)$ satisfying all structural equations $x_i = f_{X_i}(x_{\mathrm{PA}_{X_i}}, n_i)$.
   - `Papers.«arxiv_2309_07703».StructuralCausalModel.atomicIntervention` and `Papers.«arxiv_2309_07703».StructuralCausalModel.postInterventionDist_eq_map_intervenedEval`: construct the post-atomic-intervention SCM $\mathcal{C}^{\mathrm{do}(X_i = x)}$ by severing incoming edges at $X_i$ and replacing its noise distribution by the point mass $\mathbf{1}_x$, and prove that its entailed distribution agrees with the pushforward of the original joint noise distribution under `intervenedEval`.
   - `Papers.«arxiv_2309_07703».StructuralCausalModel.HasTotalCausalEffect.reflTransGen` and `Papers.«arxiv_2309_07703».StructuralCausalModel.HasTotalCausalEffect.not_symm`: establish that total causal effect $X \to Y$ requires a directed path from $X$ to $Y$ in $G^{\mathcal{C}}$ and is therefore asymmetric for distinct variables $X \ne Y$.

2. **Causal Entropy, Causal Information Gain, and the Appendix B Counterexample (`CausalEntropy.lean`)**:
   - `Papers.«arxiv_2309_07703».StructuralCausalModel.causalEntropy_eq_varEntropy_of_not_hasTotalCausalEffect` and `Papers.«arxiv_2309_07703».StructuralCausalModel.hasTotalCausalEffect_of_causalInfoGain_ne_zero`: prove that absence of total causal effect implies $H_c(Y \mid \mathrm{do}(X \sim X')) = H(Y)$ and $I_c(Y \mid \mathrm{do}(X \sim X')) = 0$ for every intervention protocol $X'$.
   - `Papers.«arxiv_2309_07703».StructuralCausalModel.causalEntropy_swap_eq_varEntropy_of_ne` (Corollary 1) and `Papers.«arxiv_2309_07703».StructuralCausalModel.causalInfoGain_eq_zero_or_swap_eq_zero` (Corollary 2): for distinct variables $X \ne Y$, at least one of $I_c(Y \mid \mathrm{do}(X \sim X'))$ or $I_c(X \mid \mathrm{do}(Y \sim Y'))$ vanishes.
   - `Papers.«arxiv_2309_07703».appendixBSCM`, `Papers.«arxiv_2309_07703».hasTotalCausalEffect_appendixBSCM`, `Papers.«arxiv_2309_07703».causalEntropy_appendixBSCM_eq_varEntropy`, and `Papers.«arxiv_2309_07703».causalInfoGain_appendixBSCM_eq_zero`: formalize the three-variable binary SCM on $(M, X, Y)$ with $N_M, N_X \sim \mathrm{Bern}(q)$, proving that for every $q \in [0, 1] \setminus \{1/2\}$, $X$ has a total causal effect on $Y$ ($p_Y = \mathrm{Bern}(1 - q) \ne \mathrm{Bern}(q) = p^{\mathrm{do}(X = 1)}_Y$), while $H_c(Y \mid \mathrm{do}(X \sim X')) = H(Y)$ and $I_c(Y \mid \mathrm{do}(X \sim X')) = 0$ for every intervention protocol $X'$ (including the uniform protocol `causalSpecificity`).

3. **Running Example and Feature-Selection Ranking Reversal (`RunningExample.lean`)**:
   - `Papers.«arxiv_2309_07703».runningExampleSCM`: formalizes the ice-cream shop SCM on $\{W, X_1, X_2, Y\}$ with $W, X_2 \in \mathrm{Fin}\ 2$, $X_1, Y \in \mathrm{Fin}\ 3$, $W := N_W \sim \mathrm{Bern}(1/2)$, $X_2 := N_{X_2} \sim \mathrm{Bern}(1/4)$, $X_1 := W + N_{X_1}$ with $N_{X_1} \sim \mathrm{Bern}(1/64)$, and $Y := X_2 + W$.
   - `Papers.«arxiv_2309_07703».varMutualInfo_runningExampleSCM_Y_X2_lt_Y_X1` and `Papers.«arxiv_2309_07703».varMutualInfo_runningExampleSCM_Y_X1_lt_Y_W`: prove the strict observational mutual information inequalities $I(Y; X_2) < I(Y; X_1) < I(Y; W)$.
   - `Papers.«arxiv_2309_07703».runningExampleSCM_mutualInfo_vs_causalInfoGain`: proves simultaneously that $I(Y; X_2) < I(Y; X_1)$ and that for all intervention protocols $X_1', X_2'$, $0 = I_c(Y \mid \mathrm{do}(X_1 \sim X_1')) < I_c(Y \mid \mathrm{do}(X_2 \sim X_2')) = 1 - \frac{3}{8}\log_2 3$.

## Formalization Notes

Paper: Francisco Nunes Ferreira Quialheiro Simoes, Mehdi Dastani, and Thijs van Ommen,
*Causal Entropy and Information Gain for Measuring Causal Control* (`arXiv:2309.07703v1`).

1. **Distinctness hypothesis `X ≠ Y` in Corollaries 1 and 2**:
   The source paper's Corollary 1 (`Papers.«arxiv_2309_07703».StructuralCausalModel.causalEntropy_swap_eq_varEntropy_of_ne`) and Corollary 2 (`Papers.«arxiv_2309_07703».StructuralCausalModel.causalInfoGain_eq_zero_or_swap_eq_zero`) implicitly assume that the two endogenous variables $X$ and $Y$ are distinct. If $X = Y$ and $H(X) > 0$, then $H_c(X \mid \mathrm{do}(X \sim X')) = 0 \ne H(X)$ and $I_c(X \mid \mathrm{do}(X \sim X')) = H(X) \ne 0$, so both conclusions require $X \ne Y$ (which is likewise needed for the asymmetry of total causal effect). The Lean statements make this hypothesis explicit (`hXY : X ≠ Y`).
2. **Parameter restriction `q ≠ 1/2` in the Appendix B helper**:
   Appendix B of the source paper states its three-variable binary SCM counterexample for $q \in (0, 1)$. At $q = 1/2$, however, $1 - q = q = 1/2$, so $p_Y = \mathrm{Bern}(1/2) = p^{\mathrm{do}(X = 1)}_Y$ (and $p^{\mathrm{do}(X = 0)}_Y = \mathrm{Bern}(1/2)$), meaning $X$ has no total causal effect on $Y$ at $q = 1/2$. Accordingly, the parameterized lemma `Papers.«arxiv_2309_07703».hasTotalCausalEffect_appendixBSCM` explicitly requires `q ≠ 1 / 2` (and holds for all $q \in [0, 1] \setminus \{1/2\}$), while the existential non-converse theorems (`exists_hasTotalCausalEffect_and_forall_causalEntropy_eq_varEntropy` and `exists_hasTotalCausalEffect_and_forall_causalInfoGain_eq_zero`) are instantiated at $q = 1/4$ without extra hypotheses.
