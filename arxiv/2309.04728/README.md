# Transitions in Echo Index and Dependence on Input Repetitions

Lean 4 formalization of Peter Ashwin and Andrea Ceni, *"Transitions in echo index and dependence on input repetitions"* (`arXiv:2309.04728v1`).

## Formalization Notes

The notes below record mathematical inaccuracies identified in the compiled LaTeX source (`Transitions-in-echo-index.tex`, `arXiv:2309.04728v1`) during formalization, together with formal counterexamples and corrected statements in `Papers/arxiv_2309_04728/`.

---

### 1. Omitted upper repetition bound $m_1^+ < \infty$ in Theorem 2.4

- **Location**: Section 2.2, Theorem 2.4 (, `Transitions-in-echo-index.tex`, lines 374–381).
- **Statement in source**: For a two-symbol alphabet $U = \{0, 1\}$, Theorem 2.4 assumes that $f_0$ has a single hyperbolic attractor ($L(0) = 1$) and $m_i^- \ge m_{\min}$ for $i \in \{0, 1\}$, and concludes that every $\mathbf{v} \in \mathcal{U}(m^-, m^+)$ has $\mathcal{I}(\mathbf{v}) = 1$.
- **Why it does not hold as stated**: When $m_1^+ = \infty$, the constant input sequence $v[k] \equiv 1$ belongs to $\mathcal{U}((m_{\min}, 1), (\infty, \infty))$ for every $m_{\min} \ge 2$ without ever visiting symbol $0$. If mode $f_1$ possesses $L(1) \ge 2$ hyperbolic attractors on $X$, then $\mathbf{v}$ admits $L(1) \ge 2$ distinct constant UAESs, so $\mathcal{I}(\mathbf{v}) = L(1) \ge 2 \ne 1$.
- **Counterexample (`erratum_thm_echoone_without_recurrence`)**: Formalized in [`ESNForcingAndErrata.lean`](Papers/arxiv_2309_04728/ESNForcingAndErrata.lean) on $X = [-2, 2] \subset \mathbb{R}$ with $U = \mathrm{Fin}\,2$, $f_0(x) = (x + 1)/2$ (unique hyperbolic attractor at $1$), and $f_1(x) = \frac{5}{4}x - \frac{1}{4}x^3$ (two hyperbolic attractors at $\pm 1$, derivatives $1/2$). This system satisfies Assumption 2.1, yet for every $m_{\min} \in \mathbb{N}$ the sequence $v[k] \equiv 1$ lies in $\mathcal{U}((m_{\min}, 1), (\infty, \infty))$ and satisfies $\mathcal{I}(\mathbf{v}) \ge 2 \ne 1$.
- **Formalized statement**: Assuming $m_j^+ < \infty$ for every $j \ne i_0$ (or, more generally, a uniform upper bound $L_{\mathrm{gap}}$ on contiguous blocks avoiding $i_0$) ensures that $i_0$ recurs with bounded gaps; this amended theorem is proved in [`SingleAttractorEcho.lean`](Papers/arxiv_2309_04728/SingleAttractorEcho.lean) as `echoIndex_eq_one_of_bounded_nonSymbol_gap` and `echoIndex_eq_one_of_card_le_two`.

---

### 2. Typographical fixed-point and composition formulas for $f_1$ in Section 2.3

- **Location**: Section 2.3, inline text following the definition of $f_0(x) = f(x) + 1$ and $f_1(x) = f(x - 1)$ (`Transitions-in-echo-index.tex`, line 402).
- **Statement in source**: The source states that $f_1$ has a single attracting fixed point at $x = 2$ and writes $f_0(f_1(x)) = f(f(x))$.
- **Why it does not hold as stated**: Since $f(x) = 1 + (x - 1)/2$ for $x \ge 1$ and $f(x) = -1 + (x + 1)/2$ for $x \le -1$, evaluating $f_1(x) = f(x - 1)$ at $x = 2$ gives $f_1(2) = f(1) = 1 \ne 2$; the unique fixed point (and global attractor on $[-5, 5]$) of $f_1$ is instead $x = -2$, where $f_1(-2) = f(-3) = -2$. Likewise, $f_0(f_1(x)) = f(f(x - 1)) + 1$, which differs from $f(f(x))$ (for instance at $x = 3$, $f_0(f_1(3)) = f(2) + 1 = 9/4 \ne 3/2 = f(f(3))$).
- **Counterexample (`erratum_diabolic_fixedPt_and_comp`)**: Formalized in [`ESNForcingAndErrata.lean`](Papers/arxiv_2309_04728/ESNForcingAndErrata.lean), proving `diabolicF1 2 ≠ 2 ∧ diabolicF0 (diabolicF1 3) ≠ diabolicBase (diabolicBase 3)`, while [`DiabolicObstruction.lean`](Papers/arxiv_2309_04728/DiabolicObstruction.lean) establishes the true unique attractor $-2$ of $f_1$ (`tendsto_iterate_diabolicF1`) and infinitely many fixed points of $f_0 \circ f_1$ (`infinite_fixedPts_diabolicF0_comp_diabolicF1`).

## Source & Attribution

- **Title**: *Transitions in echo index and dependence on input repetitions*
- **Author(s)**: Peter Ashwin, Andrea Ceni
- **Copyright**: Copyright © 2023 Peter Ashwin, Andrea Ceni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.04728 (`arXiv:2309.04728v1`); arXiv math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, lemmas, propositions, theorems, and examples in this formalization are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical simulations and schematic trajectory plots (Figures 1–5) are represented through their underlying mathematical constructions—the two-symbol min-max subshift, Markov transition kernel, $C^1$ diabolic double-saddle-node maps, and leaky-integrator echo state networks—rather than numerical ODE/map integration plots.

## Module Guide

All declarations live inside `namespace Papers.arxiv_2309_04728` and are re-exported by [`Papers/arxiv_2309_04728.lean`](Papers/arxiv_2309_04728/):

- [`SkewProduct.lean`](Papers/arxiv_2309_04728/SkewProduct.lean) (Section 1.1): input-driven systems $x[k+1] = f(x[k], u[k])$, two-sided dyadic shift metric on $U^{\mathbb{Z}}$, strong shift invariance, skew-product lift $F(x, \mathbf{u}) = (f(x, u[0]), \sigma(\mathbf{u}))$, forward cocycle $\Phi_0^n(\mathbf{u}, x)$, and two-sided cocycle $\Phi_k^n(\mathbf{u}, x)$ (`cocycle_add`, `cocycle_shift`).
- [`RunLengthSubshift.lean`](Papers/arxiv_2309_04728/RunLengthSubshift.lean) (Sections 1.1 & 2.1): forbidden-word subshifts of finite type (`sftOfWords`), min-max repetition subshifts $\mathcal{U}(m^-, m^+)$ (`runLengthSubshift`), bounded-gap recurrence to a target symbol (`nonSymbolBlock_length_le_of_card_le_two`), the Figure 1 two-symbol transition example, and the Figure 2 Markov transition kernel for variable-length input runs.
- [`EchoIndex.lean`](Papers/arxiv_2309_04728/EchoIndex.lean) (Section 1.2): entire solutions, pullback images $\Phi_{k-n}^n(\mathbf{v}, S)$ and pullback kernel $\mathcal{K}_k(\mathbf{v})$, asymmetric Hausdorff semidistance $d_H(A, B)$ (`asymHausdorffDist`), uniform pullback attraction, the Echo State Property (`HasEchoStateProperty`), uniformly attracting entire solutions (`IsUAES`), the echo index $\mathcal{I}(\mathbf{v}) \in \mathbb{N} \cup \{\infty\}$ (`echoIndex`), shift invariance (`echoIndex_shift`), lower bounds from distinct UAESs (`le_echoIndex_of_card_uaes`, `echoIndex_eq_top_of_infinite_uaes`), and consistent echo (`HasConsistentEcho`).
- [`HyperbolicAttractor.lean`](Papers/arxiv_2309_04728/HyperbolicAttractor.lean) (Section 2.2): local hyperbolic attractors (`IsHyperbolicAttractorAt`), Lemma 2.1 on uniform contraction on balls for sufficiently high iterates (`exists_ball_iterate_contracting`), Remark 2.1 on null-set preimage invariance for almost-everywhere local diffeomorphisms (`measure_preimage_eq_zero_of_ae_invertibleDeriv`), Assumption 2.1 (`AssumptionUASPS`), and entire attractor sequences (`IsEntireAttractorSeq`, `nonempty_entireAttractorSeq`, `card_le_of_past_visit_of_injective_entireAttractorSeq`).
- [`AttractionTube.lean`](Papers/arxiv_2309_04728/AttractionTube.lean) (Section 2.2): uniform tube parameters (`TubeParams`, `exists_tube_params`), backward transition checkpoints, and uniform inner contraction estimates across mode transitions.
- [`BackwardTubeSolution.lean`](Papers/arxiv_2309_04728/BackwardTubeSolution.lean) (Section 2.2): backward compactness and diagonal construction of an entire solution $x^{[A]}[k] \in \mathcal{B}_{v[k]}^{A[k]}$ shadowing any entire attractor sequence $A$ (`exists_entireSolution_in_tube`).
- [`ForwardTube.lean`](Papers/arxiv_2309_04728/ForwardTube.lean) (Section 2.2): forward transition checkpoints (`IsFwdCheckpoint`, `nextCheckpoint`) and tube-to-midpoint contraction bounds (`tubeSet_to_mid_bound`, `tubeSet_to_mid_le_L_pow`).
- [`ForwardPullback.lean`](Papers/arxiv_2309_04728/ForwardPullback.lean) (Section 2.2): forward propagation of $2\varepsilon$-tube perturbations across valid checkpoints (`pullback_from_valid_2eps`, `forward_tube_propagate_le`).
- [`MinimumEcho.lean`](Papers/arxiv_2309_04728/MinimumEcho.lean) (Section 2.2): Lemma 2.2 (`exists_uaes_of_entireAttractorSeq`) and Theorem 2.3 (`le_echoIndex_of_card_entireAttractorSeq`), establishing $\mathcal{I}(\mathbf{v}) \ge E$ whenever $\mathbf{v}$ admits $E$ distinct entire attractor sequences with $m_i^- \ge m_{\min}$.
- [`DiabolicObstruction.lean`](Papers/arxiv_2309_04728/DiabolicObstruction.lean) (Section 2.3): smooth $C^1$ diabolic double-saddle-node modes `diabolicF0` and `diabolicF1` on $[-5, 5]$, each possessing a single globally attracting hyperbolic fixed point ($3$ and $-2$, respectively), while $f_0 \circ f_1$ admits infinitely many fixed points and the alternating input `..., 0, 1, 0, 1, ...` admits infinitely many distinct $2$-periodic entire solutions (`infinite_fixedPts_diabolicF0_comp_diabolicF1`, `infinite_entireSolutions_diabolicAltInput`).
- [`EchoStateNetwork.lean`](Papers/arxiv_2309_04728/EchoStateNetwork.lean) (Section 3): leaky-integrator echo state networks (`esnMap`), small-gain contraction (`contractingWith_esnMap_of_rowSum_lt_one`, `exists_unique_fixedPt_esnMap_of_rowSum_lt_one`), large-amplitude forcing contraction on $[-1, 1]^r$ (`contractingWith_esnMap_of_large_input`, `exists_unique_fixedPt_esnMap_of_large_input`), and the 2-unit diagonal ESN example (`exampleF0`, `exampleF1`) with its separatrix saddle and finite-time basin transition (`exists_min_iterate_exampleF1_maps_exampleXUp`).
- [`SingleAttractorEcho.lean`](Papers/arxiv_2309_04728/SingleAttractorEcho.lean) (Section 2.2): uniqueness of the entire attractor sequence under past recurrence to a single-attractor mode (`exists_unique_entireAttractorSeq_of_single_attractor`), uniform pullback diameter decay (`uniform_pullback_diam_tendsto_zero`), and Theorem 2.4 (`echoIndex_eq_one_of_bounded_nonSymbol_gap`, `echoIndex_eq_one_of_card_le_two`) proving $\mathcal{I}(\mathbf{v}) = 1$.
- [`ESNForcingAndErrata.lean`](Papers/arxiv_2309_04728/ESNForcingAndErrata.lean) (Sections 2.2, 2.3 & 3.1): Section 3.1 uniform Hausdorff attraction to a unique entire solution under large-amplitude ESN inputs (`tendsto_asymHausdorffDist_esnMap_of_large_input`) and compiling counterexamples for the two formalization notes (`erratum_diabolic_fixedPt_and_comp`, `erratum_thm_echoone_without_recurrence`).
