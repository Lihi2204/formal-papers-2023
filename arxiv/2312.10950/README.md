# Belief Propagation Decoding of Quantum LDPC Codes with Guided Decimation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, stabilizer and CSS coding framework, sampling
decoder error bounds, belief propagation, and guided decimation (BPGD) algorithms from
`arXiv:2312.10950v2`.

## Source & Attribution

- **Title**: *Belief Propagation Decoding of Quantum LDPC Codes with Guided Decimation*
- **Author(s)**: Hanwen Yao, Waleed Abu Laban, Christian Häger, Alexandre Graell i Amat, Henry D. Pfister
- **Copyright**: Copyright © 2023 Hanwen Yao, Waleed Abu Laban, Christian Häger, Alexandre Graell i Amat, Henry D. Pfister (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.10950 (`arXiv:2312.10950v2`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, equations, algorithmic specifications, structural guarantees, and
Theorem 1 together with its Appendix A proof are formalized
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external
megatheorems or open-conjecture assumptions.

Two minor typographical discrepancies in `arXiv:2312.10950v2` — the check-to-variable update
formula in Equation (21) (`main.tex:544–551`) and the parenthesization in the penultimate display
line of Appendix A (`main.tex:1952–1955`) — are documented with formal counterexamples and sharp
repairs under `## Formalization Notes` below.

Empirical Monte Carlo simulation plots and benchmark tables for specific finite-blocklength codes
in Sections 3.2, 4.4–4.6, 5, and 6 (Figures 2–8 and Tables 1–2 on the $[[882,24]]$ B1,
$[[1922,50,16]]$ C2, $[[180,10]]$ A5, and $[[882,48,16]]$ B2 codes) report numerical simulation
data rather than formal theorems; the underlying decoding algorithms (sum-product BP with message
clipping, deterministic BPGD with round limits, randomized BPGD-rd with reliability-gap candidate
pools, and quaternary Q-BPGD over depolarizing noise), the $[[7,1,3]]$ Steane code Tanner graph
from Figure 1, and their structural guarantees are formalized across the
modules below.

## Formalization Notes

1. **Check-to-variable LLR update — Section 3.1, Equation (21) (`main.tex:544–551`, `arXiv:2312.10950v2`)**:
   The displayed check-to-variable update rule for binary sum-product BP with channel LLR
   $\mu_{v_i} = \log((1 - p_x)/p_x)$ prints
   $$m_{c_j \to v_i}^{(t)} = (-1)^{s_{x,j}} \tanh^{-1}\!\left(\tanh \prod_{v_k \in \partial c_j \setminus v_i} m_{v_k \to c_j}^{(t)}\right),$$
   placing $\tanh$ outside the product (where $\tanh^{-1}(\tanh(\cdot)) = \mathrm{id}$) and
   omitting the standard LLR factor of $2$ and argument halving $1/2$.
   - *Counterexample*: `Papers.arxiv_2312_10950.eq21_literal_counterexample`
     (`Papers/arxiv_2312_10950/BeliefPropagation.lean`) proves under standard Lean axioms that on
     the 3-variable, 1-check star tree $H_1 = [1, 1, 1]$ at $p_x = 1/4$ and $s_x = 0$, the exact
     posterior LLR at variable $v_1$ is $\log 5$, whereas the literal Equation (21) expression
     evaluates to $\log 3 + (\log 3)^2 \neq \log 5$.
   - *Repair*: `Papers.arxiv_2312_10950.bpCheckToVar` uses the standard LLR sum-product update
     $$m_{c_j \to v_i}^{(t)} = (-1)^{s_{x,j}} \cdot 2 \tanh^{-1}\!\left(\prod_{v_k \in \partial c_j \setminus v_i} \tanh\!\left(\frac{m_{v_k \to c_j}^{(t)}}{2}\right)\right),$$
     and `Papers.arxiv_2312_10950.bpPosteriorLLR_starCheckMatrix_eq_exact` proves that it
     computes the exact bit-flip posterior LLR on every single-check star tree $H_1 = [1,\dots,1]$
     with $n \ge 2$ and $0 < p_x < 1$.

2. **Penultimate display line in the proof of Theorem 1 — Appendix A, Equation (45) (`main.tex:1952–1955`, `arXiv:2312.10950v2`)**:
   In the proof of Theorem 1, the penultimate line of
   Equation (45) prints `1 - (1 - P_{\mathrm{DQML}}^2)` (which simplifies to $P_{\mathrm{DQML}}^2$)
   and omits the outer $\sum_S$ inside the square on line 1953.
   - *Counterexample*: `Papers.arxiv_2312_10950.appendixA_eq45_literal_false`
     (`Papers/arxiv_2312_10950/SamplingDecoding.lean`) proves under standard Lean axioms on a
     commuting 3-qubit repetition stabilizer code with i.i.d. bit-flip errors at $p = 1/4$
     (witnessed non-vacuous with $0 < P_{\mathrm{DQML}} < 1$ by
     `Papers.arxiv_2312_10950.threeQubitRep_nonvacuous`) that
     $P_{\mathrm{S}} \le 1 - (1 - P_{\mathrm{DQML}}^2)$ is false.
   - *Repair*: Applying Cauchy–Schwarz / Jensen's inequality yields the intended sharp intermediate
     bound $P_{\mathrm{S}} \le 1 - (1 - P_{\mathrm{DQML}})^2 = 2 P_{\mathrm{DQML}} - P_{\mathrm{DQML}}^2 \le 2 P_{\mathrm{DQML}}$,
     proved in `Papers.arxiv_2312_10950.samplingErrorProb_le_one_sub_sq`, which completes
     Theorem 1 (`Papers.arxiv_2312_10950.theorem_dqml_vs_sampling`) in full.

## Module Mapping

| Paper Section | Lean Module | Mathematical Content |
| :--- | :--- | :--- |
| Sections 2.1–2.3 (`\label{sec:prelim}`, Eqs. 1–12) | `Papers.arxiv_2312_10950.StabilizerCodes` | Classical binary linear codes, syndrome invariance $H(x+z)=Hz$, and coset-leader decoding on `TauCeti.LinearCode`; single-qubit Pauli Hermiticity and $2 \times 2$ complex matrix basis, $n$-qubit Pauli Kronecker formula $D(a,b)$ and multiplication/commutation phase laws on canonical `Matrix.pauliOp` and `Matrix.pauliGroup`; symplectic form $\Lambda$, stabilizer code-space dimension, distance, and degeneracy on `QuantumCode.IsStabilizerSubgroup`, `QuantumCode.stabilizerCodespace`, and `QuantumCode.stabilizerMinDist`; CSS stabilizer codes ($H\Lambda H^T = 0 \iff G_2 H_1^T = 0 \iff \mathcal{C}_2 \subseteq \mathcal{C}_1$) bridged to `QuantumCode.IsCSSPair` and `QuantumCode.cssStabilizerSubgroup`; symplectic syndrome measurement, error categories, and four decoding outcomes. |
| Sections 2.4 & 4.2 (`\label{subsec:css_bitflip}`, Eqs. 15–16, 31–34) | `Papers.arxiv_2312_10950.BitFlipChannel` | Independent bit-flip channel distribution, syndrome probability, posterior normalization, and QML-to-minimum-weight equivalence for $0 < p_x < 1/2$; sequential marginal sampling and exact chain-rule factorization under standard and arbitrary coordinate permutations. |
| Sections 2.3, 4.1 & Appendix A (`\label{subsec:sampling}`, Eqs. 13–14, 29–30, 44–45) | `Papers.arxiv_2312_10950.SamplingDecoding` | QML and DQML coset decoding; sampling decoder conditional distribution and stabilizer-coset posterior invariance; **Theorem 1** (`theorem_dqml_vs_sampling`) proving $P_{\mathrm{DQML}} \le P_{\mathrm{S}} \le 2 P_{\mathrm{DQML}}$ via the sharp quadratic bound $P_{\mathrm{S}} \le 1 - (1 - P_{\mathrm{DQML}})^2$; 3-qubit repetition non-vacuity witness ($0 < P_{\mathrm{DQML}} < 1$) and formal counterexample `appendixA_eq45_literal_false` to the typographical parenthesization in Equation (45) (`main.tex:1955`). |
| Section 3.1 (`\label{sec:BP}`, Fig. 1 `\label{fig:Steane}`, Eqs. 17–28) | `Papers.arxiv_2312_10950.BeliefPropagation` | Canonical `CodingTheory.TannerGraph.ofMatrix`; $[[7,1,3]]$ Steane code (`steaneH1`) with proved $k=1$, $d=3$, and exact Figure 1 Tanner-graph incidences; channel LLR, repaired sum-product BP using `Real.artanh` with exact factor of 2, star-tree posterior LLR exactness theorem, formal counterexample `eq21_literal_counterexample` to literal Eq. (21) (`main.tex:544–551`), message saturation $[-K, K]$, and stateful `bpRunFrom` iteration with syndrome soundness. |
| Sections 4.3, 4.6 & 5 (`\label{subsec:BPGD_algo}`, Algs. 1–2, Eqs. 35–36) | `Papers.arxiv_2312_10950.GuidedDecimation` | Deterministic BPGD (Algorithm 1) continuously threading BP messages across decimation rounds, syndrome soundness, round/decimation/iteration bounds, round-limit monotonicity, and Tanner-graph edge-count $O(RTn)$ / $O(Tn^2)$ complexity bounds; randomized BPGD-rd (Algorithm 2), candidate pool properties, degenerate CSS decoding success, and concrete Steane and Poulin–Chung two-qubit decimation (including end-to-end `bpgdRun`) witnesses. |
| Section 6 (`\label{sec:QBPGD}`, Alg. 3 `\label{alg:Q-BPGD}`, Eqs. 37–43) | `Papers.arxiv_2312_10950.QuaternaryBPGD` | Quaternary Pauli representation $E(q)$ on canonical `Matrix.pauliHermOp`/`Matrix.pauliOp` (including the 5-qubit example $E(1,0,2,3,0)$), depolarizing channel priors, quaternary reliability bounds, $\epsilon \to 0$ soft-to-hard decimation limit, Walsh–Hadamard quaternary sum-product BP, Algorithm 3 (Q-BPGD) with continuous message threading, syndrome soundness, round-limit monotonicity, and $[[4,2,2]]$ CSS convergence witness. |
| Umbrella | `Papers.arxiv_2312_10950` | Re-exports all six modules for `arXiv:2312.10950v2`. |
