# A Spectral Analysis of The Correlated Random Walk (`arXiv:2310.20220v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yusuke Ide and Akihiro Narimatsu, *A Spectral Analysis of The Correlated Random Walk* (`arXiv:2310.20220v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The items below record minor mathematical discrepancies and tacit boundary hypotheses encountered while formalizing Yusuke Ide and Akihiro Narimatsu, *A Spectral Analysis of The Correlated Random Walk* (`arXiv:2310.20220v1`).

### 1. Path non-triviality, boundary irreducibility, and non-vanishing denominators (`main.tex` lines 80, 97, 140–150, 162, 167, 215–216, 468–473, 481–490, 494, 517–519, 535–541)

- **Source statement**: Section 2 (`main.tex`, lines 80, 97) defines the path $P_{n+1}$ with vertex set $V_{n+1} = \{0, 1, \dots, n\}$ and edge set $E_{n+1} = \{(x, x+1) : x = 0, \dots, n-1\}$, and specifies $0 \le p_{x,J} \le 1$ ($J \in \{L, R\}$) and $0 < |p_{x,L} - p_{x,R}| < 1$ for $x = 0, \dots, n$. Section 4.2 (`main.tex`, line 494) invokes the irreducibility of $U$ and divides by $\prod_{y=0}^{x-1}(-q_y(R))$ (`main.tex`, line 167) and $\prod_{y=1}^x p_{y,R}$ (`main.tex`, lines 468–473).
- **Note**: Throughout Sections 3–4 (`main.tex`, lines 140–150, 162, 215–216, 481–490, 517–519), the matrices $B$ and $Q$ and eigenvectors $\mathbf{u}_{\pm m}$ treat $0$ and $n$ as distinct boundary vertices with $E_{n+1}$ non-empty, implicitly requiring $1 \le n$. Moreover, allowing $p_{x,R} = 0$ or $p_{x,L} = 1$ satisfies $0 \le p_{x,J} \le 1$ and $0 < |p_{x,L} - p_{x,R}| < 1$, yet causes $-q_x(R) = 0$ and $p_{x,R} = 0$ in the denominators of $\pi(x)$ and $v_0(x)$, causes $\pi(x) = 0$ (making $D_{\pi^{1/2}}$ singular in `Lemma 3.2`) when $p_{x,L} = 1$ ($x \ge 1$), and renders $U$ reducible (at any $x$, $p_{x,L} = 1$ traps the walk on $\{(y, J) : y < x\} \cup \{(x, L)\}$ and $p_{x,R} = 0$ traps it on $\{(y, J) : y > x\} \cup \{(x, R)\}$). For example, on $P_2$ ($n = 1$) with $(p_{0,L}, p_{0,R}) = (1, 1/2)$ and $(p_{1,L}, p_{1,R}) = (1/2, 0)$, both $|0, L\rangle$ and $|1, R\rangle$ are stationary probability distributions of $U$, so the eigenvalue $1$ is not simple and $\lim_{t \to \infty} \mathbb{P}_{|\varphi\rangle}(X_t = 0)$ depends on $|\varphi\rangle$ ($1$ versus $0$), contradicting `Corollary 4.5`.
- **Formalization repair**: `CRWPath` (`Papers/arxiv_2310_20220/Basic.lean`) requires $1 \le n$, $0 \le p_{x,L} < 1$, and $0 < p_{x,R} \le 1$ for all $x \in \{0, \dots, n\}$. The two-state reducible counterexample is formalized in `Papers.arxiv_2310_20220.reducibleBoundary_two_stationary_dists` (`Papers/arxiv_2310_20220/Counterexamples.lean`).

### 2. Sign of inner products with $\langle q_{2,y}|$ (`main.tex` lines 155–158)

- **Source statement**: Section 3 (`main.tex`, lines 155–158) writes
  $$(\langle q_{2,y}| \otimes \langle y|) U (|x\rangle \otimes |w_{2,x}\rangle) = \nu_{2,x} (B)_{y,x}$$
  for $(y, x) \in \{(x-1, x), (x+1, x), (0, 0), (n, n)\}$.
- **Note**: Because $U(|x\rangle \otimes |w_{2,x}\rangle) = \nu_{2,x} S(|x\rangle \otimes |w_{2,x}\rangle)$ and $(B)_{y,x} = (\langle -q_{2,y}| \otimes \langle y|) S (|x\rangle \otimes |w_{2,x}\rangle)$ (`main.tex`, line 121), pairing with $+\langle q_{2,y}|$ introduces a minus sign:
  $$(\langle q_{2,y}| \otimes \langle y|) U (|x\rangle \otimes |w_{2,x}\rangle) = -\nu_{2,x} (B)_{y,x}.$$
- **Formalization repair**: Formalized with the exact minus sign in `CRWPath.inner_leftEig2_evolOp_rightEig2` (`Papers/arxiv_2310_20220/Jacobi.lean`) and the $+ \nu_{2,x} (B)_{y,x}$ identity with $\langle -q_{2,y}|$ in `CRWPath.inner_negLeftEig2_shiftOp_rightEig2`. The un-negated equality has a counterexample formalized in `Papers.arxiv_2310_20220.inner_leftEig2_evolOp_rightEig2_ne_pos` (`Papers/arxiv_2310_20220/Counterexamples.lean`).

### 3. Eigenvalue index in `Lemma 4.2` (`main.tex` line 233)

- **Source statement**: `Lemma 4.2` (`main.tex`, line 233) reads: "The vectors ${\bf a}_m$ and ${\bf b}_m = S{\bf a}_m$ which are related to $\lambda_m$ are linearly dependent if and only if $\lambda_{n+1} = -1$."
- **Note**: Since the minimum eigenvalue $\lambda_{n+1}$ of $B$ always equals $-1$ (`main.tex`, line 269), the right-hand side $\lambda_{n+1} = -1$ does not depend on $m$, whereas ${\bf a}_m$ and ${\bf b}_m$ are linearly independent for $m \in \{1, \dots, n\}$ and linearly dependent if and only if $\lambda_m = -1$ (equivalently $m = n + 1$, as used in the proof at `main.tex`, line 267).
- **Formalization repair**: Formalized as `¬ LinearIndependent ℝ ![w.modeVecA m, w.modeVecB m] ↔ w.jacobiEigVal m = -1` in `CRWPath.not_linearIndependent_modeVecA_modeVecB_iff` (`Papers/arxiv_2310_20220/SubspaceSpectrum.lean`), together with `CRWPath.jacobiEigVal_last_eq_neg_one`. A concrete linear-independence witness for $m = 0$ alongside $\lambda_n = -1$ is proved in `Papers.arxiv_2310_20220.modeVecA_modeVecB_linearIndependent_zero` (`Papers/arxiv_2310_20220/Counterexamples.lean`).

## Source & Attribution

- **Title**: *A Spectral Analysis of The Correlated Random Walk*
- **Author(s)**: Yusuke Ide, Akihiro Narimatsu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2310.20220 (`arXiv:2310.20220v1`); arXiv math.PR (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, constructions, lemmas, propositions, theorems, and corollaries in Sections 2–4 of `arXiv:2310.20220v1` under standard Lean axioms:

- **Correlated random walk on the path `P_{n+1}` (`1 ≤ n`)**: state space `𝒮_{n+1} = Fin (n + 1) × {L, R} → ℝ`, local `2 × 2` coin matrices `C_x`, global coin operator `C`, reflecting shift operator `S`, time evolution operator `U = S * C`, and local coin spectral decomposition.
- **Jacobi matrix similarity and simple real spectrum**: induced `(n + 1) × (n + 1)` Jacobi matrix `B`, stationary weights `π(x)`, diagonal similarity `D_{π^{1/2}}`, real symmetric tridiagonal matrix `J = D_{π^{1/2}}^{-1} B D_{π^{1/2}}`, isospectrality of `B` and `J` (`Lemma 3.2`), and `n + 1` simple real eigenvalues `λ_0 > λ_1 > ... > λ_n` (`Proposition 3.1`).
- **Invariant two-dimensional subspaces and root regimes**: isospectral coin assumption (`Assumption 4.1`), invariant subspaces `Span(a_m, b_m)`, `Lemma 4.2` characterizing linear dependence of `a_m` and `b_m` via `λ_m = -1`, quadratic eigenvalues `μ_{±m}`, discriminant condition (`Assumption 4.3`), and sharp open-interval localizations for both `ν_2 > 0` (`Figure 1`) and `ν_2 < 0` (`Figure 2`).
- **Birth-death stationary distribution, complete spectrum, and limiting distribution**: stationary distribution `v_0` and birth-death transition matrix `Q` satisfying detailed balance, stationary eigenvector `u_0` of `U` for eigenvalue `1`, simplicity of all `2(n + 1)` eigenvalues of `U` and explicit eigenvectors including the alternating mode `u_{n+1} = a_{n+1}` (`Theorem 4.4`), spectral power expansion of `U^t`, and convergence of the position distribution `ℙ_{|φ⟩}(X_t = x)` to `p_{∞,n}(x) = v_0(x)` (`Corollary 4.5`) for every initial probability distribution `φ`.

See `## Formalization Notes` for minor statement clarifications (path non-triviality `1 ≤ n` and strict interior coin bounds `p_{x,L} < 1` and `0 < p_{x,R}` for irreducibility and non-vanishing denominators, sign convention in inner products with `⟨q_{2,y}|`, and index notation in `Lemma 4.2`).

## Module Map

- `Papers/arxiv_2310_20220/Basic.lean`: Path CRW carrier `CRWPath`, state space `StateSpace`, coin/shift/evolution operators `C`, `S`, `U = S * C`, stochasticity, and local coin spectral decomposition.
- `Papers/arxiv_2310_20220/Jacobi.lean`: Jacobi matrix `B`, inner-product identities with `S` and `U`, stationary weights `π`, symmetrized Jacobi matrix `J`, `Lemma 3.2`, and `Proposition 3.1`.
- `Papers/arxiv_2310_20220/SubspaceSpectrum.lean`: Isospectral coin assumption (`Assumption 4.1`), mode vectors `a_m, b_m`, matrix action of `U` (`Eq. (2)`), bounds `-1 ≤ λ_m < 1` and `λ_n = -1`, and `Lemma 4.2`.
- `Papers/arxiv_2310_20220/RootRegimes.lean`: Quadratic eigenvalues `μ_{±m}`, eigenvectors `u_{±m}`, discriminant bounds (`Assumption 4.3`), and sharp root-interval theorems for `ν_2 > 0` and `ν_2 < 0`.
- `Papers/arxiv_2310_20220/SpectralMain.lean`: Birth-death stationary distribution `v_0` and transition matrix `Q`, stationary eigenvector `u_0`, `Theorem 4.4`, spectral expansion of `U^t`, and `Corollary 4.5`.
- `Papers/arxiv_2310_20220/Counterexamples.lean`: Spatially inhomogeneous intended-domain non-vacuity witnesses (`ν_2 > 0` and `ν_2 < 0`) and compiling counterexamples for `## Formalization Notes`.
