# A Unified Treatment of Tractability for Approximation Problems Defined on Hilbert Spaces

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of:

> Onyekachi Emenike, Fred J. Hickernell, and Peter Kritzer, *A Unified Treatment of Tractability for Approximation Problems Defined on Hilbert Spaces*, `arXiv:2310.17777v2` (2023), `Submission_231023_arxiv.tex`.

## Source & Attribution

- **Title**: *A unified treatment of tractability for approximation problems defined on Hilbert spaces*
- **Author(s)**: Onyekachi Emenike, Fred J. Hickernell, Peter Kritzer
- **Copyright**: Copyright © 2023 Onyekachi Emenike, Fred J. Hickernell, Peter Kritzer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.17777 (`arXiv:2310.17777v2`); DOI: https://doi.org/10.1016/j.jco.2024.101856; Elsevier Mathematics Journals (Rank #180)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled sections, definitions, theorems, propositions, examples, and appendices of `arXiv:2310.17777v2` (Sections 1–5, Table 2, Examples 1–7, Proposition 1 / Appendix 2, and Appendix 1 on weighted exponential Korobov spaces).

Solution operators $\mathrm{SOL}_d : \mathcal{F}_d \to \mathcal{G}_d$ are modeled directly as sequences of compact continuous linear operators between Hilbert spaces over $\mathbb{R}$ or $\mathbb{C}$, with information complexity defined via approximation numbers (`ContinuousLinearMap.infoComplexity`) and proven equal to the minimum adaptive linear-information budget (`ContinuousLinearMap.AdaptiveLinearAlgorithm`) achieving worst-case unit-ball error at most $\varepsilon$. The Appendix 1 application instantiates the theory directly on the weighted exponential Korobov Hilbert spaces `QMC.ExponentialKorobov` and their compact $L^2([0, 1]^d)$ embeddings `QMC.korobovToL2`.

Several minor statement discrepancies in the source text—most notably the incompatibility at $\mathbf{p} = \mathbf{0}$ between `\eqref{eq:Tlim}` and `\eqref{eq:ptauassume}`, the need for right-continuity of $T(\cdot, d, \mathbf{p})$ in the necessity directions, and typographical sign/index slips in Examples 4, 5, 7 and `\eqref{eq:comprestr}`—are documented with compiling counterexamples in [Formalization Notes](#formalization-notes) and repaired in the main theorems.

## Module Map

| Source section | Module | Contents |
| :--- | :--- | :--- |
| §1, §2.1 | `Papers.arxiv_2310_17777.Defs` | 1-indexed singular values `singVal`, diagonal `ℓ²` operators `diagOp`, tractability function predicates, adaptive algorithm bridge, optimal sets, and restricted/tail sums |
| §2.2 | `Papers.arxiv_2310_17777.StrongTractability` | Strong $T$-tractability equivalence, parameter closures, and Pareto-optimal parameter sets |
| §2.3 | `Papers.arxiv_2310_17777.Tractability` | $T$-tractability equivalence with $d$-dependent summation cutoffs, closures, and optimal parameter sets |
| §3, App. 2 | `Papers.arxiv_2310_17777.PropositionOne` | Equivalence of the exponential (strong) polynomial tractability sum conditions with the Kritzer–Woźniakowski conditions |
| §3 | `Papers.arxiv_2310_17777.Examples` | Instantiations for algebraic/exponential polynomial, separable, non-separable, and algebraic/exponential quasi-polynomial tractability, plus `geoDiagSol` witness |
| §4 | `Papers.arxiv_2310_17777.SubHTractability` | Sub-$h$ functions, generalized inverse `hInv`, joint filter `jointAtTopFilter`, sub-$h$-$T$ equivalence, and $(s, t)$-weak tractability |
| §5 | `Papers.arxiv_2310_17777.RestrictedTractability` | Restricted domains, cutoff $\mathscr{U}(d)$, active index sets, and restricted (strong) tractability characterizations |
| App. 1 | `Papers.arxiv_2310_17777.KorobovExample` | Weighted exponential Korobov $L^2$-approximation family, singular-value lattice bijection, and exponential strong tractability theorem |
| Counterexamples | `Papers.arxiv_2310_17777.Errata` | Compiling Lean counterexamples on canonical Hilbert-space operators for each discrepancy in [Formalization Notes](#formalization-notes) |
| Umbrella | `Papers.arxiv_2310_17777` | Re-exports all modules of the formalization |

## Formalization Notes

All references below refer to the compiled text of `Submission_231023_arxiv.tex` (`arXiv:2310.17777v2`). Each discrepancy is verified with compiling Lean counterexamples on canonical carriers in `Papers/arxiv_2310_17777/Errata.lean` and repaired in the corresponding formalization modules.

1. **Inconsistency of `\eqref{eq:Tlim}` and `\eqref{eq:ptauassume}` at $\mathbf{p} = \mathbf{0}$ (Section 2.1, lines 240 & 248; Table 2, lines 255–277)**
   - **Discrepancy**: Equation `\eqref{eq:Tlim}` requires $\lim_{\varepsilon \to 0} T(\varepsilon^{-1}, d, \mathbf{p}) = \infty$ for all $\mathbf{p} \in [0, \infty)^s$, while `\eqref{eq:ptauassume}` requires $[T(\varepsilon^{-1}, d, \mathbf{p})]^\tau \le K_{\mathbf{p},\tau}\, T(\varepsilon^{-1}, d, \tau \mathbf{p})$ for all $\mathbf{p} \in [0, \infty)^s$ and $\tau \ge 1$. Taking $\mathbf{p} = \mathbf{0}$ and $\tau = 2$ in `\eqref{eq:ptauassume}` yields $T(\varepsilon^{-1}, d, \mathbf{0}) \le K_{\mathbf{0}, 2}$ uniformly in $\varepsilon > 0$, contradicting `\eqref{eq:Tlim}` at $\mathbf{p} = \mathbf{0}$. Moreover, the polynomial and quasi-polynomial functions in Table 2 and Examples 1, 2, 5, and 6 are constant in $\varepsilon$ when $p = 0$.
   - **Counterexample**: `Papers.arxiv_2310_17777.not_isRawPaperTractabilityFun` (proving `¬ IsRawPaperTractabilityFun T` for every `T`), together with `algPolyTractFun_not_tendsto_zero`, `expPolyTractFun_not_tendsto_zero`, `algQuasiPolyTractFun_not_tendsto_zero`, and `expQuasiPolyTractFun_not_tendsto_zero`.
   - **Repaired formulation**: `IsBaseTractabilityFun` and `IsTractabilityFun` in `Defs.lean` scope `tendsto_top` to strictly positive parameters $\forall j,\, 0 < p_j$, matching all Table 2 tractability functions while preserving all five main characterizations.

2. **Missing Right-Continuity Hypothesis in Necessity Proofs (Subsections 2.2–2.3, lines 391 & 501; Section 4, line 880; Section 5, lines 1132 & 1263; and line 344)**
   - **Discrepancy**: The necessity arguments for Theorems 1–5 assert that $i(\varepsilon, d, \mathbf{p}) = \lfloor C_{\mathbf{p}} T(\varepsilon^{-1}, d, \mathbf{p}) \rfloor + 1$ attains every integer value above its baseline as $\varepsilon$ varies, which implicitly requires $T(\cdot, d, \mathbf{p})$ to have no upward jump discontinuities. Without right-continuity of $x \mapsto T(x, d, \mathbf{p})$ on $(0, \infty)$, the necessity implications fail for step functions satisfying all remaining conditions. Additionally, in the sufficiency step on line 344, the set equality $\lambda_{n+1,d} \le \varepsilon \iff T(\lambda_{n+1,d}^{-1}, \mathscr{D}, \mathbf{p})^{-1} \le T(\varepsilon^{-1}, \mathscr{D}, \mathbf{p})^{-1}$ fails whenever $T(\cdot, \mathscr{D}, \mathbf{p})$ is flat on an interval (such as `algPolyTractFun` on $(0, 1]$).
   - **Counterexamples**: `Papers.arxiv_2310_17777.stepT` and the compact `ℓ²(ℕ, ℝ)` operator `Papers.arxiv_2310_17777.stepDiagSol` (`isStronglyTractable_stepDiagSol_stepT` alongside `not_strongTractSumCond_stepDiagSol_stepT`, `not_tractSumCond_stepDiagSol_stepT`, `not_restStrongTractSumCond_stepDiagSol_stepT`, and `not_restTractSumCond_stepDiagSol_stepT`); `Papers.arxiv_2310_17777.stepSubHT` and `Papers.arxiv_2310_17777.stepSubHSol` (`isSubHTTractable_stepSubHSol_stepSubHT` alongside `not_subHTSumCond_stepSubHSol_stepSubHT`); and `Papers.arxiv_2310_17777.comp_equiv_eq_counterexample` for line 344 on `scaledGeoDiagSol` with `algPolyTractFun`.
   - **Repaired formulation**: `IsBaseTractabilityFun` and `IsTractabilityFun` include right-continuity (`rightContinuous`), and the sufficiency lemmas in `Defs.lean` and `SubHTractability.lean` use strict inequality (`infoComplexity_le_of_restSum_bound`) rather than line 344's set equality. In `SubHTractability.lean`, `hInv` is also defined via `sInf` so Theorem 3 holds without assuming continuity of $h$, and the `d`-dependent $d_c^*$ in line 909 is avoided via a uniform split on $V - d \le \lambda_{1,d}^{-1}$.

3. **Non-Separable Tractability Lower Limit and Unboundedness (Section 3, Example 4, lines 698–714)**
   - **Discrepancy**: In Example 4 ($T(\varepsilon^{-1}, d, p) = \exp(p\,\hat{\phi}(\varepsilon^{-1})\,\hat{\psi}(d))$), the displayed summability condition on line 711 writes the lower summation index as $\lceil L_p\, \hat{\phi}(0)^{p\,\hat{\psi}(d)} \rceil$ instead of $\lceil L_p \exp(p\,\hat{\phi}(0)\,\hat{\psi}(d)) \rceil$ (and omits the upper limit $\infty$, `< \infty`, and the divergence/right-continuity hypotheses on $\hat{\phi}$). When $\hat{\phi}(0) = 0$, the literal formula yields lower index $0$ outside the 1-based singular-value indexing.
   - **Counterexample**: `Papers.arxiv_2310_17777.example4_lower_limit_discrepancy` (`TZero = exp 1` vs `1` for $\hat{\phi}(x) = x + 1$, and `TZero = 1` vs `0` for $\hat{\phi}(x) = x$).
   - **Repaired formulation**: `Papers.arxiv_2310_17777.exists_isTractable_nonSepTractFun_iff` in `Examples.lean` establishes the characterization with $\exp(p \inf_{x > 0} \hat{\phi}(x) \hat{\psi}(d))$ under divergence and right-continuity of $\hat{\phi}$.

4. **Algebraic Quasi-Polynomial Summability Condition (Section 3, Example 5, line 730)**
   - **Discrepancy**: Line 730 writes $\max\{1, \lambda_{i,d}\}$ instead of $\max\{1, \lambda_{i,d}^{-1}\}$ in the denominator. Because $\lambda_{i,d} \to 0$ for every compact operator, $\max\{1, \lambda_{i,d}\} = 1$ for all sufficiently large $i$, causing the literal series to diverge for every problem, including algebraically quasi-polynomially tractable ones.
   - **Counterexample**: `Papers.arxiv_2310_17777.example5_literal_sum_diverges_on_geoDiagSol`, showing `geoDiagSol` ($\lambda_{i,d} = 2^{-i}$) is algebraically quasi-polynomially tractable at $p = 1$ while the literal series of line 730 fails `TailSummable` for every $p \ge 0$ and $L > 0$.
   - **Repaired formulation**: `Papers.arxiv_2310_17777.exists_isTractable_algQuasiPolyTractFun_iff` in `Examples.lean` uses $\max\{1, \lambda_{i,d}^{-1}\}$ in the denominator.

5. **Weak Tractability Characterization Exponent Sign (Section 4, Example 7, lines 963–966)**
   - **Discrepancy**: Line 965 writes $\exp(-c\,(\min\{1, \lambda_{i,d}\}^s + d^t))$ with $+s$ instead of $\exp(-c\,(\max\{1, \lambda_{i,d}^{-1}\}^s + d^t))$ (equivalently $\min\{1, \lambda_{i,d}\}^{-s}$). As $\lambda_{i,d} \to 0$, $\min\{1, \lambda_{i,d}\}^s \to 0$ and the summands converge to $\exp(-c d^t) > 0$, so the literal series diverges for every compact operator with infinitely many positive singular values. Line 963 also omits $\max(1, \cdot)$ inside $\log(\mathrm{comp}(\varepsilon, d))$.
   - **Counterexample**: `Papers.arxiv_2310_17777.example7_literal_sum_diverges_on_geoDiagSol`, showing `geoDiagSol` is $(1, 1)$-weakly tractable while the literal line 965 series diverges for all $c, s, t > 0$.
   - **Repaired formulation**: `Papers.arxiv_2310_17777.weakTractable_iff` in `SubHTractability.lean` uses $\max\{1, \lambda_{i,d}^{-1}\}^s + d^t$ inside $\exp(-c(\cdot))$ and $\log(\max(1, \mathrm{comp}(\varepsilon, d)))$.

6. **Restricted-Domain Complexity Range Inclusion and Appendix 2 Threshold (Section 5, `\eqref{eq:comprestr}`, line 1024; Appendix 2, line 1489)**
   - **Discrepancy**: Equation `\eqref{eq:comprestr}` asserts $\mathrm{comp}(\varepsilon, d) \in \mathcal{I}_d = \{1, \dots, \mathscr{U}(d)\}$ when $\mathscr{U}(d) > 0$, omitting $0$ when $\varepsilon \ge \lambda_{1,d}$. In Appendix 2, line 1489 asserts $n / (d^q K) \le [1 + \log(1 + \lambda_{n+1,d}^{-1})]^p$ for all $n > \lceil L_{(p,q)} d^q \rceil$, whereas near $n = \lceil L_{(p,q)} d^q \rceil + 1$ the numerator $n - \lceil L_{(p,q)} d^q \rceil + 1$ is $2$ while $n \approx L_{(p,q)} d^q$, requiring a larger threshold constant $C = \max(2 L_{(p,q)} + 2, 2 M 4^p)$ in `\eqref{eq:KW_exp_pt}`.
   - **Counterexample**: `Papers.arxiv_2310_17777.eq_comprestr_zero_counterexample` on `geoDiagSol` with $\mathscr{E}(d) = 1/4$ and $\varepsilon = 2$.
   - **Repaired formulation**: `Papers.arxiv_2310_17777.infoComplexity_mem_insert_zero_restIdxSet` in `RestrictedTractability.lean` proves $\mathrm{comp}(\varepsilon, d) \in \{0\} \cup \mathcal{I}_d$, and `PropositionOne.lean` proves both equivalences of Proposition 1 completely using the enlarged threshold constant in the converse.
