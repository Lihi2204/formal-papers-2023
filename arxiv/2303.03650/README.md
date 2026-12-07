# Systematic Approaches to Generate Reversiblizations of Markov Chains (`arXiv:2303.03650v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael C. H. Choi and Geoffrey Wolfer, *Systematic Approaches to Generate
Reversiblizations of Markov Chains* (`arXiv:2303.03650v4`), inside
`namespace Papers.arxiv_2303_03650`.

## Formalization Notes

The notes below record mathematical boundary and normalization discrepancies encountered while
formalizing `paper.tex` (`arXiv:2303.03650v4`, Michael C. H. Choi
and Geoffrey Wolfer, *Systematic Approaches to Generate Reversiblizations of Markov Chains*). Every
item below corresponds to compiled LaTeX prior to `\end{document}` under the paper's stated
assumptions, is accompanied by a compiling counterexample on finite-state Markov generators inside
`namespace Papers.arxiv_2303_03650`, and is paired with the amended theorem proved under
standard Lean axioms.

---

### 1. Boundary Behavior of $D_f(M \Vert L)$ at Off-Diagonal Zeros under $0 \cdot f(a / 0) = 0$

- **Compiled source locations** (`paper.tex`, `arXiv:2303.03650v4`):
  - Section 2, equations `(2.1)` (lines 204–219) and `(2.3)` (lines 226–228);
  - Section 3.2, Theorem 3.3 (lines 336–377), Corollary 3.1 (lines 403–445), and Corollary 3.2
    (lines 453–495);
  - Section 3.3, Definition 3.1 (lines 919–923), Definition 3.2 (lines 924–928), Theorem 3.4
    (lines 932–944), and Theorem 3.5 (lines 958–970);
  - Section 3.4, Theorem 3.6 (Rényi divergence projections and inequalities, lines 983–1061);
  - Section 3.7, Theorems 3.9–3.10 (existence, uniqueness, and explicit formulas for projection
    centroids, lines 1295–1416).
- **Note**: Equation `(2.1)` defines $D_f(M \Vert L)$ for arbitrary $M, L \in \mathcal{L}$
  using the convention $0 \cdot f(a / 0) = 0$ for $a \ge 0$ (line 215), and equation `(2.3)`
  defines $M^f(L, \pi)$ and $M^{f^*}(L, \pi)$ by minimizing over all $M \in \mathcal{L}(\pi)$.
  Under $0 \cdot f(a / 0) = 0$:
  1. The zero matrix $0$ belongs to $\mathcal{L}(\pi)$ and satisfies $D_f(L \Vert 0) = 0$ for every
     $L \in \mathcal{L}$ (`genFDiv_zero_right`), so $M = 0$ minimizes $M \mapsto D_f(L \Vert M)$
     over unrestricted $\mathcal{L}(\pi)$ (`isUnrestrictedGenFStarProj_zero`). For a positive
     off-diagonal non-reversible $\pi$-stationary generator $L$, $D_{\chi^2}(L \Vert P_2) > 0 =
     D_{\chi^2}(L \Vert 0)$, so $P_2$ is not a global minimizer over unrestricted
     $\mathcal{L}(\pi)$ and the Pythagorean identity fails at $\overline{M} = 0$.
  2. When $L \in \mathcal{L}$ has asymmetric off-diagonal zeros (e.g., an irreducible unidirectional
     3-cycle) and $M_1 \in \mathcal{L}(\pi)$ has positive off-diagonal entries, conjugate symmetry
     $D_H(M_1 \Vert L) = D_H(L \Vert M_1)$ fails because $f_{1/2}(0) > 0$, and $D_H(M_1 \Vert L) <
     D_H(P_{1/2} \Vert L)$.
  3. In Section 3.3, when $L(x, y) > 0 = M(x, y)$ for some $x \ne y$ with $\pi(x) > 0$, the
     midpoint $(L(x, y) + M(x, y)) / 2$ is strictly positive while the $(x, y)$ summand of
     $D_h(L \Vert M)$ (and of $D_{\chi^2}(L \Vert M)$ or $D_{\mathrm{KL}}(L \Vert M)$) vanishes,
     so $JS(L \Vert M) \ne D_{h_{\mathrm{JS}}}(L \Vert M)$, $\Delta(L \Vert M) \ne
     D_{h_\Delta}(L \Vert M)$, $JS(L \Vert M) > \frac{1}{2}(D_{\mathrm{KL}}(L \Vert M) +
     D_{\mathrm{KL}}(M \Vert L))$, and $\Delta(L \Vert M) > D_{\chi^2}(L \Vert M)$.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2303_03650.posAsymGeneratorFinThree_chiSq_zero_counterexample`
    (`Papers/arxiv_2303_03650/AlphaAndRenyiProjections.lean`);
  - `Papers.arxiv_2303_03650.pureCyclicGeneratorFinThree_hellinger_boundary_counterexample`
    (`Papers/arxiv_2303_03650/AlphaAndRenyiProjections.lean`);
  - `Papers.arxiv_2303_03650.starReversibleFinThree_boundary_counterexample`
    (`Papers/arxiv_2303_03650/SymmetricDivergences.lean`).
- **Resolution**: Matching the interior parameterization $a = \pi(x) M(x, y) \in (0, \infty)$ used
  in Section 3.7.1 (lines 1371–1395), `IsGenFProj`, `IsUniqueGenFProj`, `IsGenFStarProj`,
  `IsUniqueGenFStarProj`, `IsGenFProjCentroid`, and `IsGenFStarProjCentroid` quantify over positive
  off-diagonal reversible generators (`IsPosReversibleGenerator`), while `IsUnrestrictedGenFProj`
  and `IsUnrestrictedGenFStarProj` record the boundary formulation over all of $\mathcal{L}(\pi)$.
  Conjugate duality, the Section 3.3 identities and bounds, and the Rényi divergence minimizations
  and inequalities of Theorem 3.6 are proved under `HasPosOffDiag L` (as well as under matching
  off-diagonal zero sets where applicable, e.g. `genFDiv_eq_starConjugate_of_support_eq`).
  Similarly, the centroid existence, uniqueness, and closed-form theorems in Theorems 3.9–3.10
  assume `0 < n`, `∀ x, 0 < π x`, and `HasPosOffDiag (L i)` for the input generators (or edge
  coverage `∃ i, 0 < L i x y ∨ 0 < L i y x` in `exists_isUniqueGenFProjCentroid_of_pos_edge`).

---

### 2. Constant Factor $1 / 2$ in $f_2(t)$ vs. $\chi^2$-Divergence Generator

- **Compiled source location** (`paper.tex`, `arXiv:2303.03650v4`):
  Section 3.2, lines 318–324 (`f_2(t) = (t - 1)^2` and `D_{\chi^2} := D_{f_2}`).
- **Note**: Substituting $\alpha = 2$ into $f_\alpha(t) =
  \frac{t^\alpha - \alpha t - (1 - \alpha)}{\alpha(\alpha - 1)}$ (line 311) yields
  $f_2(t) = \frac{1}{2}(t - 1)^2$ rather than $(t - 1)^2$ (for instance at $t = 2$,
  $f_2(2) = 1 / 2 \ne 1 = (2 - 1)^2$).
- **Compiling Lean verification**:
  - `Papers.arxiv_2303_03650.alphaDivGen_two_of_pos` and
    `Papers.arxiv_2303_03650.genChiSqDiv_eq_two_mul_genAlphaDiv_two`
    (`Papers/arxiv_2303_03650/AlphaAndRenyiProjections.lean`), together with the concrete
    separation `Papers.arxiv_2303_03650.alphaDivGen_two_ne_chiSqDivGen`
    (`Papers/arxiv_2303_03650/ProjectionCentroids.lean`).
- **Resolution**: `chiSqDivGen` is defined as $(t - 1)^2$ (matching Section 3.3 Definition 3.2,
  Section 3.6 Theorem 3.8, and Section 3.7 Theorem 3.10(2)), related to `alphaDivGen 2` by the
  exact identity $D_{\chi^2}(M \Vert L) = 2\,D_2(M \Vert L)$. Since positive scalar multiplication
  preserves minimizers, Pythagorean identities, bisection laws, parallelogram laws, and centroids,
  all statements in Corollary 3.1 and Theorem 3.10(2) hold unchanged.

---

### 3. Equality Characterization in Peskun Ordering for Nonpositive Power-Mean Orders

- **Compiled source locations** (`paper.tex`, `arXiv:2303.03650v4`):
  - Section 3.5, Theorem 3.7 (lines 1109–1142 and proof line 1152);
  - Section 4.1.2, Theorem 4.3 (lines 1573–1577).
- **Note**: Theorem 3.7 states for general $L \in \mathcal{L}$ and $p < q$ in
  $\mathbb{R} \cup \{\pm\infty\}$ that equality in $P_q \succeq P_p$ (and in
  $\langle -P_q f, f \rangle_\pi \ge \langle -P_p f, f \rangle_\pi$) holds if and only if $L$ is
  $\pi$-reversible; Theorem 4.3 states that the equalities in
  $P_1 \succeq P_{1/3} \succeq C_{1, \ln} \succeq P_0$ hold if and only if $L$ is
  $\pi$-reversible. When $L \in \mathcal{L}$ has unidirectional transitions ($L(x, y) > 0 =
  L(y, x)$, so $L(x, y) L_\pi(x, y) = 0$ for all $x \ne y$), every nonpositive-order power mean and
  the logarithmic mean vanish off-diagonally: $P_{-\infty} = P_{-1} = P_0 = C_{1, \ln} = 0$, even
  when $L$ is an irreducible $\pi$-stationary non-reversible generator.
- **Compiling Lean counterexample**:
  - `Papers.arxiv_2303_03650.unidirCyclicGeneratorFinThree_powerMeanRev_nonpos_counterexample`
    (`Papers/arxiv_2303_03650/PeskunComparisons.lean`).
- **Resolution**: Equivalence with $\pi$-reversibility is proved unconditionally for all
  $L \in \mathcal{L}$ whenever $0 < q$ (`forall_l2Inner_neg_powerMeanRev_eq_iff_of_zero_lt_right`),
  for the joint chain $P_1 = P_{1/3} = C_{1, \ln} = P_0$
  (`am_lorentz_log_gm_eq_iff_isReversibleGenerator`), and for $P_{1/3} = C_{1, \ln}$, and is proved
  for every $p < q$ in $[-\infty, +\infty]$ as well as $C_{1, \ln} = P_0$ under `HasPosOffDiag L`
  (`forall_l2Inner_neg_powerMeanRev_eq_iff_of_posOffDiag`,
  `logMeanRev_one_eq_powerMeanRev_zero_iff_of_posOffDiag`). In addition, `ENNReal`-valued
  average hitting times and relaxation times (`ctmcAvgHittingTime_*`,
  `genRelaxationTimeENNReal_*`) are proved unconditionally for all Markov generators, while
  real-valued relaxation times (`genRelaxationTime_*`), real `.toReal` average hitting times, and
  asymptotic variances (`genAsympVar_*`) require `0 < genSpectralGap` (which is derived
  automatically under `HasPosOffDiag L`).

---

### 4. Basepoint $1$-Anchoring and Total Jump Flux Factor in the Taylor $\chi^2$ Approximation

- **Compiled source location** (`paper.tex`, `arXiv:2303.03650v4`):
  Section 3.6, Theorem 3.8 (lines 1223–1262).
- **Note**: Equation `(3.19)` bounds $\bigl|D_f(L \Vert M) -
  \frac{f''(1)}{2} D_{\chi^2}(L \Vert M)\bigr|$ by
  $\frac{1}{3!} \Vert f^{(3)} \Vert_\infty (\overline{m} - \underline{m})^3$, where
  $\underline{m} = \min_{L(x,y), M(x,y) > 0} \frac{L(x, y)}{M(x, y)}$,
  $\overline{m} = \max_{L(x,y), M(x,y) > 0} \frac{L(x, y)}{M(x, y)}$, and
  $\Vert f^{(3)} \Vert_\infty = \sup_{x \in [\underline{m}, \overline{m}]} |f^{(3)}(x)|$ (writing
  $\int_{\underline{m}}^x (x - t)^2 f^{(3)}(t)\,\mathrm{d}t$ in line 1254). Two adjustments are
  needed for continuous-time Markov generators:
  1. Because the Taylor expansion is centered at $t = 1$ (where $f(1) = f'(1) = 0$), the integral
     remainder runs from $1$ to $x = L(x, y) / M(x, y)$. Unlike probability distributions, two
     Markov generators can satisfy $L = 2 M$ (even with unit total jump flux
     $\sum_{x \ne y} \pi(x) M(x, y) = 1$), giving $\underline{m} = \overline{m} = 2$ so the
     unanchored right-hand side vanishes while the left-hand side is strictly positive.
  2. Summing the pointwise remainder bound over $x \ne y$ against $\pi(x) M(x, y)$ multiplies the
     right-hand side by the stationary total jump flux
     $\sum_{x \in \mathcal{X}} \pi(x) \sum_{y \ne x} M(x, y)$ (`totalJumpFlux π M`), which can
     exceed $1$ for continuous-time generators even when $1 \in [\underline{m}, \overline{m}]$.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2303_03650.unanchored_chiSq_approx_counterexample_finTwo`
    (`Papers/arxiv_2303_03650/TaylorApproximation.lean`, unit jump flux on `Fin 2` with $L = 2 M$
    and $f(t) = (t - 1)^2 + (t - 1)^4$: unanchored RHS $= 0 < 1 =$ LHS);
  - `Papers.arxiv_2303_03650.unscaled_chiSq_approx_counterexample_finThree`
    (`Papers/arxiv_2303_03650/TaylorApproximation.lean`, $\pi$-stationary generators on `Fin 3`
    with $[\underline{m}, \overline{m}] = [1, 2]$ and $f(t) = (t - 1)^2 + (t - 1)^4$: unscaled
    RHS $= 4 < 5 =$ LHS).
- **Resolution**: `genFDiv_sub_chiSqDiv_le` and the two approximate triangle inequalities
  (`genFDiv_approx_triangle_powerMeanRev_two`, `genFDiv_approx_triangle_powerMeanRev_neg_one`) are
  proved under `HasPosOffDiag L` and `HasPosOffDiag M` (so all off-diagonal ratios $L(x, y) /
  M(x, y)$ are strictly positive and lie in $[\underline{m}, \overline{m}]$), use the $1$-anchored
  interval $[\min(1, \underline{m}), \max(1, \overline{m})]$, and include the factor
  `totalJumpFlux π M`. When `totalJumpFlux π M ≤ 1` and
  $\underline{m}(L, M) \le 1 \le \overline{m}(L, M)$ (in particular whenever `totalJumpFlux π L =
  totalJumpFlux π M ≤ 1`), `genFDiv_sub_chiSqDiv_le_of_flux_le_one` recovers the unscaled bound
  verbatim.

## Source & Attribution

- **Title**: *Systematic Approaches to Generate Reversiblizations of Markov Chains*
- **Author(s)**: Michael C. H. Choi, Geoffrey Wolfer
- **Copyright**: Copyright © 2024 Michael C. H. Choi, Geoffrey Wolfer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.03650 (`arXiv:2303.03650v4`); DOI: https://doi.org/10.1109/tit.2023.3304685; *IEEE Transactions on Information Theory* (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, intermediate lemmas, propositions, theorems, corollaries, and geometric figure
symmetries in the compiled source `paper.tex` (`arXiv:2303.03650v4`)
are formalized and machine-checked **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms, zero external megatheorems, and zero open-conjecture
hypotheses:

- **Information-geometric projections & bisection laws (Sections 2 & 3.1–3.4)**: convex
  $*$-conjugates $f^*(t) = t\,f(1/t)$, conservative $\pi$-duals $L_\pi$ and $\ell^2(\pi)$ adjoints,
  generator $f$-divergences $D_f(M \Vert L)$ and midpoint divergences $\overline{D}_f(L \Vert M)$,
  $\pi$-dual bisection identities (Theorems 3.1–3.2), $\alpha$-, $\chi^2$-, squared Hellinger, and
  Rényi divergence projections onto positive off-diagonal $\pi$-reversible generators, Pythagorean
  identities and inequalities, parallelogram laws and inequalities (Theorem 3.3, Corollaries
  3.1–3.2, Theorem 3.6/Rényi), and Jensen–Shannon / Vincze–Le Cam bounds by Kullback–Leibler and
  $\chi^2$ divergences (Definitions 3.1–3.2, Theorems 3.4–3.5).
- **Continuous-time Markov chains, Peskun ordering & mixing comparisons (Sections 3.5 & 4.1–4.3)**:
  Poisson-uniformized finite-state continuous-time Markov chains $(X_t)_{t \ge 0}$, pathwise first
  hitting times $\tau_A$, Laplace-transform Dirichlet variational principles, expected and
  stationary-average hitting times $t_{\mathrm{av}}(L, \pi)$ (with the eigentime identity),
  spectral gap $\lambda_2(L, \pi)$, relaxation time $t_{\mathrm{rel}}(L, \pi)$, asymptotic variance
  $\sigma^2(h, L, \pi)$ (including time-average variance convergence as $t \to \infty$ and
  Leisen–Mira Peskun monotonicity), and the Markov-chain quadratic–arithmetic–Lorentz–logarithmic–
  geometric–harmonic inequalities (Definition 3.3, Theorem 3.7, Corollary 3.3, Theorem 4.3, and
  dual/TV spectral comparisons).
- **Taylor $\chi^2$ approximation & projection centroids (Sections 3.6–3.7)**: third-order integral
  Taylor approximation of $D_f(L \Vert M)$ by $\frac{f''(1)}{2} D_{\chi^2}(L \Vert M)$ and
  approximate triangle inequalities around $P_2$ and $P_{-1}$ (Theorem 3.8), Figure 1 $2n$-polygon
  $\pi$-dual symmetry, general existence and uniqueness of $f$- and $f^*$-projection centroids
  under strictly convex $f$ (Theorem 3.9 & Remark 3.5), and closed-form $\alpha$-, $\chi^2$-,
  squared Hellinger, and Kullback–Leibler centroids (Theorem 3.10 & Remark 3.6).
- **Generalized-mean & balancing-function reversiblizations (Section 4)**: extended binary power
  means $P_p$ ($p \in [-\infty, +\infty]$), Kolmogorov–Nagumo–de Finetti quasi-arithmetic means,
  Lagrange and Cauchy–Stolarsky means $C_{p, q}$ (Definition 4.1, Theorem 4.1), generalized
  logarithmic means $C_{p, \ln}$ and the limit $q \to 0^+$ (Theorem 4.2, Remark 4.1), dual-mean
  generalized Barker proposals $D_{\mathcal{M}}$ (Theorem 4.4), and zero-diagonal symmetrized
  $*$-conjugate difference reversiblizations $\mathcal{F}_g$ (total variation with
  $P_\infty - P_{-\infty} = \mathrm{TV}$, squared Hellinger, Jensen–Shannon, Vincze–Le Cam, and
  Jeffreys).

Boundary conditions at off-diagonal zeros, the $\alpha = 2$ prefactor in $f_2$, nonpositive-order
Peskun equality hypotheses, and $1$-anchoring / jump-flux scaling in the Taylor $\chi^2$
approximation are documented with compiling finite-state counterexamples in
`## Formalization Notes`.

## Module Architecture

| Module | Source Sections | Key Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2303_03650/BinaryMeans.lean` | §§2, 3.5, 4.1–4.2 | Extended power means `binPowerMean`, quasi-arithmetic, Cauchy/Lagrange, Stolarsky, logarithmic, dual, and balanced means |
| `Papers/arxiv_2303_03650/GeneratorDivergence.lean` | §§2, 3.1, 3.7 | `starConjugate`, `IsReversibleGenerator`, `piDual`, `genFDiv`, `genFDivBar`, projections, Theorems 3.1–3.2 bisection laws |
| `Papers/arxiv_2303_03650/ContinuousTimeProcess.lean` | §3.5 | Uniformized CTMC law `ctmcLaw`, path `ctmcPath`, first hitting time `ctmcHittingTime`, Laplace & expected hitting times |
| `Papers/arxiv_2303_03650/DirichletPeskunTheory.lean` | §§3.5, 4.3 | `PeskunDominates`, Dirichlet form, hitting-time variational principle, `genSpectralGap`, `genRelaxationTime`, eigentime identity |
| `Papers/arxiv_2303_03650/AsymptoticVariance.lean` | §3.5 | `genAsympVar`, Poisson/Dirichlet variational principle, Leisen–Mira Peskun monotonicity, CTMC ergodic variance limit |
| `Papers/arxiv_2303_03650/ReversiblizationFamilies.lean` | §§2, 4.1–4.3 | `powerMeanRev`, `quasiArithRev`, `balancingRev`, `cauchyMeanRev`, `logMeanRev`, `dualMeanRev`, `zeroDiagBalancingRev`, `tvRev` |
| `Papers/arxiv_2303_03650/AlphaAndRenyiProjections.lean` | §§3.2, 3.4 | `genAlphaDiv`, `genChiSqDiv`, `genHellingerSq`, `genRenyiDiv`, Theorem 3.3, Corollaries 3.1–3.2, Theorem 3.6 (Rényi), counterexamples |
| `Papers/arxiv_2303_03650/SymmetricDivergences.lean` | §3.3 | `genKLDiv`, `genJensenShannonDiv`, `genVinczeLeCamDiv`, Definitions 3.1–3.2, Theorems 3.4–3.5, support counterexamples |
| `Papers/arxiv_2303_03650/PeskunComparisons.lean` | §§3.5, 4.1–4.3 | Theorem 3.7, Corollary 3.3, Theorem 4.3, dual & TV spectral-gap bounds, nonpositive-order counterexample |
| `Papers/arxiv_2303_03650/TaylorApproximation.lean` | §3.6 | Theorem 3.8 Taylor $\chi^2$ approximation, approximate triangle inequalities around $P_2$ and $P_{-1}$, `Fin 2`/`Fin 3` counterexamples |
| `Papers/arxiv_2303_03650/ProjectionCentroids.lean` | §§3.5, 3.7 | $\ell^2$-regularized projections, Figure 1 $2n$-polygon symmetry, Theorems 3.9–3.10 centroids ($\alpha$, $\chi^2$, Hellinger, KL) |
