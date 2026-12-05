# Prime Hasse Principles via Diophantine Second Moments (`arXiv:2304.08674v2`)

Lean 4 formalization of Victor Y. Wang, *Prime Hasse principles via Diophantine second moments*
(`arXiv:2304.08674v2`, `main.tex`; published in *J. Assoc. Math. Res.*
3 (2025), no. 1, 1--26, DOI `10.56994/JAMR.003.001.001`).

## Scope

All declarations in `Papers.arxiv_2304_08674` and its supporting `PaperLib/` leaves are proved
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
zero external theorem axioms.

The conditional theorems take the paper's Hardy--Littlewood--Hooley six-cubes second-moment
conjectures explicitly as `Prop` hypotheses (defined in
`PaperLib.NumberTheory.Diophantine.SixCubesMoment`):

- `Diophantine.SixCubesSoftHLHConjecture`: qualitative $E_w(X; d) = o(X^3)$ hypothesis
  (eq. `(1.9)`).
- `Diophantine.SixCubesQuantitativeHLHConjecture`: quantitative power-saving hypothesis
  $E_w(X; d) \ll \lVert w \rVert_{k, \infty} B(w)^k X^{3 - \delta}$ uniform over $d \le X^{\xi\delta}$
  and clean $w \in C^\infty_c(\mathbb{R}^6)$ (eq. `(1.10)`).

The unconditional variance estimate (`Theorem 2.13`), non-archimedean and archimedean local
analysis, truncated singular series statistics (`Theorem 3.9` and its prime-indexed analogue),
cuspidal weight bounds and fiber real-density lower bound (`Lemma 4.1`), and the Section 5 Selberg
sieve upper bound $\sum_{p \le A} r_3(p) \ll A / \log A$ are proved unconditionally under standard
Lean axioms.

In `arXiv:2304.08674v2` (`main.tex`), the Section 4 Sobolev derivative bound for the cuspidal
weight $\nu^\star$ is $\lVert \nu^\star \rVert_{k,\infty} \ll_k R^{2 k}$ (with cuspidal scale
$R = X^{\delta/(300 k)}$), correcting an earlier `arXiv:2304.08674v1` statement claiming
$\lVert \nu^\star \rVert_{k,\infty} \ll_k 1$. The formalization in
`Papers/arxiv_2304_08674/CuspidalWeights.lean` proves the sharp bound
$\lVert \nu^\star \rVert_{k,\infty} \ll_k R^{2 k}$, retains machine-checked proofs showing that the
`v1` uniform $O_k(1)$ bound does not hold for $k \ge 1$, and uses the compatible scale
$R = X^{\delta'/(100 k')}$ to establish `Theorem 1.1`, `Theorem 1.2`, and `Remark 1.3` (see
`## Formalization Notes`).

Section 5 states the upper bound $\sum_{p \le A} r_3(p) \ll A / \log A$ (formalized as
`Papers.arxiv_2304_08674.exists_pos_sum_primes_nonnegCubesCount_le`) followed by three explicitly
unproved open questions regarding $\sum_{p \le A} r_3(p) \gg A / \log A$,
$\sum_{p \le A} r_3(p)^2 \ll A / \log A$, and positive-proportion representability of primes as sums
of three nonnegative cubes; those three open questions are not claimed as theorems in the paper.

## Module Map (`Papers/arxiv_2304_08674/`)

* `Papers/arxiv_2304_08674.lean`: Root module re-exporting all 21 submodules.
* `Defs.lean`: Core definitions across §§1--5 ($\mathcal{E}$, $N_{a,\nu}(X)$, $T_a(n)$,
  $T^\natural_a(n)$, $s_a(K)$, $\nu^{\otimes 2}$, $\sigma_{\infty,a,\nu}(X)$, $\mathrm{Var}(X,K;d)$,
  $\sigma_{p,a}$, $S^+_{\mathbf{0}}(n;d)$, $M_a(K)$, $c_a(n)$, $\mathrm{sq}(n)$, $\mathrm{cub}(n)$,
  $\mathcal{S}(D)$, $\mathcal{C}(D)$, $\gamma_p(a)$, $\gamma(a)$, $\mathscr{E}(K;\eta)$,
  $\nu^\star$, $r_3(a)$).
* `NonArchimedean.lean`, `NonArchimedeanSeries.lean`, `NonArchimedeanMoments.lean`,
  `NonArchimedeanTruncation.lean`: §2.1 local density identities (eq. `(2.9)`), multiplicativity
  (`Proposition 2.2`), local bounds and dyadic sums (`Lemmas 2.3--2.4`), singular series
  convergence (eqs. `(2.8)`, `(2.10)`), prime-power moment identities (`Lemmas 2.5--2.6`),
  unbalanced vanishing (`Lemma 2.7`), and truncated non-archimedean moment approximations
  (`Proposition 2.8`).
* `Archimedean.lean`, `ArchimedeanMoments.lean`: §2.2 fiber real-density rescaling (eq. `(2.23)`),
  surface-integral representation (`Observation 2.9`, eq. `(2.24)`), uniform derivative bounds
  (`Proposition 2.10`), archimedean $L^2$ and mixed moment identities (`Proposition 2.11`), and
  dense congruence-class Poisson quadrature (`Proposition 2.12`, eqs. `(2.25)`--`(2.27)`, and §2.3
  3D $L^2$ Poisson quadrature).
* `NonnegCubesUpperBound.lean`: §2.3 cubic zero-density Selberg sieve setup (`rhoCubicZero`,
  `HasSelbergPrimeDensity`) and §5 upper bound `exists_pos_sum_primes_nonnegCubesCount_le`
  ($\sum_{p \le A} r_3(p) \ll A / \log A$).
* `VarianceEstimates.lean`: §2.3 unconditional integer variance evaluation (`Theorem 2.13`),
  special-point remainder analysis, conditional variance evaluation over integers coprime to
  $P = \prod_{p < X^{\xi\hbar}} p$ (`Theorem 2.14`), and §4 qualitative $d = 1$ variance bound
  under `SixCubesSoftHLHConjecture 1`.
* `LocalSingularSeries.lean`, `EulerProductGamma.lean`, `MollifiedSeries.lean`: §3.1 prime-power
  bounds on $T^\natural_a(n)$ (`Lemma 3.1`, `Propositions 3.2--3.3`), mollifier expansion and
  bounds on $c_a(n)$ (`Lemma 3.4`), local/global Euler factors $\gamma_p(a)$ and $\gamma(a)$ and
  series-to-product bounds (`Proposition 3.5`), and support restriction for $a \in \mathcal{S}(D)$
  (`Lemma 3.6`).
* `TruncatedStatistics.lean`, `TypicalLowerBound.lean`: §3.2 complete residue-ring moment bounds
  (`Lemma 3.7`), restricted $2j$-th moments for general convolutions (`Lemma 3.8`), complement bound
  for $\mathcal{S}(D)$, and typical lower bound for $|s_a(K)|$ (`Theorem 3.9`).
* `PrimeChebyshevLocalSums.lean`, `PrimeMomentSieve.lean`, `PrimeMoments.lean`,
  `PrimeLowerBound.lean`: Chebyshev prime bounds, reciprocal-divisor Selberg sieve, CRT local sum
  estimates, prime-restricted $2j$-th moment estimate for general bilinear convolutions, and the
  prime analogue of `Theorem 3.9` (`exists_pos_card_primes_smallSingularSeriesSet_le`).
* `CuspidalWeights.lean`: §4 smooth cutoffs `stdCuspidalW0` and `stdCuspidalW2`, regularity and
  support bounds for $\nu^\star$, $L^2$ bound, fiber real-density lower bound (`Lemma 4.1`), sharp
  Sobolev bound $\lVert \nu^\star \rVert_{k,\infty} \ll_k R^{2 k}$, and formal refutations of the
  earlier `v1` uniform bound $\lVert \nu^\star \rVert_{1,\infty} \ll 1$.
* `IntegerDensityResults.lean`: §1 & §4 qualitative zero density and quantitative power saving for
  integers (`Theorem 1.1`: `hasseExceptionalSet_density_zero` and
  `exists_pos_card_hasseExceptionalSet_le`) and `Remark 1.3` H1--H2
  (`exists_tendsto_card_bounded_solutions_ge_of_soft`, `card_solutions_ge_mul_log_almost_every_int`).
* `MainResults.lean`: §1 & §4 quantitative prime Hasse principle (`Theorem 1.2`:
  `exists_pos_card_primes_hasseExceptionalSet_le`) and `Remark 1.3` H3
  (`card_solutions_ge_mul_log_almost_every_prime`).

## Shared `PaperLib/` Prerequisites

* `PaperLib.Analysis.Real.CardanoCubic`: signed cube root and Cardano cubic formula.
* `PaperLib.Analysis.Fourier.CompactPoissonResidue`: smooth plateau cutoffs and Poisson residue
  summation bounds.
* `PaperLib.AlgebraicGeometry.LangWeilHypersurface.DiagonalWeil`: Weil-type exponential sum
  bounds for diagonal cubic hypersurfaces over $\mathbb{F}_p$.
* `PaperLib.NumberTheory.ArithmeticFunction.TotientRatioMoment`: inverse-totient moment bounds.
* `PaperLib.NumberTheory.Diophantine.SixCubesMoment`: canonical forms $F_0, F$, special $3$-plane
  classification $\Upsilon$, Sobolev norms $\lVert \cdot \rVert_{k,\infty}$, annular support bounds
  $B(\cdot)$, clean weights, local densities, point counts, and Hardy--Littlewood--Hooley conjecture
  definitions.
* `PaperLib.NumberTheory.GaussSum.CubicPrimePower`: cubic Gauss sums and prime-power estimates.
* `PaperLib.NumberTheory.PowerfulNumbers.Basic`, `PaperLib.NumberTheory.Sieve.SelbergMultiplicative`,
  `PaperLib.NumberTheory.SmoothNumbers.Basic`, `PaperLib.NumberTheory.SmoothNumbers.DivisorTotient`:
  powerful-number decompositions, multiplicative Selberg sieve, and radical-smooth counting bounds.

## Formalization Notes

This note documents manuscript-version alignment and implementation details for the Lean 4
formalization of Victor Y. Wang, *Prime Hasse principles via Diophantine second moments*
(`arXiv:2304.08674v2`, `main.tex`) in `Papers/arxiv_2304_08674/`.

### 1. Sobolev norm growth of the cuspidal weight (Section 4) — Aligned with `arXiv:2304.08674v2`

* **Manuscript status (`arXiv:2304.08674v2` vs. `v1`)**:
  For the Section 4 cuspidal weight
  $$\nu^\star(\mathbf{y}) = w_0(F_0(\mathbf{y})) \int_{r \in [1, R]} d^\times r \prod_{1 \le l \le 3} w_2(|y_l|/r) \prod_{1 \le i < j \le 3} w_2(|y_i + y_j|/r),$$
  where $w_0 \in C^\infty_c(\mathbb{R})$ satisfies $w_0 \ge 0$ and $w_0 \ge 1$ on $[-2, 2]$, and
  $w_2 \in C^\infty_c(\mathbb{R})$ satisfies $w_2 \ge 0$, $w_2 \ge 1$ on $[1, 10]$, and
  $\mathrm{Supp}(w_2) \subseteq \mathbb{R}_{>0}$, the pinned `arXiv:2304.08674v2` manuscript
  (`main.tex`, Section 4) already states the sharp Sobolev bound
  $\lVert \nu^\star \rVert_{k,\infty} \ll_k R^{2 k}$ and uses the cuspidal scale parameter
  $R = X^{\delta/(300 k)}$. An earlier revision (`arXiv:2304.08674v1`) had stated
  $\lVert \nu^\star \rVert_{k,\infty} \ll_k 1$ uniformly in $R \ge 2$ and used
  $R = X^{\delta/(30 k)}$.
* **Mathematical reason for $R^{2 k}$ growth**: The outer factor $w_0(F_0(\mathbf{y}))$ is not
  rescaled by $r$. Since $w_0 \in C^\infty_c(\mathbb{R})$ has $w_0 \ge 1$ on $[-2, 2]$, there
  exists $t_0 > 2$ with $w_0'(t_0) \ne 0$. Near points $\mathbf{y} = (y_0, y_1, y_2)$ with
  $F_0(\mathbf{y}) = t_0$ and $|y_l|, |y_i + y_j| \asymp R$, differentiating $w_0 \circ F_0$
  produces $\partial_{y_0}(w_0 \circ F_0)(\mathbf{y}) = 3 y_0^2 w_0'(t_0) \asymp R^2$, whereas the
  scale integral factor has size $\asymp 1$ and $O(1)$ derivatives. Consequently,
  $\lVert \nu^\star \rVert_{k,\infty}$ grows like $R^{2 k}$ rather than staying $O_k(1)$ uniformly
  in $R \ge 2$ for every $k \ge 1$.
* **Formalized bounds and `v1` counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2304_08674.exists_sobolevSupNorm_cuspidalWeight_le`
    (`Papers/arxiv_2304_08674/CuspidalWeights.lean`): proves the sharp `v2` bound
    $\lVert \nu^\star \rVert_{k,\infty} \ll_k R^{2 k}$ for all integers $k \ge 0$ and reals
    $R \ge 2$.
  - `Papers.arxiv_2304_08674.exists_cuspidalWeight_sobolevSupNorm_one_ge_mul_sq`
    (`Papers/arxiv_2304_08674/CuspidalWeights.lean`): for any $(w_0, w_2)$ satisfying the Section 4
    standing hypotheses, there exist $c > 0$ and $R_0 \ge 2$ such that
    $\lVert \nu^\star \rVert_{1,\infty} \ge c R^2$ for all $R \ge R_0$.
  - `Papers.arxiv_2304_08674.not_uniform_sobolevSupNorm_one_cuspidalWeight` and
    `Papers.arxiv_2304_08674.not_uniform_sobolevSupNorm_one_stdCuspidalWeight`
    (`Papers/arxiv_2304_08674/CuspidalWeights.lean`): machine-checked refutations of the earlier
    `v1` uniform bound $\exists C, \forall R \ge 2, \lVert \nu^\star \rVert_{1,\infty} \le C$
    (in general and on the concrete admissible cutoff pair `(stdCuspidalW0, stdCuspidalW2)`).
* **Parameter choice in quantitative proofs**:
  - In `Papers/arxiv_2304_08674/IntegerDensityResults.lean` and
    `Papers/arxiv_2304_08674/MainResults.lean`, the quantitative proofs use the compatible scale
    choice $R = X^{\delta' / (100 k')}$ (with $k' = \max(k, 5000)$ and
    $\delta' \le \min(\delta, 1/(16 j))$), which yields
    $\lVert \nu^\star \rVert_{k',\infty}^2 B(\nu^\star)^{k'} \ll_{k'} R^{5 k'} = X^{\delta'/20} \ll X^{\delta'/11}$,
    establishing `Theorem 1.1` Part 2, `Theorem 1.2`, and `Remark 1.3` H2--H3. For `Theorem 1.1`
    Part 1 and `Remark 1.3` H1, $R \ge 2$ is held fixed while $X \to \infty$, so $R$-dependence is
    absorbed into the $K^{-1/2} = o(1)$ remainder term.

## Source & Attribution

* **Title**: *Prime Hasse principles via Diophantine second moments*
* **Author / Creator / Attribution Party**: Victor Y. Wang
* **Copyright Notice**: Copyright © 2023 Victor Y. Wang (retained by the author under CC BY 4.0)
* **Source Identifiers**: `arXiv:2304.08674` (`arXiv:2304.08674v2`),
  [https://arxiv.org/abs/2304.08674](https://arxiv.org/abs/2304.08674); published in *J. Assoc. Math. Res.* 3
  (2025), no. 1, 1--26, DOI
  [https://doi.org/10.56994/JAMR.003.001.001](https://doi.org/10.56994/JAMR.003.001.001)
* **License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Warranty Disclaimer**: Provided as-is without warranties of any kind (see CC BY 4.0 Section 5 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Adaptation & Non-Endorsement**: Adapted (AI-generated Lean 4 formalization and documentation)
  from the `arXiv:2304.08674v2` LaTeX source (`main.tex`), including formalization of all
  mathematical statements and proofs in Lean 4 and the Section 4 notes in `## Formalization Notes`.
  No endorsement by the original author is implied.
