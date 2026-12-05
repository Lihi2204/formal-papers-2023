# Formalization of *Counting subtrees of the branching process tree by the number of leaves* (`arXiv:2305.03690`)

Formalization in Lean 4 (`v4.36.0`, `module` system) of Boris Pittel, *Counting subtrees of the
branching process tree by the number of leaves* (`arXiv:2305.03690v1`, 2023-05-05), verified
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry` placeholders.

**Important scope notice (refuted literal claims and sharp repairs)**: Every sound definition,
upstream identity, and **Theorem 1.1** (critical binary trees) of the paper is
proved faithfully under standard Lean axioms. However, when the unary offspring probability $p_1 > 0$,
an omitted $(1 - p_1)^{-1}$ geometric-chain factor in Section 2 (`f(t, t)`, Eq. (2.3), Lemma 2.1)
causes the paper's literal statements of Eq. (4.10) and **Theorem 1.2(i)–(ii)** (claiming a limiting
deficit $p_1$ and non-tightness for $p_1 > 0$) to be **false as stated**. Those
literal false claims are disproved by compiling counterexamples under standard Lean axioms in
[`Counterexamples.lean`](Papers/arxiv_2305_03690/Counterexamples.lean) and omitted as conditional statements,
while their sharp $(1 - p_1)$-free repaired versions (convergence to $\mathbb{P}(L = t)$, full
tightness even for $p_1 > 0$, and $O(\ell^{-1/4}\log\ell)$ tail decay) are proved in
[`GeneralSubtreeTheorem.lean`](Papers/arxiv_2305_03690/GeneralSubtreeTheorem.lean). See `## Refuted Key Results` and
`## Formalization Notes` below.

## Source & Attribution

- **Title**: *Counting subtrees of the branching process tree by the number of leaves*
- **Author(s)**: Boris Pittel
- **Copyright**: Copyright © 2023 Boris Pittel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.03690 (`arXiv:2305.03690v1`); arXiv math.PR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Refuted Key Results

Under all standing and Section 4 hypotheses (critical finite-variance offspring law, exponential
tail `HasExpTail`, aperiodicity `IsAperiodicBranching`, $p_0 > 0$, $p_1 > 0$, $\sigma^2 > 0$, and
$0 < \mathbb{P}(L = \ell)$ for every $\ell \ge 1$), the following literal claims in
`arXiv:2305.03690v1` are refuted in Lean under standard Lean axioms:

- **Eq. (4.10) (`main.tex:339`, `arXiv:2305.03690v1`)**: literal $(1 - p_1)$-prefactored approximation $\mathbb{P}(\mathcal{L} = t \mid L = \ell) = (1 - p_1)\frac{(\ell - t + 1)\mathbb{P}(L = \ell - t + 1)\mathbb{P}(L = t)}{\ell \mathbb{P}(L = \ell)} + O(\ell^{-1/4} t^{-1})$ disproved by `Papers.arxiv_2305_03690.refuted_eq_14_counterexample` (repaired $(1 - p_1)$-free form proved in `Papers.arxiv_2305_03690.exists_bound_condSubtreeLeafProb_sub_explicit`).
- **Theorem 1.2(i) (`main.tex:135–140`, `arXiv:2305.03690v1`)**: literal limit $\lim_{\ell \to \infty} \mathbb{P}(\mathcal{L} = t \mid L = \ell) = (1 - p_1)\mathbb{P}(L = t)$ and non-tightness conclusion when $p_1 > 0$ disproved by `Papers.arxiv_2305_03690.refuted_theorem2_part1_counterexample` (repaired limit $\mathbb{P}(L = t)$ and tightness proved in `Papers.arxiv_2305_03690.theorem2_part1`, `theorem2_part1_aperiodic`, `theorem2_part1_tight`, and `theorem2_part1_tight_aperiodic`).
- **Theorem 1.2(ii) (`main.tex:140–145`, `arXiv:2305.03690v1`)**: literal tail formula $\mathbb{P}(\mathcal{L} > \ell^{1/2}/\log^2 \ell \mid L = \ell) = p_1 + O(\ell^{-1/4}\log\ell)$ and conclusion that the tail probability stays bounded away from zero as $\ell \to \infty$ disproved by `Papers.arxiv_2305_03690.refuted_theorem2_part2_counterexample` (repaired $O(\ell^{-1/4}\log\ell)$ bound proved in `Papers.arxiv_2305_03690.theorem2_part2` and `theorem2_part2_aperiodic`).
  - **Downstream results not formalized (depend on refuted Eq. (4.10) and refuted literal $p_1$-deficit claims)**: the literal $p_1$-deficit limit and non-tightness claims (`main.tex:135–140`, `341–346`) and the literal $p_1 + O(\ell^{-1/4}\log\ell)$ asymptotic and positive lower bound (`main.tex:140–145`, `348–365`) are omitted as conditional statements because they are disproved when $p_1 > 0$; their mathematically sound $(1 - p_1)$-free counterparts are proved in [`GeneralSubtreeTheorem.lean`](Papers/arxiv_2305_03690/GeneralSubtreeTheorem.lean).
- **Eq. (1.2) (`main.tex:114`, `arXiv:2305.03690v1`)**: literal $(2\ell - 1)!!$ expression with $\gamma = (p_0 / (2\pi\sigma^2))^{1/2}$ disproved by `Papers.arxiv_2305_03690.refuted_eq_1_05_counterexample` (which also verifies the corrected $(2\ell - 3)!!$ / $(2p_0/\sigma^2)^{1/2}$ formula), and failure of $\gamma\ell^{-3/2} + O(\ell^{-2})$ without aperiodicity disproved by `Papers.arxiv_2305_03690.refuted_eq_1_05_periodic_counterexample` (leading $\ell^{-3/2}$ limits proved in `Papers.arxiv_2305_03690.eq_1_05_tendsto` and `eq_1_05_tendsto_aperiodic`; the formalization proves the leading $\ell^{-3/2}$ asymptotics rather than an $O(\ell^{-2})$ remainder).
- **Section 2 (`f(t, t)`, Eq. (2.3), Lemma 2.1, `main.tex:164,192,197`, `arXiv:2305.03690v1`)**: literal $f(t, t) = \mathbb{P}(L = t)$ and $(1 - p_1)$-prefactored Eq. (2.3) and Lemma 2.1 disproved by `Papers.arxiv_2305_03690.refuted_section2_counterexample` (repaired formulas proved in `Papers.arxiv_2305_03690.jointSubtreeLeafExp_self`, `hasSum_jointSubtreeLeafExp_pow`, `lemma1_condExp_subtreeLeafCount`, and `lemma1_condExp_subtreeLeafCount_coeff`).
- **Section 4 (`g(y, 1) = p₀ y`, `main.tex:235`, `arXiv:2305.03690v1`)**: literal identity $g(y, 1) = p_0 y$ disproved for all nonzero $\|y\| \le 1$ by `Papers.arxiv_2305_03690.refuted_section4_g_one_counterexample` (exact formula $g(y, 1) = p_0 y / (1 - p_1 y)$ proved in `Papers.arxiv_2305_03690.treeVertexLeafGenFun_one`).

---

## Formalization Notes

All counterexamples and literal refutations below are proved in
[`Counterexamples.lean`](Papers/arxiv_2305_03690/Counterexamples.lean) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on genuine `Measure ℕ` Galton–Watson offspring distributions,
referencing compiled lines of `main.tex` (`arXiv:2305.03690v1`).

1. **Literal Eq. (4.10) (`main.tex:339`, `arXiv:2305.03690v1`)**:
   - *Compiled source statement*: `main.tex:339` states
     $$\mathbb{P}(\mathcal{L} = t \mid L = \ell) = (1 - p_1)\frac{(\ell - t + 1)\mathbb{P}(L = \ell - t + 1)\mathbb{P}(L = t)}{\ell \mathbb{P}(L = \ell)} + O(\ell^{-1/4} t^{-1})$$
     uniformly for $1 \le t \le \ell$.
   - *Discrepancy*: The $(1 - p_1)$ prefactor originates from omitting the $(1 - p_1)^{-1}$ geometric
     chain weight in $f(t, t)$ and Lemma 2.1 (Note 5 below) and cancels in the ratio: the actual leading
     term is $\frac{(\ell - t + 1)\mathbb{P}(L = \ell - t + 1)\mathbb{P}(L = t)}{\ell \mathbb{P}(L = \ell)}$
     without $(1 - p_1)$.
   - *Counterexample (`p₁ > 0`)*: `Papers.arxiv_2305_03690.refuted_eq_14_counterexample` uses
     $\mu = \frac{1}{4}\delta_0 + \frac{1}{2}\delta_1 + \frac{1}{4}\delta_2$ (critical, finite
     variance $\sigma^2 = 1/2 > 0$, exponential tails, aperiodic, $p_0 = 1/4 > 0$, $p_1 = 1/2 > 0$,
     and $\mathbb{P}(L = \ell) > 0$ for all $\ell \ge 1$) to prove that at $t = 1$ the approximation
     error stays bounded away from zero, contradicting $O(\ell^{-1/4} t^{-1})$.
   - *Repaired formalization*: `Papers.arxiv_2305_03690.exists_bound_condSubtreeLeafProb_sub_explicit`
     proves the sharp $(1 - p_1)$-free bound for all critical finite-variance offspring laws with
     $p_0 > 0$.

2. **Literal Theorem 1.2(i) (`main.tex:135–140`, `341–346`, `arXiv:2305.03690v1`)**:
   - *Compiled source statement*: `main.tex:135–140` asserts
     $$\lim_{\ell \to \infty} \mathbb{P}(\mathcal{L} = t \mid L = \ell) = (1 - p_1)\mathbb{P}(L = t)$$
     for every fixed $t \ge 1$, and concludes non-tightness of
     $\{\mathbb{P}(\mathcal{L} = t \mid L = \ell)\}_{1 \le t \le \ell}$ when $p_1 > 0$.
   - *Discrepancy*: Without the spurious $(1 - p_1)$ factor in Eq. (4.10), there is no limiting
     deficit $p_1$: whenever $p_1 < 1$ and $p_0 > 0$ with finite variance, the conditional
     distribution converges along the support progression $\ell = d q + 1$ (and for all $\ell$ under
     aperiodicity) to $\mathbb{P}(L = t)$, and the family $\{\mathbb{P}(\mathcal{L} = \cdot \mid L = \ell)\}$
     is tight even when $p_1 > 0$.
   - *Counterexample (`p₁ > 0`)*: `Papers.arxiv_2305_03690.refuted_theorem2_part1_counterexample`
     proves on $\mu = \frac{1}{4}\delta_0 + \frac{1}{2}\delta_1 + \frac{1}{4}\delta_2$ under all
     standing and Section 4 hypotheses that $\mathbb{P}(\mathcal{L} = t \mid L = \ell)$ does not
     converge to $(1 - p_1)\mathbb{P}(L = t)$ for any $t \ge 1$, while the conditional distributions
     remain tight across all $\ell \ge 1$.
   - *Repaired formalization*: `Papers.arxiv_2305_03690.theorem2_part1`,
     `Papers.arxiv_2305_03690.theorem2_part1_aperiodic`,
     `Papers.arxiv_2305_03690.theorem2_part1_tight`, and
     `Papers.arxiv_2305_03690.theorem2_part1_tight_aperiodic`.

3. **Literal Theorem 1.2(ii) (`main.tex:140–145`, `348–365`, `arXiv:2305.03690v1`)**:
   - *Compiled source statement*: `main.tex:140–145` asserts
     $$\mathbb{P}\!\left(\mathcal{L} > \frac{\ell^{1/2}}{\log^2 \ell} \,\middle|\, L = \ell\right) = p_1 + O(\ell^{-1/4}\log \ell),$$
     concluding that the conditional probability stays bounded away from zero as $\ell \to \infty$
     when $p_1 > 0$.
   - *Discrepancy*: Without the $(1 - p_1)$ prefactor, the sum over $t \le \tau$ contributes
     $1 - O(\ell^{-1/4}\log\ell)$ rather than $1 - p_1 + O(\ell^{-1/4}\log\ell)$, so the upper tail
     converges to $0$ at rate $O(\ell^{-1/4}\log\ell)$ regardless of whether $p_1 > 0$.
   - *Counterexample (`p₁ > 0`)*: `Papers.arxiv_2305_03690.refuted_theorem2_part2_counterexample`
     proves on $\mu = \frac{1}{4}\delta_0 + \frac{1}{2}\delta_1 + \frac{1}{4}\delta_2$ under all
     standing and Section 4 hypotheses (in both `condSubtreeLeafTailProb` and direct indicator-sum
     form) that the tail probability converges to $0$, is not bounded away from zero, and violates
     $p_1 + O(\ell^{-1/4}\log\ell)$.
   - *Repaired formalization*: `Papers.arxiv_2305_03690.theorem2_part2` and
     `Papers.arxiv_2305_03690.theorem2_part2_aperiodic`.

4. **Eq. (1.2) (`main.tex:112–117`, `arXiv:2305.03690v1`)**:
   - *Compiled source statement*: `main.tex:114` states, assuming only finite variance $\sigma^2$ and
     $p_1 < 1$,
     $$\mathbb{P}(L = \ell) = \frac{\gamma (2\ell - 1)!!}{2^\ell \ell!} + O(\ell^{-2}) = \frac{\gamma}{\ell^{3/2}} + O(\ell^{-2}), \quad \gamma := \left(\frac{p_0}{2\pi\sigma^2}\right)^{1/2}.$$
   - *Discrepancies*:
     1. *Double-factorial index and constant*: Because $(2\ell - 1)!! / (2^\ell \ell!) \sim (\pi \ell)^{-1/2}$
        whereas $(2\ell - 3)!! / (2^\ell \ell!) \sim (4\pi)^{-1/2} \ell^{-3/2}$, the left-hand formula
        with $(2\ell - 1)!!$ has order $\Theta(\ell^{-1/2})$ rather than $\Theta(\ell^{-3/2})$; the
        corrected double-factorial expression uses $(2\ell - 3)!!$ with coefficient
        $\sqrt{2 p_0 / \sigma^2}$ (matching `main.tex:304`). Disproved even under `HasExpTail` and
        `IsAperiodicBranching` on $\mu = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_2$ in
        `Papers.arxiv_2305_03690.refuted_eq_1_05_counterexample` (which also verifies the exact
        $(2\ell - 3)!!$ formula).
     2. *Omitted lattice-period / aperiodicity hypothesis*: When the shifted support
        $\{j - 1 : j \ge 2, p_j > 0\}$ has lattice period $d > 1$, $\mathbb{P}(L = \ell) = 0$
        whenever $d \nmid (\ell - 1)$, so $\gamma \ell^{-3/2} + O(\ell^{-2})$ fails along
        non-lattice residue classes. Disproved on $\mu = \frac{2}{3}\delta_0 + \frac{1}{3}\delta_3$
        ($d = 2$) in `Papers.arxiv_2305_03690.refuted_eq_1_05_periodic_counterexample`.
   - *Repaired formalization*: `Papers.arxiv_2305_03690.eq_1_05_tendsto` proves
     $\ell^{3/2} \mathbb{P}(L = \ell) \to d \sqrt{p_0 / (2\pi\sigma^2)}$ along $\ell = d q + 1$,
     `Papers.arxiv_2305_03690.eq_1_05_tendsto_aperiodic` establishes the full limit under
     `IsAperiodicBranching`, and `Papers.arxiv_2305_03690.exists_leafProb_bounds` establishes
     two-sided $O(\ell^{-3/2})$ bounds (the formalization establishes the leading $\ell^{-3/2}$
     asymptotics rather than an $O(\ell^{-2})$ second-order remainder).

5. **Section 2 Unary Root-Chain Factor (`main.tex:164, 192, 197–198`, `arXiv:2305.03690v1`)**:
   - *Compiled source statements*: `main.tex:164` writes $f(t, t) = \mathbb{P}(L = t)$ for
     $f(\ell, t) = \mathbb{E}[X(t)\mathbf{1}_{\{L = \ell\}}]$; Eq. (2.3) (`main.tex:192`) writes
     $\sum_{\ell \ge t} y^\ell f(\ell, t) = \frac{1 - p_1}{p_0} y^t f'(y)\mathbb{P}(L = t)$; and
     **Lemma 2.1** (`main.tex:197–198`) writes
     $\mathbb{E}[X(t) \mid L = \ell] = \frac{1 - p_1}{p_0}\frac{(\ell - t + 1)\mathbb{P}(L = \ell - t + 1)\mathbb{P}(L = t)}{\mathbb{P}(L = \ell)}$.
   - *Discrepancy*: When the root has $1$ child (probability $p_1$), its unique child subtree also
     has $t$ leaves, giving $f(t, t) = \mathbb{P}(L = t) + p_1 f(t, t)$ and hence
     $f(t, t) = \mathbb{P}(L = t) / (1 - p_1)$, which cancels the $(1 - p_1)$ prefactor in
     Eq. (2.3) and Lemma 2.1, leaving prefactor $p_0^{-1}$.
   - *Counterexample (`p₁ > 0`)*: `Papers.arxiv_2305_03690.refuted_section2_counterexample` refutes
     all three formulas on $\mu = \frac{1}{4}\delta_0 + \frac{1}{2}\delta_1 + \frac{1}{4}\delta_2$.
   - *Repaired formalization*: `Papers.arxiv_2305_03690.jointSubtreeLeafExp_self`,
     `Papers.arxiv_2305_03690.hasSum_jointSubtreeLeafExp_pow`,
     `Papers.arxiv_2305_03690.lemma1_condExp_subtreeLeafCount`, and
     `Papers.arxiv_2305_03690.lemma1_condExp_subtreeLeafCount_coeff`.

6. **Section 4 Single-Leaf Vertex Generating Function `g(y, 1)` (`main.tex:235`, `arXiv:2305.03690v1`)**:
   - *Compiled source statement*: `main.tex:235` defines
     $g(y, \ell) = \mathbb{E}[y^V \mathbf{1}_{\{L = \ell\}}]$ ($\ell \ge 1$) and writes $g(y, 1) = p_0 y$.
   - *Discrepancy*: Trees with $L = 1$ leaf consist of $V - 1$ unary vertices followed by a leaf, so
     $g(y, 1) = \sum_{V \ge 1} p_1^{V - 1} p_0 y^V = \frac{p_0 y}{1 - p_1 y}$ for $\|y\| \le 1$
     (Eqs. (4.1)–(4.4) remain valid because the $j = 1$ summand in Eq. (4.1)
     supplies $p_1 y G(y, x)$).
   - *Counterexample (`p₁ > 0`)*: `Papers.arxiv_2305_03690.refuted_section4_g_one_counterexample`
     proves $g(y, 1) \ne p_0 y$ for all nonzero $y \in \mathbb{C}$ with $\|y\| \le 1$.
   - *Repaired formalization*: `Papers.arxiv_2305_03690.treeVertexLeafGenFun_one`.

7. **Notation Note: Reuse of $\gamma$ in Section 4 (`main.tex:114, 282, 302–315`, `arXiv:2305.03690v1`)**:
   - Section 1 (`main.tex:114`) defines $\gamma := (p_0 / (2\pi\sigma^2))^{1/2}$, whereas Section 4
     (`main.tex:282`) reuses $\gamma := (2p_0)^{1/2} \sigma^{-1} = 2\sqrt{\pi}\gamma_{\mathrm{sec1}}$,
     and Eqs. (4.6)–(4.8) (`main.tex:302–315`) use Section 4's $\gamma$. Our formalization
     writes the explicit constants directly in [`AsymptoticMoments.lean`](Papers/arxiv_2305_03690/AsymptoticMoments.lean)
     and [`GeneralSubtreeTheorem.lean`](Papers/arxiv_2305_03690/GeneralSubtreeTheorem.lean), avoiding any symbol collision.

---

## Module Map and Main Declarations

All declarations live in `namespace Papers.arxiv_2305_03690`, re-exported from the root module
[`Papers.arxiv_2305_03690`](Papers/arxiv_2305_03690/).

| Module | Contents & Key Declarations | Source Correspondence |
| :--- | :--- | :--- |
| [`TreeModel.lean`](Papers/arxiv_2305_03690/TreeModel.lean) | Finite rooted ordered trees `OrderedTree`, unary-suppression `OrderedTree.skeleton`, `OrderedTree.vertexCount_binary_eq`, `terminalTreeLaw`, `integral_terminalTreeLaw_branch`, `leafProb`, `condSubtreeLeafProb`, `exists_critical_finite_variance_offspring_witness` | §1 (`main.tex:90–107`) |
| [`InverseBranch.lean`](Papers/arxiv_2305_03690/InverseBranch.lean) | `invBranchFn`, `slitDisk`, `slitSqrt`, `IsAperiodicBranching`, `deriv_invBranchFn_one`, `iteratedDeriv_two_invBranchFn_one`, `injOn_invBranchFn_closedBall` | §4 (`main.tex:279–285`) |
| [`FourierWalkBounds.lean`](Papers/arxiv_2305_03690/FourierWalkBounds.lean) | `walkCharFun`, `walkVariance`, `walkPeriod`, Fourier inversion, `tendsto_sqrt_mul_convolutionPower_diag`, `exists_bounds_convolutionPower_diag`, `exists_diff_bound_convolutionPower_diag`, `exists_uniform_ratio_bound_convolutionPower` | §1 & §4 (Eq. (1.2), Eqs. (4.6)–(4.10)) |
| [`AnalyticExtension.lean`](Papers/arxiv_2305_03690/AnalyticExtension.lean) | Local quadratic normal form `exists_normalForm_disk` (`g(w)² = γ²(1 - invBranchFn μ w)`) and global analytic inverse `GInv` | §4 (Eq. (4.5), `main.tex:279–284`) |
| [`SlitDiskExtension.lean`](Papers/arxiv_2305_03690/SlitDiskExtension.lean) | Slit-disk analytic continuation and Puiseux expansion `eq_9_slitDiskExtension`, upper cut limit `tendsto_slitSqrt_above_cut` | §4 (Eq. (4.5), `main.tex:279–285`) |
| [`GeneratingIdentities.lean`](Papers/arxiv_2305_03690/GeneratingIdentities.lean) | `leafSeries`, `leafProb_branch_eq`, `leafSeries_eq`, `complexLeafGenFun`, `complexLeafGenFun_eq`, `eq_1_1_first`, `deriv_complexLeafGenFun_zero`, `eq_1_1_second` | §1–§2 (Eq. (1.1), Eq. (2.1), `main.tex:109–111,157–162`) |
| [`SubtreeGenerating.lean`](Papers/arxiv_2305_03690/SubtreeGenerating.lean) | `jointSubtreeLeafExp`, `jointSubtreeLeafExp_eq_sum`, repaired `jointSubtreeLeafExp_self`, `hasSum_jointSubtreeLeafExp_pow`, `lemma1_condExp_subtreeLeafCount[_coeff]` | §2 (Eq. (2.2), Eq. (2.3), Lemma 2.1, `main.tex:164–201`) |
| [`BinaryTreeTheorem.lean`](Papers/arxiv_2305_03690/BinaryTreeTheorem.lean) | `binaryCriticalOffspring`, `binary_leafProb_eq`, `theorem1_part1`, `theorem1_mul_leaf_eq`, `theorem1_part2_uniform_ratio`, `theorem1_part2_littleo`, `theorem1_part2_tendsto_fixed`, `theorem1_part2_tight`, `binaryCondExpSubtreeLeaves_eq`, `theorem1_part2_condExp_asymptotic` | §1 & §3 (Theorem 1.1, `main.tex:119–131,202–223`) |
| [`LagrangeWalkBridge.lean`](Papers/arxiv_2305_03690/LagrangeWalkBridge.lean) | `reducedOffspringMeasure`, `leafProb_reducedOffspringMeasure`, `auxWalkMeasure`, `leafSeries_eq_lagrangeSeries`, `leafProb_eq_div_convolutionPower`, `eq_8_first`, `exp_vertexCount_inter_leafCount_eq` | §1 Note (`main.tex:146–151`) & §4 (Eq. (4.4), `main.tex:274`) |
| [`BivariateGenFun.lean`](Papers/arxiv_2305_03690/BivariateGenFun.lean) | `treeVertexLeafGenFun`, `bivariateVertexLeafGenFun`, repaired `treeVertexLeafGenFun_one`, `bivariateVertexLeafGenFun_eq`, `exists_analytic_disk_bivariateVertexLeafGenFun`, `deriv_bivariateVertexLeafGenFun_one_eq`, `iteratedDeriv_two_bivariateVertexLeafGenFun_one_eq`, Eq. (4.4) series bridges | §4 (Eqs. (4.1)–(4.4), `main.tex:235–278`) |
| [`AsymptoticMoments.lean`](Papers/arxiv_2305_03690/AsymptoticMoments.lean) | `walkPeriod_auxWalkMeasure_eq_one`, `eq_1_05_tendsto[_aperiodic]`, `exists_leafProb_bounds`, `exists_leafProb_tail_bound`, `exists_shift_bound_convolutionPower`, `exists_bound_exp_vertexCount_sub`, `exists_bound_condExp_vertexCount_sub`, `tendsto_condExp_vertexCount_div` | §1 (Eq. (1.2)) & §4 (Eqs. (4.6)–(4.7), `main.tex:301–308`) |
| [`SecondMoment.lean`](Papers/arxiv_2305_03690/SecondMoment.lean) | `eq_8_second`, `exp_vertexCount_mul_sub_one_inter_leafCount_eq` | §4 (Eq. (4.4), `main.tex:275–276,314`) |
| [`SubtreeSecondMoment.lean`](Papers/arxiv_2305_03690/SubtreeSecondMoment.lean) | `exp_subtreeLeafCount_mul_sub_one_inter_leafCount_eq`, `exists_bound_condExp_subtreeLeafCount_div_vertexCount_sq` | §4 (`main.tex:324–336`) |
| [`GeneralSubtreeTheorem.lean`](Papers/arxiv_2305_03690/GeneralSubtreeTheorem.lean) | `exists_bound_condExp_vertexCount_sq_sub`, `exists_bound_condVar_vertexCount`, `exists_bound_condSubtreeLeafProb_sub_ratio`, repaired `exists_bound_condSubtreeLeafProb_sub_explicit`, repaired `theorem2_part1[_aperiodic]`, `theorem2_part1_tight[_aperiodic]`, `condSubtreeLeafTailProb`, repaired `theorem2_part2[_aperiodic]` | §1 & §4 (Eqs. (4.8)–(4.10), Theorem 1.2, `main.tex:135–145,309–365`) |
| [`Counterexamples.lean`](Papers/arxiv_2305_03690/Counterexamples.lean) | `nonvacuity_general_offspring_hypotheses`, `refuted_eq_1_05_counterexample`, `refuted_eq_1_05_periodic_counterexample`, `refuted_section2_counterexample`, `refuted_section4_g_one_counterexample`, `refuted_eq_14_counterexample`, `refuted_theorem2_part1_counterexample`, `refuted_theorem2_part2_counterexample` | §1, §2, §4 (`main.tex:114,135–145,164,192,197,235,339`) |

## Joint Non-Vacuity

`Papers.arxiv_2305_03690.nonvacuity_general_offspring_hypotheses` constructs the concrete critical
law $\mu = \frac{1}{4}\delta_0 + \frac{1}{2}\delta_1 + \frac{1}{4}\delta_2$ and proves that
criticality, finite second moment ($\sigma^2 = 1/2 > 0$), exponential upper tails, aperiodicity,
$p_0 = 1/4 > 0$, $p_1 = 1/2 > 0$, and $0 < \mathbb{P}(L = \ell)$ for every $\ell \ge 1$ hold
simultaneously.
