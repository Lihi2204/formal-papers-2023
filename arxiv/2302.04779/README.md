# Quantitative Estimates of Convergence in Nonlinear Operator Extensions of Korovkin's Theorems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Sorin G. Gal and Constantin P. Niculescu
- **Source**: `arXiv:2302.04779v1` (*Bollettino dell'Unione Matematica Italiana*, 2023, DOI `10.1007/s40574-023-00397-1`)
- **Modules**: [`Papers/arxiv_2302_04779/`](Papers/arxiv_2302_04779/)

## Source & Attribution

- **Title**: *Quantitative estimates of convergence in nonlinear operator extensions of Korovkin's theorems*
- **Author(s)**: Sorin G. Gal, Constantin P. Niculescu
- **Copyright**: Copyright © 2023 Sorin G. Gal, Constantin P. Niculescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.04779 (`arXiv:2302.04779v1`); DOI: https://doi.org/10.1007/s40574-023-00397-1; Boll. delle Unione Mat. Ital., 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes every numbered theorem, lemma, remark, corollary, and example of
`arXiv:2302.04779v1` across Sections 1–4 inside `namespace Papers.arxiv_2302_04779` on canonical
`Mathlib` and `PaperLib` carriers (`BanachLattice.*`, `Subadditive.*`, `Metric.modulusOfContinuity`,
`bernstein`, `bernsteinApproximation`), with zero `sorry`s.

- **Section 1 (Introduction)**: Weakly nonlinear operators (sublinearity `(SL)` and translatability
  `(TR)`), unitality, strong translatability `(TR*)` (together with its equivalence to `(TR)` on
  real vector spaces), comonotonicity and comonotonic additivity `(CA)` on abstract real-valued
  function spaces (`[FunLike E X ℝ]` as well as `(X → ℝ) → F`), monotonicity `(M)`, the
  Yosida–Kakutani Cesàro-supremum truncations $YK_n$ and untruncated operator $YK$ (together with
  a concrete $L^p(\mu)$ counterexample for the unguarded $C > 1$ remark on `main.tex` lines
  154–166), and the qualitative nonlinear Korovkin theorem (Theorem 1) on arbitrary compact
  subsets $K \subseteq \mathbb{R}_+^N$. (The passing remark on spherical/toric trigonometric
  variants left as an exercise to the reader in `main.tex` lines 216–221 is not a stated theorem.)
- **Section 2 (Background on weakly nonlinear operators)**: Positivity of monotone positively
  homogeneous operators (Eq. (2.1)), equivalence of monotonicity and positivity for linear
  operators, infimum and closed-unit-ball supremum operator-norm characterizations
  (`sublinear_opNorm_eq_sInf_pos_bound`, `sublinear_opNorm_eq_sSup_unitBall`,
  `sublinear_sInf_pos_bound_eq_sSup_unitBall`), $2\|T\|$-Lipschitz continuity of continuous sublinear
  operators, a discontinuous sublinear operator witness, and Krein's automatic boundedness and
  $\|T\|$-Lipschitz continuity theorem (Lemma 1) for sublinear monotone operators on
  Banach lattices.
- **Section 3 (The main results)**: Modulus-of-continuity calculus and Shisha–Mond quadratic bound
  (Lemma 2), the quantitative nonlinear Korovkin estimate (Theorem 2, including Eqs. (3.1)–(3.4)
  and the unital $2\omega(f, \mu_n)$ specialization), the algebraic decomposition relating
  Theorem 2 to Theorem 1 (Remark 1), and the univariate specialization on $C([0, 1], \mathbb{R})$
  (Corollary 1).
- **Section 4 (Applications)**: Bernstein polynomial moment identities (Eqs. (4.1)–(4.3)),
  quantitative $2\omega\bigl(f, \frac{1}{2\sqrt{n}}\bigr)$ convergence for pairwise-maximum
  Bernstein-type operators (Example 1), quantitative $2\omega\bigl(f, \frac{2}{\sqrt{n}}\bigr)$
  convergence for subinterval-supremum Bernstein-type operators (Example 2), a two-dimensional
  nonlinear benchmark on $[0, 1]^2 \subset \mathbb{R}_+^2$ jointly instantiating Theorems 1 and 2,
  and a non-unital nonlinear witness (`M = 1/2 ≠ 1`, `T_n(1) ≠ A(1)`) instantiating Corollary 1.

Routine domain hypotheses implicit in standard mathematical notation are stated explicitly where
needed: Banach-lattice / normed Riesz-space structure (`HasSolidNorm`) in Section 2 where lattice
moduli $|T(f) - T(g)| \le T(|f - g|)$ are used; `[Nonempty X]` in Theorem 2 where
$M = \bigl(\inf_{x \in X} A(1)(x)\bigr)^{-1}$ is formed; and $1 \le n$ in Section 4 where $1/n$ and
$1/\sqrt{n}$ appear. For the convexity requirement `Convex ℝ K` in Lemma 2 and Theorem 2 (with
counterexamples on a path-connected compact subset of $\mathbb{R}_+^2$) and the $L^p(\mu)$
unboundedness counterexample for the untruncated Yosida–Kakutani remark in Section 1, see
[Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper section / item (`arXiv:2302.04779v1`) | Module | Principal Lean declarations (`Papers.arxiv_2302_04779.*`) |
| :--- | :--- | :--- |
| Section 1 (`(SL)`, `(TR)`, `(TR*)`, `(CA)`, `(M)`) and Section 2 (Eq. (2.1), norm duality, $2\|T\|$-Lipschitz, Lemma 1) | [`WeaklyNonlinear.lean`](Papers/arxiv_2302_04779/WeaklyNonlinear.lean) | `IsTranslatable`, `IsWeaklyNonlinear`, `IsUnital`, `IsStronglyTranslatable`, `AreComonotone`, `IsComonotonicAdditive`, `endpointMaxFunctional`, `linearMap_monotone_iff_apply_nonneg`, `sublinear_opNorm_eq_sInf_pos_bound`, `sublinear_opNorm_eq_sSup_closedBall`, `sublinear_opNorm_eq_sSup_unitBall`, `sublinear_sInf_pos_bound_eq_sSup_unitBall`, `sublinear_norm_sub_le_two_mul_opNorm`, `exists_discontinuous_sublinearMap`, `krein_abs_sub_le`, `krein_norm_sub_le`, `krein_lipschitzWith`, `krein_opNorm_le_of_lipschitz` |
| Section 1, Yosida–Kakutani operators $YK_n$ and $YK$ + $L^p(\mu)$ counterexample | [`YosidaKakutani.lean`](Papers/arxiv_2302_04779/YosidaKakutani.lean) | `yosidaKakutaniCesaro`, `yosidaKakutaniTrunc`, `isWeaklyNonlinear_yosidaKakutaniTrunc`, `yosidaKakutaniOp`, `isWeaklyNonlinear_yosidaKakutaniOp`, `iSup_yosidaKakutaniTrunc_eq_yosidaKakutaniOp`, `exists_nonlinear_yosidaKakutaniOp`, `geometricProbMeasure`, `shiftOp`, `expGrowthFun`, `not_exists_ae_upperBound_yosidaKakutaniCesaro_expGrowthFun`, `not_bddAbove_yosidaKakutaniCesaro_lp` |
| Section 3, Lemma 2 and Theorem 2 (Eqs. (3.1)–(3.4)) | [`KorovkinCore.lean`](Papers/arxiv_2302_04779/KorovkinCore.lean) | `coordProj`, `sumCoordProjSq`, `modulusOfContinuity_mul_le_one_add`, `abs_sub_le_one_add_norm_sq_mul_modulusOfContinuity`, `korovkinConst`, `korovkinQuadExpr`, `korovkinModulusScale`, `norm_sub_le_korovkin_quantitative`, `norm_sub_le_two_mul_modulusOfContinuity` |
| Section 1, Theorem 1; Section 3, Remark 1 and Corollary 1 | [`MainResults.lean`](Papers/arxiv_2302_04779/MainResults.lean) | `korovkinQuadExpr_eq_decomp`, `tendsto_of_testSet_of_convex`, `forall_tendsto_norm_sub_zero_iff_testSet`, `forall_tendsto_iff_testSet`, `korovkinModulusScaleIcc01`, `norm_sub_le_korovkin_unitInterval`, `norm_sub_le_korovkin_unitInterval_of_map_one_eq`, `norm_sub_le_two_mul_modulusOfContinuity_unitInterval` |
| Section 4, combinatorial identities (4.1)–(4.3) and Example 1 operators | [`BernsteinIdentities.lean`](Papers/arxiv_2302_04779/BernsteinIdentities.lean) | `unitIntervalMonomial`, `sum_choose_mul_pow_one_sub_pow`, `sum_mul_choose_mul_pow_one_sub_pow`, `sum_sq_mul_choose_mul_pow_one_sub_pow`, `compOp`, `compBernsteinOp`, `maxBernsteinOp`, `norm_maxBernsteinOp_quadExpr_le` |
| Section 4, Example 2 subinterval-supremum Bernstein operator | [`SupBernsteinOp.lean`](Papers/arxiv_2302_04779/SupBernsteinOp.lean) | `bernsteinSubinterval`, `supBernsteinOp`, `exists_supBernsteinOp_id_add_ne`, `supBernsteinOp_quadExpr_apply`, `norm_supBernsteinOp_quadExpr_le` |
| Section 4, Examples 1 & 2, 2D benchmark, and non-unital witness | [`Applications.lean`](Papers/arxiv_2302_04779/Applications.lean) | `norm_maxBernsteinOp_sub_compOp_le`, `tendsto_maxBernsteinOp`, `norm_supBernsteinOp_sub_compOp_le`, `tendsto_supBernsteinOp`, `norm_planarMaxBernsteinOp_sub_le`, `tendsto_planarMaxBernsteinOp`, `norm_nonUnitalSeqOp_sub_le` |
| Non-convexity counterexamples for Lemma 2 and Theorem 2 | [`NonConvexCounterexample.lean`](Papers/arxiv_2302_04779/NonConvexCounterexample.lean), [`ErrataCounterexamples.lean`](Papers/arxiv_2302_04779/ErrataCounterexamples.lean) | `uShapeSet`, `uShapePoly`, `uShapePoly_counterexample_lemma2`, `not_forall_compact_lemma2`, `uShapePoly_counterexample_theorem2`, `not_forall_compact_theorem2` |

## Formalization Notes

This document records mathematical statement discrepancies identified while formalizing
Sorin G. Gal and Constantin P. Niculescu, *"Quantitative estimates of convergence in nonlinear
operator extensions of Korovkin's theorems"*, `arXiv:2302.04779v1` (*Bollettino dell'Unione
Matematica Italiana*, 2023, DOI `10.1007/s40574-023-00397-1`).

---

### 1. Convexity of the Compact Domain $K$ in Lemma 2 and Theorem 2

- **Source location (`arXiv:2302.04779v1`)**:
  - Section 3, Lemma 2 (`main.tex` lines 299–327), together with the displayed
    modulus-of-continuity dilation inequality $\omega(f, \lambda\delta) \le (1 + \lambda)\omega(f, \delta)$
    on `main.tex` lines 314–316.
  - Section 3, Theorem 2 (`main.tex` lines 331–359, Eq. (3.1) and its unital specialization
    on lines 354–357).
- **Mathematical note**:
  Lemma 2 is stated for a continuous real-valued function $f$ on an arbitrary compact subset
  $K \subseteq \mathbb{R}^N$, where
  \[
    \omega(f, \delta) = \sup \bigl\{ |f(x) - f(y)| : x, y \in K,\ \|x - y\| \le \delta \bigr\}
    \qquad (\delta > 0).
  \]
  Its proof cites the dilation inequality $\omega(f, \lambda\delta) \le (1 + \lambda)\omega(f, \delta)$
  from Shisha and Mond (1968), p. 1197, where the domain is a closed interval $[a, b] \subset \mathbb{R}$.
  When $K \subseteq \mathbb{R}^N$ is convex, intermediate points along the segment joining $x$ and $y$
  lie in $K$, so $\omega(f, \lambda\delta) \le (1 + \lambda)\omega(f, \delta)$, Lemma 2, and Theorem 2
  hold as stated. When $K$ is not convex, two points $x, y \in K$ at Euclidean distance greater than
  $\delta$ may only be connected inside $K$ by a much longer path (or lie in distinct components),
  allowing $|f(x) - f(y)|$ to exceed $(1 + \|x - y\|^2 \delta^{-2})\omega(f, \delta)$ and causing
  Theorem 2 to fail even when $K \subset \mathbb{R}_+^2$ is nonempty, compact, and path-connected.

  By contrast:
  - The qualitative Korovkin theorem in Section 1, Theorem 1 (`main.tex`
    lines 175–202), does **not** depend on convexity of $K$ and holds for every compact subset
    $K \subseteq \mathbb{R}_+^N$.
  - Section 3, Corollary 1 (`main.tex` lines 538–558), and Section 4, Examples 1
    and 2 (`main.tex` lines 581–683), specialize to $K = [0, 1]$,
    which is convex, and therefore require no additional hypothesis.
- **Concrete counterexample on a nonempty, compact, path-connected subset of $\mathbb{R}_+^2$**:
  Let $N = 2$ and consider the U-shaped polygonal arc in the nonnegative quadrant $\mathbb{R}_+^2$,
  \[
    K = \bigl([0, 10] \times \{0\}\bigr) \cup \bigl(\{10\} \times [0, 2]\bigr)
      \cup \bigl([0, 10] \times \{2\}\bigr) \subset \mathbb{R}_+^2,
  \]
  together with the polynomial restriction $f(x_1, x_2) = (10 - x_1) x_2$ (`f ∈ C(K, ℝ)`).
  1. $K$ is nonempty, compact, and path-connected, with $p_k \ge 0$ for all $p \in K$ and
     $k \in \{1, 2\}$.
  2. $f$ vanishes identically on $([0, 10] \times \{0\}) \cup (\{10\} \times [0, 2])$ and equals
     $2(10 - x_1)$ on $[0, 10] \times \{2\}$. Every pair $p, q \in K$ with $\|p - q\|_2 \le 1$
     satisfies $|f(p) - f(q)| \le 2$, with equality at $(0, 2)$ and $(1, 2)$, so $\omega(f, 1) = 2$.
  3. At $x = (0, 2) \in K$, $y = (0, 0) \in K$, and $\delta = 1 > 0$, one has $\|x - y\|_2 = 2$,
     $|f(x) - f(y)| = 20$, and
     \[
       \bigl(1 + \|x - y\|_2^2 \delta^{-2}\bigr)\omega(f, \delta) = (1 + 4) \cdot 2 = 10 < 20,
     \]
     refuting Lemma 2 (as well as $\omega(f, 2 \cdot 1) \le (1 + 2)\omega(f, 1)$, since
     $\omega(f, 2) \ge 20 > 6$).
  4. Taking $X = [0, 1]$, the unital positive linear operators $A, T_n : C(K) \to C([0, 1])$ given by
     \[
       A(g) = g(0, 0) \cdot 1, \qquad
       T_n(g) = \Bigl(\bigl(1 - \tfrac{1}{n+2}\bigr) g(0, 0) + \tfrac{1}{n+2} g(0, 2)\Bigr) \cdot 1
     \]
     are weakly nonlinear, strongly translatable, monotone, and unital ($T_n(1) = A(1) = 1 > 0$),
     satisfy $A(1) A(\mathrm{pr}_1^2 + \mathrm{pr}_2^2) = \sum_{k=1}^2 (A(-\mathrm{pr}_k))^2$, and
     converge uniformly ($T_n(g) \to A(g)$ for every $g \in C(K)$). At $n = 2$, one has $M = 1$,
     $\mu_2 = 1$, and
     \[
       \|T_2(f) - A(f)\| = \tfrac{1}{4} \cdot 20 = 5 > 4 = 2\omega(f, \mu_2)
       = M \bigl\{ \|T_2(1) - A(1)\| \cdot \|A(f)\| + (\|T_2(1) A(1)\| + 1)\omega(f, \mu_2) \bigr\},
     \]
     refuting both Eq. (3.1) and the unital specialization of Theorem 2 when $K$ is
     not assumed convex.
- **Lean counterexample declarations** (standard Lean axioms only):
  - `Papers.arxiv_2302_04779.uShapeSet`, `Papers.arxiv_2302_04779.uShapePoly`,
    `Papers.arxiv_2302_04779.modulusOfContinuity_uShapePoly_one`,
    `Papers.arxiv_2302_04779.uShapePoly_not_dilation_bound`,
    `Papers.arxiv_2302_04779.uShapePoly_counterexample_lemma2`, and
    `Papers.arxiv_2302_04779.not_forall_compact_lemma2` in
    [`NonConvexCounterexample.lean`](Papers/arxiv_2302_04779/NonConvexCounterexample.lean).
  - `Papers.arxiv_2302_04779.uShapeLimitOp`, `Papers.arxiv_2302_04779.uShapeSeqOp`,
    `Papers.arxiv_2302_04779.uShapePoly_counterexample_theorem2`,
    `Papers.arxiv_2302_04779.uShapePoly_counterexample_theorem2_unital`, and
    `Papers.arxiv_2302_04779.not_forall_compact_theorem2` in
    [`ErrataCounterexamples.lean`](Papers/arxiv_2302_04779/ErrataCounterexamples.lean).
- **Repaired statements**:
  Adding `(hK_conv : Convex ℝ K)` restores full validity of the modulus dilation bound, Lemma 2,
  and Theorem 2, proved in [`KorovkinCore.lean`](Papers/arxiv_2302_04779/KorovkinCore.lean) as
  `Papers.arxiv_2302_04779.modulusOfContinuity_mul_le_one_add`,
  `Papers.arxiv_2302_04779.abs_sub_le_one_add_norm_sq_mul_modulusOfContinuity`,
  `Papers.arxiv_2302_04779.norm_sub_le_korovkin_quantitative`, and
  `Papers.arxiv_2302_04779.norm_sub_le_two_mul_modulusOfContinuity`.
  Theorem 1 is proved unconditionally for arbitrary compact subsets $K \subseteq \mathbb{R}_+^N$
  (without convexity) in [`MainResults.lean`](Papers/arxiv_2302_04779/MainResults.lean) as
  `Papers.arxiv_2302_04779.forall_tendsto_norm_sub_zero_iff_testSet` and
  `Papers.arxiv_2302_04779.forall_tendsto_iff_testSet`.

---

### 2. Untruncated Yosida–Kakutani Operator $YK$ on $L^p(\mu)$ (`main.tex` lines 154–166)

- **Source location (`arXiv:2302.04779v1`)**:
  Section 1, motivating Yosida–Kakutani example (`main.tex` lines 154–166).
- **Mathematical note**:
  The paper remarks that when $E = L^p(\mu)$ for a probability measure $\mu$ and $1 \le p < \infty$,
  and a sublinear, (strongly) translatable, monotone, unital operator $U : E \to E$ satisfies
  $\int |U(f)|^p \, d\mu \le C \int |f|^p \, d\mu$ for all $f$ (with an unspecified constant $C$),
  the truncations $YK_n$ arise from an operator $YK : E \to E$,
  $YK(f) = \sup_{n \ge 1} \frac{1}{n} \sum_{k=0}^{n-1} U^k f$, with the same properties.
  Without restricting the norm constant to $C \le 1$ (and $p > 1$, as in Akcoglu's maximal ergodic
  theorem; at $p = 1$, even $C = 1$ requires $f \in L \log L$), $YK(f)$ need not lie in $L^p(\mu)$
  or even be finite almost everywhere.
- **Concrete counterexample for every $1 \le p < \infty$ (with $C = 2$)**:
  On $\mathbb{N}$ equipped with the geometric probability measure $\mu(\{k\}) = 2^{-(k+1)}$, the
  unilateral shift $(Uf)(k) = f(k + 1)$ is linear, positive (monotone), unital, and strongly
  translatable, and satisfies $\int |Uf|^p \, d\mu \le 2 \int |f|^p \, d\mu$ for every
  $f \in \mathcal{L}^p(\mu)$. Yet the function $f(k) = 2^{k/(2p)}$ belongs to $\mathcal{L}^p(\mu)$
  while its Cesàro averages $\frac{1}{n} \sum_{k=0}^{n-1} (U^k f)(m)$ are unbounded above at every
  $m \in \mathbb{N}$; since $\mu(\{m\}) = 2^{-(m+1)} > 0$ for all $m$, no measurable real-valued
  function $g : \mathbb{N} \to \mathbb{R}$ dominates all Cesàro averages $\mu$-almost everywhere.
- **Lean declarations** (standard Lean axioms only, in [`YosidaKakutani.lean`](Papers/arxiv_2302_04779/YosidaKakutani.lean)):
  - Counterexample: `Papers.arxiv_2302_04779.geometricProbMeasure`,
    `Papers.arxiv_2302_04779.isProbabilityMeasure_geometricProbMeasure`,
    `Papers.arxiv_2302_04779.shiftOp`, `Papers.arxiv_2302_04779.integral_shiftOp_rpow_le`,
    `Papers.arxiv_2302_04779.expGrowthFun`, `Papers.arxiv_2302_04779.memLp_expGrowthFun`,
    `Papers.arxiv_2302_04779.not_bddAbove_yosidaKakutaniCesaro_expGrowthFun`,
    `Papers.arxiv_2302_04779.not_exists_ae_upperBound_yosidaKakutaniCesaro_expGrowthFun`, and
    `Papers.arxiv_2302_04779.not_bddAbove_yosidaKakutaniCesaro_lp`.
  - Positive formalization whenever Cesàro orbits are bounded above in a conditionally complete
    vector lattice (including every order-bounded function, e.g., on `Fin d → ℝ`):
    `Papers.arxiv_2302_04779.yosidaKakutaniOp`,
    `Papers.arxiv_2302_04779.isWeaklyNonlinear_yosidaKakutaniOp`,
    `Papers.arxiv_2302_04779.iSup_yosidaKakutaniTrunc_eq_yosidaKakutaniOp`,
    `Papers.arxiv_2302_04779.bddAbove_yosidaKakutaniCesaro_of_bdd`,
    `Papers.arxiv_2302_04779.isWeaklyNonlinear_yosidaKakutaniOp_fin`, and
    `Papers.arxiv_2302_04779.exists_nonlinear_yosidaKakutaniOp`.

---

### Minor Typographical Notes in Proofs and Remarks

In Section 3, Remark 1 (`main.tex` lines 518–526), the auxiliary expression
$\Delta$ is written with the square outside the sum as
$A(1) A(\sum_{k=1}^N \mathrm{pr}_k^2) - (\sum_{k=1}^N A(-\mathrm{pr}_k))^2$ (line 519) and
$\lim_{n \to \infty} T_n(\sum_{k=1}^N \mathrm{pr}_k)$ omits the exponent $2$ on the left-hand side
(line 525), while referring immediately to hypothesis (1.2) of Theorem 1 where
$\sum_{k=1}^N (A(-\mathrm{pr}_k))^2$ and $\sum_{k=1}^N \mathrm{pr}_k^2$ are stated accurately.
Similarly, in the proof of Theorem 2 (`main.tex` line 387–388), $+2\sum_{k=1}^N \mathrm{pr}_k(y)\mathrm{pr}_k$
stands for $+2\sum_{k=1}^N \mathrm{pr}_k(y)(-\mathrm{pr}_k)$, as used on the immediately following
line 398. Both algebraic identities are formalized in their intended exact form in
`Papers.arxiv_2302_04779.norm_sub_sq_eq_coordProj` ([`KorovkinCore.lean`](Papers/arxiv_2302_04779/KorovkinCore.lean))
and `Papers.arxiv_2302_04779.korovkinQuadExpr_eq_decomp` ([`MainResults.lean`](Papers/arxiv_2302_04779/MainResults.lean)).
