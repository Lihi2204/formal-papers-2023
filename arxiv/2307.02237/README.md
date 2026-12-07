# Classical Theorems through Convergence Methods (`arXiv:2307.02237v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2307.02237v1` (*Classical theorems through convergence methods*,
Fernando León-Saavedra, M. del Carmen Listán-García, and María Pilar Romero de la Rosa, 2023),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2307_02237`.

## Formalization Notes

The notes below record formalization notes and statement discrepancies encountered when translating
`arXiv:2307.02237v1` (*Classical theorems through convergence methods*, Fernando León-Saavedra,
M. del Carmen Listán-García, and María Pilar Romero de la Rosa, 2023) into Lean 4 under
`namespace Papers.arxiv_2307_02237`. Each non-trivial mathematical discrepancy is paired with a
compiling Lean 4 counterexample on canonical carriers together with the corresponding repaired
theorem proved under standard Lean axioms.

---

### 1. Section 2, Theorem 2.2 (lines 180–198): Non-Summability of Sequences Diverging to $+\infty$

- **Source text (`arXiv:2307.02237v1`, `main.tex`, lines 180–194)**: Theorem 2.2 states that for
  any real Banach space $X$ and any regular linear summability method $\rho: D_\rho \subset
  \mathbb{R}^{\mathbb{N}} \to \mathbb{R}$, a series $\sum_i x_i$ in $X$ is unconditionally
  convergent if and only if it is $\mathcal{R}$-subseries convergent for the weak summability
  method $\mathcal{R}$ induced by $\rho$. In the proof (line 194), from $\sum_{i=1}^\infty
  \varepsilon_i f(x_i) = +\infty$ the text infers directly that the partial sums
  $\sum_{i=1}^n \varepsilon_i x_i$ do not $\mathcal{R}$-converge to any $L \in X$.
- **Note**: Regularity (and even tail invariance) of an arbitrary algebraic linear map
  $\rho : D_\rho \to \mathbb{R}$ does not prevent $D_\rho$ from containing monotone sequences
  diverging to $+\infty$ (such as harmonic partial sums $H_N = \sum_{i < N} (i + 1)^{-1}$) and
  assigning them finite real values via Hahn–Banach / Hamel extension.
- **Lean counterexample**: `Papers.arxiv_2307_02237.exists_regular_tailInvariant_not_orliczPettis`
  (`Papers/arxiv_2307_02237/OrliczPettis.lean`) constructs a linear summability method $\rho$ on
  $\mathbb{R}$ satisfying both `IsRegularMethod ρ` and `IsTailInvariant ρ` for which the harmonic
  series $x_i = (i + 1)^{-1}$ in $\mathbb{R}$ is $\mathcal{R}$-subseries convergent yet not
  summable.
- **Amended theorems**: `Papers.arxiv_2307_02237.orliczPettis_regular_method` adds the explicit
  hypothesis `DivergesToAtTopNotMem ρ` (no real sequence diverging to $+\infty$ lies in
  `ρ.domain`), which is proved automatically for every regular, positive, tail-invariant real
  method (`divergesToAtTopNotMem_of_isRegular_isPositive_isTailInvariant`,
  `orliczPettis_regular_positive_tailInvariant_method`) as well as for all concrete methods in
  Corollaries 2.4–2.6 (`orliczPettis_ideal`, `orliczPettis_statistical`, `orliczPettis_matrix`,
  `orliczPettis_cesaroStat`).

---

### 2. Section 2, Corollary 2.4 (`main.tex`, lines 230–232): Omitted Admissibility / Regularity of the Ideal $\mathcal{I}$

- **Source text (`arXiv:2307.02237v1`, `main.tex`, lines 215–232)**: Lines 215–222 distinguish a
  *non-trivial ideal* $\mathcal{I} \subset \mathcal{P}(\mathbb{N})$ (items 1–3) from a *regular
  (or admissible)* ideal containing all finite subsets (item 4), noting at line 224 that a
  non-trivial regular ideal defines a regular summability method. Corollary 2.4 (lines 230–232),
  however, assumes only that $\mathcal{I}$ is a "non-trivial ideal", omitting "regular"
  (`Order.Ideal.IsDAdmissible`).
- **Note**: A non-regular proper ideal such as $\mathcal{I}_0 = \{A \subseteq \mathbb{N}:
  0 \notin A\}$ makes every sequence $(s_N)_{N \ge 0}$ $\mathcal{I}_0$-converge to its initial
  term $s_0 = 0$, regardless of tail behavior.
- **Lean counterexample**:
  `Papers.arxiv_2307_02237.exists_nonregular_nontrivial_ideal_not_orliczPettis`
  (`Papers/arxiv_2307_02237/OrliczPettis.lean`) exhibits the proper ideal $\mathcal{I}_0$ and
  proves that the canonical basis $(e_i)$ of $\ell^2(\mathbb{N}, \mathbb{R})$ is subseries
  weakly $\mathcal{I}_0$-convergent while not norm summable.
- **Formalized statement**: `Papers.arxiv_2307_02237.orliczPettis_ideal` includes both `I.IsProper`
  and `I.IsDAdmissible` (satisfied unconditionally by `Order.Ideal.statisticalIdeal` in
  `orliczPettis_statistical`).

*(Minor wording note on Corollary 2.6, `main.tex`, lines 251–253)*: Corollary 2.6 begins with
"Let $A$ be a regular matrix" (carried over from Corollary 2.5) although $A$ does not appear in
its conclusion about Cesàro statistical convergence; `orliczPettis_cesaroStat` omits the unused
matrix parameter.

---

### 3. Section 3, Definitions 3.1 and 3.2 (lines 261–285): Non-Strict Order Inequalities and Cross-Reference Conventions

- **Source text (`arXiv:2307.02237v1`, `main.tex`, lines 261–285)**: Definition 3.1 requires
  equation (1), $\|w_n - w\| \le C(\|x_n - x\| + \|y_n - y\| + \|z_n - z\|)$, with $\varepsilon = 0$
  (and assumes $w_n \in \mathcal{D}_{\mathcal{R}}$ up front). Definition 3.2 writes strict lattice
  inequalities in equation (2), $-C[(x_n - x) + (y_n - y) + (z_n - z)] < w_n - w < C[(x_n - x) +
  (y_n - y) + (z_n - z)]$, referencing `(3.1)` instead of equation `(2)` and writing $X$ for $E$.
- **Note**: In Definition 3.2, strict inequality `<` cannot hold when $x_n = x$, $y_n = y$,
  $z_n = z$, and $w_n = w$ (since $0 < 0$ is false), so non-strict `≤` is needed
  (`PreservesOrderInequalities`). Both literal homogeneous forms (`PreservesInequalities` and
  `PreservesOrderInequalities`) are formalized in `Papers/arxiv_2307_02237/Korovkin.lean`
  alongside the Shisha–Mond and signed order-sandwich variants used in Theorem 3.3 and
  Theorems 3.5, 3.7, and 3.9 (`preservesInequalities_idealMethod`,
  `preservesOrderInequalities_almostMethod`, `preservesOrderInequalities_matrixMethod`).

---

### 4. Section 3, Theorem 3.3 (lines 287–289): Shisha–Mond $\varepsilon$-Slack and Signed Order Sandwiches

- **Source text (`arXiv:2307.02237v1`, `main.tex`, lines 287–289)**: Theorem 3.3 claims that
  either Definition 3.1 or Definition 3.2 suffices for Korovkin's equivalence on
  $C([0, 1], \mathbb{R})$.
- **Discrepancies**:
  1. Even with non-strict `≤`, the $\varepsilon = 0$ inequalities of Definitions 3.1 and 3.2 are
     homogeneous in convergence rate, whereas Shisha–Mond Korovkin estimates introduce an arbitrary
     additive modulus-of-continuity slack $\varepsilon > 0$: $\|L_n f - f\|_\infty \le \varepsilon +
     C_\varepsilon (\|L_n 1 - 1\|_\infty + \|L_n t - t\|_\infty + \|L_n t^2 - t^2\|_\infty)$.
     Consequently, a summability method can satisfy both literal Definitions 3.1 and 3.2 while
     failing Korovkin's theorem on non-Lipschitz continuous functions.
  2. For uniform almost convergence and nonnegative regular matrix summability (Theorems 3.7 and
     3.9), signed cancellation ($x_n = (-1)^n \to_{\mathcal{R}} 0$ while $|x_n| = 1
     \to_{\mathcal{R}} 1$) means that $|x_n - x_0|$-domination fails; instead, these methods
     satisfy a signed order-sandwich property (`PreservesOrderSandwich`) without absolute values on
     $x_n - x_0, y_n - y_0, z_n - z_0$, which still yields Korovkin's theorem via the algebraic
     identity $(L_n((t - x)^2))(x) = (L_n(t^2) - 2 x L_n(t))(x) + x^2 (L_n 1)(x)$.
- **Lean counterexample**: `Papers.arxiv_2307_02237.exists_preservesInequalities_not_korovkin_Icc`
  (`Papers/arxiv_2307_02237/Korovkin.lean`) proves that `fastMethod C(unitInterval, ℝ)` ($O(1/(n+1))$
  uniform convergence) is tail invariant and satisfies both `PreservesInequalities` and
  `PreservesOrderInequalities`, and that the symmetric positive linear operators
  $L_n f(x) = \frac{1}{2}(f(x - \delta_n(x)) + f(x + \delta_n(x)))$ with
  $\delta_n(x) = x(1 - x)/\sqrt{n + 1}$ converge at rate $O(1/(n+1))$ on $1, t, t^2$, yet fail to
  `fastMethod`-converge on $f(t) = |t - 1/2|$ at $x = 1/2$.
- **Amended theorems**: `Papers/arxiv_2307_02237/Korovkin.lean` proves the repaired Shisha–Mond /
  signed order-sandwich criteria (`korovkin_Icc_of_preservesEpsInequalities`,
  `korovkin_Icc_of_preservesAbsOrderInequalities`, `korovkin_Icc_of_preservesOrderSandwich`),
  establishing Corollaries 3.6, 3.8, and 3.10 unconditionally (`korovkin_Icc_ideal`,
  `korovkin_Icc_statistical`, `korovkin_Icc_almost`, `korovkin_Icc_matrix_nonneg`).

*(Minor formula notes in Remark 3.4, `main.tex`, line 294)*: The displayed Bernstein formula writes
$f(n/k) \binom{k}{n}$ for the standard $f(k/n) \binom{n}{k}$, which is used correctly on line 302
to compute $(B_n t^2)(x) = x^2 + (x - x^2)/n$ (`bernsteinPosLinearMap_id_and_sq`,
`bernstein_quadraticProjMethod_not_korovkin`).

---

### 5. Section 4, Property `(h2)` (`main.tex`, line 463): Missing Limit/Method on Dual Evaluations

- **Source text (`arXiv:2307.02237v1`, `main.tex`, line 463)**: Property **(h2)**
  ($\mathcal{R}$-weak convergence) is written as: for every $(x_n) \in D_{\mathcal{R}} \cap
  \ell_\infty(X)$ with $\mathcal{R}((x_n)) = L$, $\sup_{f \in B_{X^*}} |f(x_n) - f(L)| = 0$.
- **Note**: With a free index $n$ and no limit operator on the left-hand side, Hahn–Banach
  implies $\|x_n - L\| = \sup_{f \in B_{X^*}} |f(x_n) - f(L)| = 0$ for every $n$, forcing every
  bounded $\mathcal{R}$-convergent sequence to be constant ($x_n = L$), which no regular method on
  a nontrivial normed space can satisfy.
- **Lean characterization & disproof**: `Papers.arxiv_2307_02237.satisfiesH2Literal_iff_const`
  and `Papers.arxiv_2307_02237.not_satisfiesH2Literal_of_isRegularMethod`
  (`Papers/arxiv_2307_02237/SchurDefs.lean`), alongside the intended weak-compatibility formulation
  `SatisfiesH2Weak` (`satisfiesH2Weak_{ordinaryMethod,idealMethod,statisticalMethod,almostMethod,matrixMethod}`).

---

### 6. Section 4, Theorem 4.2 (lines 474–516): Closedness of $D_{\mathcal{R}} \cap \ell_\infty(X)$

- **Source text (`arXiv:2307.02237v1`, `main.tex`, lines 474–516)**: Theorem 4.2 states that if
  $\mathcal{R}$ satisfies **(h3)** (`SatisfiesH3`), then $X(S, \mathcal{R})$ is a closed subspace
  of $(X(c_0), \|\cdot\|_s)$. In lines 503–507 of the proof, **(h3)** is applied to the difference
  $\sum_{k=1}^n a_k x_k^p - \sum_{k=1}^n a_k x_k^0$ before establishing that the limit sequence
  $n \mapsto \sum_{k=1}^n a_k x_k^0$ belongs to the domain $D_{\mathcal{R}}$.
- **Note**: Boundedness **(h3)** on $D_{\mathcal{R}} \cap \ell_\infty(X)$ does not imply that
  $D_{\mathcal{R}} \cap \ell_\infty(X)$ is closed under uniform convergence in $\ell_\infty(X)$.
- **Lean counterexample**: `Papers.arxiv_2307_02237.exists_h3_not_isClosed_summableMethodSeries`
  (`Papers/arxiv_2307_02237/SchurDefs.lean`) defines `eventuallyConstZeroMethod` on eventually
  constant real sequences, proves `satisfiesH3_eventuallyConstZeroMethod`, and shows that the
  finite-truncation WUC series of $(2^{-k})$ lie in $X(\ell_\infty, \mathcal{R})$ and converge in
  $\|\cdot\|_s$ to $(2^{-k}) \notin X(\ell_\infty, \mathcal{R})$.
- **Formalized statement**: `Papers.arxiv_2307_02237.isClosed_summableMethodSeries_of_h3_closed`
  proves closedness of $\{x \in X(c_0) : x \in X(S, \mathcal{R})\}$ under `SatisfiesH3 R` and
  uniform-limit graph closedness `HasClosedBoundedGraph R` (verified for `ordinaryMethod`,
  `idealMethod`, `statisticalMethod`, and `almostMethod`, as well as directly for
  `MultiplierSeries X S` in `isClosed_multiplierSeries`).

---

### 7. Section 4, Theorem 4.4 (lines 535–541): Multiplier Summability Hypothesis and Mode of Convergence in $X(c_0)$

- **Source text (`arXiv:2307.02237v1`, `main.tex`, lines 535–541)**: Theorem 4.4 states that for a
  real Banach space $X$, a summability method $\mathcal{R}$ satisfying **(h2)** and **(h3)**, a
  sequence $(x^n)$ in $X(c_0)$, and a closed $\ell_\infty$-Grothendieck subspace $c_0 \subseteq S
  \subseteq \ell_\infty$, if for each $(a_k) \in S$ the sequence $y_n = \sum_{k=1}^\infty a_k x_k^n$
  $\mathcal{R}$-converges, then $(x^n)$ converges in $X(c_0)$.
- **Discrepancies**:
  1. *Multiplier series membership*: Assuming only $x^n \in X(c_0)$ does not guarantee that the
     series $\sum_{k=1}^\infty a_k x_k^n$ converges in $X$ for $(a_k) \in S \setminus c_0$ (as
     required to form $y_n$ or $\Sigma_{x^n}(a)$ via Lemma 4.3); one needs $x^n \in X(S)$ (or
     $x^n \in X(S, \mathcal{R}')$).
  2. *Conclusion mode of convergence*: When $\mathcal{R}$ is a generalized summability method
     strictly weaker than ordinary convergence (such as uniform almost convergence, Cesàro matrix
     summability, or statistical convergence), $\mathcal{R}$-convergence of $y_n = \sum_k a_k x_k^n$
     for all $a \in S$ cannot force $(x^n)$ to converge in the **ordinary** norm topology of
     $X(c_0)$—already for $X = \mathbb{R}$, $S = \ell_\infty$, and series supported in a single
     coordinate, $(x^n)$ only $\mathcal{R}$-converges in $X(c_0)$ (matching the matrix and
     Banach–Lorentz Schur theorems of Aizpuru–García-Pacheco–Pérez-Eslava (2007) and
     Aizpuru–Armario–García-Pacheco–Pérez-Fernández (2011) cited in Section 1, line 155).
- **Lean counterexamples** (`Papers/arxiv_2307_02237/SchurMain.lean`):
  1. `Papers.arxiv_2307_02237.exists_wucSeries_not_summable_linfty`: the standard unit coordinate
     series in $C_0(\mathbb{N}, \mathbb{R})$ lies in `WucSeries C₀(ℕ, ℝ)`, while for $a = (1, 1,
     \dots) \in \ell_\infty$ its partial sums fail to converge in $C_0(\mathbb{N}, \mathbb{R})$.
  2. `Papers.arxiv_2307_02237.exists_almostConvergent_multiplier_not_tendsto`: $x_n = (-1)^n e_0$
     in `WucSeries ℝ` is bounded in $X(\ell_\infty)$ and its multiplier sums uniformly almost
     converge to $0$ for all $a \in \ell_\infty$ (and $x_n$ uniformly almost converges to $0$ in
     `WucSeries ℝ`), yet $(x_n)$ does not converge in the ordinary norm topology of `WucSeries ℝ`.
  3. `Papers.arxiv_2307_02237.exists_statisticallyConvergent_multiplier_not_tendsto`: the
     positive-square indicator sequence along $e_0$ in `WucSeries ℝ` is bounded in
     $X(\ell_\infty)$ and its multiplier sums statistically converge to $0$ for all $a \in
     \ell_\infty$ (and $x_n$ statistically converges to $0$ in `WucSeries ℝ`), yet $(x_n)$ does not
     converge in the ordinary norm topology of `WucSeries ℝ`.
- **Amended theorems** (`Papers/arxiv_2307_02237/SchurMain.lean`):
  - `schur_summableMethodSeries_of_h2Weak_of_isLInftyGrothendieck`,
    `schur_summableMethodSeries_ordinary_of_isLInftyGrothendieck`, and
    `schur_multiplierSeries_ordinary_of_isLInftyGrothendieck`: prove ordinary $\|\cdot\|_s$
    convergence in `WucSeries X` on any $\ell_\infty$-Grothendieck subspace $S \supseteq c_0$ under
    **(h2)** (`SatisfiesH2Weak`) and **(h3)** (`SatisfiesH3`) when the multiplier evaluations
    $\Sigma_{x^n}(a)$ converge in norm in $X$ (recovering Swartz's 1983 Theorem 4.1
    `swartz_1983_schur_ucSeries` at $S = \ell_\infty$ via Phillips's Lemma).
  - `schur_multiplierSeries_matrix_of_isLInftyGrothendieck` and
    `schur_multiplierSeries_almost_of_isLInftyGrothendieck`: prove `matrixMethod A (WucSeries X)`
    convergence (for any infinite real matrix $A$, with zero norm-boundedness assumptions on
    $(x_n)$) and `almostMethod (WucSeries X)` convergence (for uniform almost convergence) in
    `WucSeries X` to a limit in `MultiplierSeries X S`.

## Source & Attribution

- **Title**: *Classical theorems through convergence methods*
- **Author(s)**: Fernando León-Saavedra, M. del Carmen Listán-García, María Pilar Romero de la Rosa
- **Copyright**: Copyright © 2023 Fernando León-Saavedra, M. del Carmen Listán-García, María Pilar Romero de la Rosa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.02237 (`arXiv:2307.02237v1`); arXiv math.FA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, propositions, lemmas, theorems, corollaries, and mathematical remarks in
Sections 1–4 of `main.tex` (`arXiv:2307.02237v1`) are formalized and
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom
axioms or `megatheorem`s. Section 5 discusses open research questions without mathematical theorems,
propositions, lemmas, or corollaries to prove. Where literal hypotheses in the preprint admit
counterexamples (recorded with compiling Lean 4 counterexamples in
`## Formalization Notes`), both the counterexample to the literal formulation and the
amended theorem are proved.

## Module & Theorem Map

### `Papers/arxiv_2307_02237/SummabilityBasic.lean` (Sections 1 & 2 Foundations)
- **Linear summability methods** (`(ℕ → E) →ₗ.[ℝ] E` via `LinearPMap`): `RConvergesTo`,
  `IsTailInvariant`, `IsRegularMethod`, and `ordinaryMethod`.
- **Induced weak summability methods & Proposition 2.1** (`main.tex`, lines 163–178):
  `InducedWeakConvergesTo`, `inducedWeakMethod`, and `isRegularMethod_inducedWeakMethod` (regularity
  of $\rho$ on $\mathbb{R}$ implies regularity of its weak summability method on any real normed
  space $X$).
- **Concrete summability methods**:
  - `idealMethod` (`Order.Ideal (Set ℕ)` filter convergence) and `statisticalMethod`
    (`Order.Ideal.statisticalIdeal`).
  - `almostMethod` (uniform almost convergence via `SequenceSpace.IsAlmostConvergentTo` in
    `PaperLib/Analysis/SequenceSpace/AlmostConvergence.lean`).
  - `IsRegularRealMatrix`, `isRegularRealMatrix_iff` (real Silverman–Toeplitz characterization),
    `isRegularRealMatrix_iff_isRegularMethod` (equivalence with ordered-partial-sum regularity),
    `IsMatrixConvergentTo`, `matrixMethod`, and `isRegularMethod_matrixMethod_real`.
  - `cesaroMean`, `IsCesaroStatConvergentTo`, `cesaroStatMethod`, and
    `isRegularMethod_cesaroStatMethod`.

### `Papers/arxiv_2307_02237/OrliczPettisMatrix.lean` & `Papers/arxiv_2307_02237/OrliczPettis.lean` (Section 2: Orlicz–Pettis Theorems)
- **Subseries convergence**: `IsRSubseriesConvergent`, `IsInducedSubseriesConvergent`,
  `IsPositiveRealMethod`, and `DivergesToAtTopNotMem`.
- **Theorem 2.2** (lines 180–198): `orliczPettis_regular_method` and
  `orliczPettis_regular_positive_tailInvariant_method` (unconditional summability in a real Banach
  space $X$ is equivalent to $\mathcal{R}$-subseries convergence for the weak method induced by
  $\rho$), paired with `exists_regular_tailInvariant_not_orliczPettis` showing necessity of
  `DivergesToAtTopNotMem ρ`.
- **Remark 2.3** (lines 205–211): `quadraticDecayMethod`,
  `not_isRegularMethod_quadraticDecayMethod`,
  `isInducedSubseriesConvergent_quadraticDecayMethod_lp_two_single`, and `not_summable_lp_two_single`
  (explicit counterexample on $\ell^2(\mathbb{N}, \mathbb{R})$ showing regularity cannot be omitted).
- **Corollary 2.4 & Statistical Convergence** (lines 230–238): `orliczPettis_ideal` (for proper
  $\mathcal{D}$-admissible ideals, paired with `exists_nonregular_nontrivial_ideal_not_orliczPettis`)
  and `orliczPettis_statistical`.
- **Corollary 2.5** (lines 240–248): `exists_subset_not_matrixConvergent_of_not_summable_nonneg`
  (gliding-hump construction for regular real matrices), `orliczPettis_matrix`, and
  `orliczPettis_matrix_of_isRegularMethod`.
- **Corollary 2.6** (lines 251–253): `divergesToAtTopNotMem_cesaroStatMethod` and
  `orliczPettis_cesaroStat`.

### `Papers/arxiv_2307_02237/Korovkin.lean` (Section 3: Korovkin-Type Approximation Theorems)
- **Definitions 3.1 & 3.2** (lines 261–285): `PreservesInequalities`,
  `PreservesEpsInequalities`, `PreservesOrderInequalities`, `PreservesAbsOrderInequalities`, and
  `PreservesOrderSandwich`.
- **Theorem 3.3** (lines 287–289): `exists_preservesInequalities_not_korovkin_Icc` (counterexample
  via $O(1/(n+1))$ convergence `fastMethod` and symmetric two-point positive linear operators
  `symmDiffPosLinearMap` showing $\varepsilon = 0$ inequality preservation does not imply Korovkin's
  theorem on $C([0, 1], \mathbb{R})$), together with the Shisha–Mond quantitative estimate
  `exists_pos_abs_apply_sub_le_korovkin` and the repaired Korovkin equivalences
  `korovkin_Icc_of_preservesEpsInequalities`, `korovkin_Icc_of_preservesAbsOrderInequalities`, and
  `korovkin_Icc_of_preservesOrderSandwich`.
- **Remark 3.4** (lines 292–309): `quadraticProjMap`, `quadraticProjMethod`,
  `bernsteinPosLinearMap_id_and_sq`, and `bernstein_quadraticProjMethod_not_korovkin` (Bernstein
  operators composed with the $L^2([0, 1])$ projection onto $\mathrm{span}\{1, t, t^2\}$).
- **Theorem 3.5 & Corollary 3.6** (lines 311–338):
  `preservesEpsInequalities_idealMethod`, `preservesInequalities_idealMethod`,
  `preservesEpsInequalities_idealMethod_Icc_and_addCircleTwoPi`, `korovkin_Icc_ideal`, and
  `korovkin_Icc_statistical`.
- **Theorem 3.7 & Corollary 3.8** (lines 340–373): `preservesOrderSandwich_almostMethod`,
  `preservesOrderInequalities_almostMethod`, and `korovkin_Icc_almost`.
- **Theorem 3.9 & Corollary 3.10** (lines 382–419): `preservesOrderSandwich_matrixMethod`,
  `preservesOrderInequalities_matrixMethod`, and `korovkin_Icc_matrix_nonneg`.

### `Papers/arxiv_2307_02237/SchurDefs.lean` & `Papers/arxiv_2307_02237/SchurMain.lean` (Section 4: Schur's Lemma for Multiplier Series)
- **Multiplier series spaces** (lines 422–472): `WucSeries X` (`(X(c_0), \|\cdot\|_s)` Banach space),
  `UcSeries X` (`X(\ell_\infty)`), `MultiplierSeries X S` (`X(S)`), `SummableMethodSeries X S R`
  (`X(S, \mathcal{R})`), `BoundedSummableMethodSeries X S R`, and properties `(h1)–(h4)`
  (`SatisfiesH1`, `SatisfiesH2Literal`, `satisfiesH2Literal_iff_const`, `SatisfiesH2Weak`,
  `SatisfiesH3`, `SatisfiesH4`).
- **Theorem 4.2** (lines 474–516): `exists_h3_not_isClosed_summableMethodSeries`
  (counterexample under `(h3)` alone via `eventuallyConstZeroMethod`), `HasClosedBoundedGraph`,
  `isClosed_summableMethodSeries_of_h3_closed`, and `isClosed_multiplierSeries`.
- **Lemma 4.3** (lines 520–526): `sigmaOp`, `rConvergesTo_sigmaOp`,
  `sigmaOp_apply_single_of_h2Weak`, and `norm_sigmaOp_le` (boundedness of $\Sigma_x : S \to X$ with
  $\|\Sigma_x\| \le M \|x\|_s$).
- **Grothendieck & $\ell_\infty$-Grothendieck spaces & Remark 4.5** (`PaperLib/Analysis/SequenceSpace/Grothendieck.lean`, lines 528–548):
  `NormedSpace.IsMGrothendieck`, `NormedSpace.IsGrothendieck`, `SequenceSpace.lInftyBidualMap`,
  `SequenceSpace.norm_lInftyBidualMap`, `SequenceSpace.isometry_lInftyBidualMap` (isometry of
  $\iota^{**} : \ell_\infty \to S^{**}$), `SequenceSpace.IsLInftyGrothendieck`, and Phillips's
  Lemma (`SequenceSpace.phillips_lemma`, `SequenceSpace.isLInftyGrothendieck_lp_infty`).
- **Theorems 4.1 & 4.4** (lines 445–450 & 535–548):
  `schur_summableMethodSeries_of_h2Weak_of_isLInftyGrothendieck`,
  `schur_summableMethodSeries_ordinary_of_isLInftyGrothendieck`,
  `schur_multiplierSeries_ordinary_of_isLInftyGrothendieck`, `swartz_1983_schur_ucSeries` (Swartz
  1983 via Phillips's Lemma), `schur_multiplierSeries_matrix_of_isLInftyGrothendieck`, and
  `schur_multiplierSeries_almost_of_isLInftyGrothendieck`, together with the counterexamples
  `exists_wucSeries_not_summable_linfty`, `exists_almostConvergent_multiplier_not_tendsto`, and
  `exists_statisticallyConvergent_multiplier_not_tendsto`.
