# Formalization of `arXiv:2305.08856v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of:

> L. Benítez-Babilonia, R. Felipe, and L. Rubio, *Some results of fixed point of non-expansive
> mappings on asymmetric spaces*, `arXiv:2305.08856v1` (2023).

All definitions, examples, lemmas, propositions, theorems, corollaries, and joint non-vacuity
witnesses are formalized in `namespace Papers.arxiv_2305_08856` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), built on canonical shared carriers
(`Metric.IsT0QuasiMetric`, `Metric.AsymmetricNorm`, `Metric.weakMetricTopology`,
`Metric.upperAsymmetricNorm`, `Metric.upperQuasiMetric`).

Two locally repairable discrepancies in intermediate statements (Theorem 1 and Proposition 4)
are formally disproved on $(\mathbb{R}, \|\cdot|_u)$ and paired with adjusted formulations under
standard Lean axioms; see [Formalization Notes](#formalization-notes). All nine fixed-point results
of Section 5 (Theorems 2–7, Corollary 1, and Lemmas 2–3) are proved in full.

## Module Structure

- [`AsymmetricSpaces.lean`](Papers/arxiv_2305_08856/AsymmetricSpaces.lean): Section 2 — asymmetric distances (Definition
  1), forward/backward balls and topologies, Example 1, $f$-/$b$-Cauchy sequences (Definition 2),
  Proposition 1, compactness and completeness (Definitions 3–4), Proposition 2, and Proposition 3
  (asymmetric Weierstrass theorem).
- [`AsymmetricNormedSpaces.lean`](Papers/arxiv_2305_08856/AsymmetricNormedSpaces.lean): Section 3 (Part 1) — asymmetric
  norms (Definition 5), Examples 2 and 3, $f$-/$b$-Banach spaces (Definition 6), convexity of
  $f$-closures, multiplicative characterization of $f$-to-$b$ convergence, Lipschitz/contraction/
  non-expansive/shrinkage mappings (Definition 7), and Example 4.
- [`WeakTopologyAndMazur.lean`](Papers/arxiv_2305_08856/WeakTopologyAndMazur.lean): Section 3.1 — asymmetric dual $X^*$,
  weak forward and backward topologies $\tau_w^f, \tau_w^b$ (Definition 8), weak $f$-convergence
  (Definition 9), Hahn–Banach separation, Theorem 1 (Mazur-type theorem) counterexample and
  forward/backward repairs, weak closedness of $f$-closed convex sets, and Hausdorffness of
  $\tau_w^f$ under $f$-to-$b$ convergence.
- [`MetricContractions.lean`](Papers/arxiv_2305_08856/MetricContractions.lean): Section 5 (Part 1) — Theorem 2, Corollary
  1, Theorem 3 (Banach-type theorem for $b$-contractions), and Theorem 4 (Edelstein-type theorem).
- [`NormalStructure.lean`](Papers/arxiv_2305_08856/NormalStructure.lean): Section 4 — asymmetric diameter, boundedness,
  $f$-/$b$-boundedness, forward/backward radii, forward normal structure (Definition 10), minimal
  $T$-invariant sets (Definition 11), Proposition 4 counterexample and adjusted formulation, and
  Lemma 1.
- [`NonexpansiveFixedPoint.lean`](Papers/arxiv_2305_08856/NonexpansiveFixedPoint.lean): Section 5 (Part 2) — Theorem 5
  (Schauder-type theorem), Theorem 6, Lemma 2, Lemma 3 (Goebel–Karlovitz type lemma), and Theorem 7
  (Kirk-type theorem).
- [`NonVacuity.lean`](Papers/arxiv_2305_08856/NonVacuity.lean): Joint non-vacuity instantiations of Theorems 2, 3, 4, 5, 6,
  7, and Lemma 2 on the strictly asymmetric $f$-Banach space $(\mathbb{R}, \|\cdot|_{d_1})$
  (`exampleAsymmetricNormD1`).

## Main Results Correspondence

| Source Reference | Lean Declaration (`Papers.arxiv_2305_08856.*`) | Notes |
| --- | --- | --- |
| Def. 1 (Section 2) | `IsAsymmetricDistance`, `isAsymmetricDistance_iff_isT0QuasiMetric` | Backed by `Metric.IsT0QuasiMetric` |
| Ex. 1 (Section 2) | `exampleUpperDistance`, `exampleUpperDistance_pos_and_symm_zero_of_lt` | Identified with `Metric.upperQuasiMetric` |
| Def. 2 (Section 2) | `IsForwardCauchy`, `IsBackwardCauchy` | Backed by `Metric.IsForwardCauchySeq` |
| Prop. 1 (Section 2) | `forwardConvergesTo_of_isBackwardCauchy_of_subseq` | Proved faithfully |
| Defs. 3–4 (Section 2) | `IsForwardCompact`, `IsSeqForwardCompact`, `IsForwardComplete`, etc. | Backed by `Metric.weakMetricTopology` |
| Prop. 2 (Section 2) | `isCompact_image_of_isForwardCompact`, `isCompact_range_of_isForwardCompact` | Proved faithfully |
| Prop. 3 (Section 2) | `exists_eq_sSup_and_sInf_of_isForwardCompact` | Asymmetric Weierstrass theorem |
| Def. 5 (Section 3) | `IsAsymmetricNorm`, `isAsymmetricNorm_coe`, `IsAsymmetricNorm.toAsymmetricNorm` | Backed by `Metric.AsymmetricNorm` |
| Exs. 2–3 (Section 3) | `examplePlanarAsymmetricNorm`, `exampleUpperAsymmetricNorm` | Backed by `Metric.upperAsymmetricNorm` |
| Def. 6 (Section 3) | `IsForwardBanach`, `IsBackwardBanach` | Induced distances $d, \hat{d}$ |
| Def. 7 (Section 3) | `IsForwardLipschitz`, `IsForwardNonexpansive`, `IsForwardContraction`, `IsForwardShrinkage`, etc. | Forward & backward classes |
| Ex. 4 (Section 3) | `exampleDistD1`, `isForwardContraction_exampleMapHalf`, `not_isBackwardContraction_exampleMapHalf` | Proved faithfully |
| Defs. 8–9 (Section 3.1) | `AsymmetricDual`, `weakForwardTopology`, `weakBackwardTopology`, `WeaklyForwardConvergesTo` | Section 3.1 weak topologies |
| Thm. 1 (Section 3.1) | `not_mazur_backward_in_general`, `not_forall_mazur_backward`, `exists_mem_convexHull_forward_le_of_weaklyForwardConvergesTo`, `exists_convex_comb_forward_le_of_weaklyForwardConvergesTo`, `exists_mem_convexHull_backward_le_of_weaklyForwardConvergesTo`, `exists_convex_comb_backward_le_of_weaklyForwardConvergesTo` | Formalized counterexample and adjusted formulations (see [Formalization Notes](#formalization-notes)) |
| Def. 10 (Section 4) | `asymmetricDiam`, `forwardRadius`, `HasForwardNormalStructure` | Forward normal structure |
| Def. 11 (Section 4) | `IsTInvariant`, `IsMinimalTInvariant` | Minimal $T$-invariant subsets |
| Prop. 4 (Section 4) | `not_proposition_minimal_in_general`, `not_forall_proposition_minimal`, `exists_minimalTInvariant_of_forwardImpBackward` | Formalized counterexample and adjusted formulation (see [Formalization Notes](#formalization-notes)) |
| Lem. 1 (Section 4) | `IsMinimalTInvariant.eq_forwardClosure_convexHull_image` | Proved faithfully |
| Thm. 2 (Section 5) | `existsUnique_fixedPoint_of_isForwardContraction` | Asymmetric Banach contraction principle |
| Cor. 1 (Section 5) | `existsUnique_fixedPoint_of_iterate_isForwardContraction` | Iterate $f$-contraction |
| Thm. 3 (Section 5) | `existsUnique_fixedPoint_of_isBackwardContraction` | Banach-type theorem ($b$-contractions) |
| Thm. 4 (Section 5) | `existsUnique_fixedPoint_of_isForwardShrinkage` | Edelstein-type theorem |
| Thm. 5 (Section 5) | `exists_fixedPoint_schauder_type` | Schauder-type theorem |
| Thm. 6 (Section 5) | `exists_fixedPoint_of_isForwardClosed_sub_id` | Anchor-shifted proof handles $0 \notin K$ |
| Lem. 2 (Section 5) | `IsFixedPointForwardApproxSeq`, `exists_fixedPointForwardApproxSeq` | Fixed-point $f$-approximating sequence |
| Lem. 3 (Section 5) | `tendsto_asymmetricDiam_of_isMinimalTInvariant` | Goebel–Karlovitz type lemma |
| Thm. 7 (Section 5) | `exists_fixedPoint_kirk_type` | Kirk-type fixed-point theorem |

## Formalization Notes

All references below are to `arXiv:2305.08856v1`. Both items below are minor, locally repairable
discrepancies in intermediate results; every downstream fixed-point theorem in Section 5 is proved
in full under standard Lean axioms.

### 1. Theorem 1 (Section 3.1, Mazur-type theorem) — Sign reversal in Mazur-type estimate

- **Compiled claim**: Let $(X, \|\cdot|)$ be an asymmetric normed space and let $\{x_n\} \subset X$
  be a weakly $f$-convergent sequence to $x_0 \in X$. Then for every $\varepsilon > 0$ there exists
  a convex combination $y_m = \sum_{j=1}^m \alpha_j x_{n_j}$ such that $\|x_0 - y_m| \le \varepsilon$.
- **Note**: Because $d(x_0, y) = \|y - x_0|$ whereas $\|x_0 - y| = d(y, x_0)$ is the
  backward distance, the literal inequality $\|x_0 - y_m| \le \varepsilon$ fails in general
  asymmetric normed spaces. On $(\mathbb{R}, \|\cdot|_u)$ with $\|x|_u = \max(x, 0)$ (Example 3),
  the constant sequence $x_n = 0$ weakly $f$-converges to $x_0 = 1$ (since every continuous linear
  functional $\varphi \in X^*$ has the form $\varphi(x) = c x$ with $c \ge 0$, so
  $\|\varphi(0) - \varphi(1)|_u = \max(-c, 0) = 0$), yet every convex combination $y$ of $\{x_n\}$
  equals $0$ and satisfies $\|x_0 - y|_u = \|1 - 0|_u = 1 > 1/2$.
  (In addition, the proof of Theorem 1 sets $M_1 = \mathrm{conv}\{0, x_1, x_2, \dots\}$, which
  adjoins $0$ outside $\mathrm{conv}\{x_n\}$.)
- **Formalized counterexample**:
  - `Papers.arxiv_2305_08856.not_mazur_backward_in_general` and
    `Papers.arxiv_2305_08856.not_forall_mazur_backward`
    (`Papers/arxiv_2305_08856/WeakTopologyAndMazur.lean`).
- **Adjusted formulations**:
  1. Replacing the backward distance by the forward distance $\|y - x_0| \le \varepsilon$
     (i.e. $d(x_0, y) \le \varepsilon$) yields a true theorem in every asymmetric normed space,
     with $y \in \mathrm{conv}\{x_n\}$ (no adjoined $0$):
     `Papers.arxiv_2305_08856.exists_mem_convexHull_forward_le_of_weaklyForwardConvergesTo` and
     `Papers.arxiv_2305_08856.exists_convex_comb_forward_le_of_weaklyForwardConvergesTo`.
  2. Retaining the paper's backward distance $\|x_0 - y| \le \varepsilon$ holds under the additional
     hypothesis that $f$-convergence implies $b$-convergence (the standing hypothesis of Section 5):
     `Papers.arxiv_2305_08856.exists_mem_convexHull_backward_le_of_weaklyForwardConvergesTo` and
     `Papers.arxiv_2305_08856.exists_convex_comb_backward_le_of_weaklyForwardConvergesTo`.

### 2. Proposition 4 (Section 4) — Missing $f$-to-$b$ convergence hypothesis for minimal $T$-invariant subsets

- **Compiled claim**: Let $X$ be an $f$-Banach space and $K \subseteq X$ be a non-empty, convex,
  weakly $f$-compact subset of $X$. Then for any map $T : K \to K$ there exists a minimal
  $T$-invariant set $D \subseteq K$ (which by Definition 11 must be non-empty, $f$-closed, convex,
  and $T$-invariant).
- **Note**: Without assuming that $f$-convergence implies $b$-convergence, the weak forward
  topology $\tau_w^f$ need not be Hausdorff, weakly $f$-compact subsets need not be $f$-closed, and
  decreasing chains of non-empty weakly $f$-compact convex $T$-invariant subsets can have empty
  intersection. Specifically, on the $f$-Banach space $(\mathbb{R}, \|\cdot|_u)$ (Example 3), the
  subset $K = (-\infty, 0]$ is non-empty, convex, and weakly $f$-compact, and $T(x) = x - 1$ maps
  $K$ into $K$. However, every non-empty $f$-closed subset of $(\mathbb{R}, \|\cdot|_u)$ is
  upward-closed ($x \in D \implies [x, \infty) \subseteq D$), so $K$ contains no non-empty
  $f$-closed subset of $\mathbb{R}$ at all, and in the proof's poset $\mathcal{P}$ the chain
  $D_n = (-\infty, -n]$ ($n \in \mathbb{N}$) has empty intersection $\bigcap_{n \in \mathbb{N}} D_n
  = \emptyset$.
- **Formalized counterexample**:
  - `Papers.arxiv_2305_08856.not_proposition_minimal_in_general` and
    `Papers.arxiv_2305_08856.not_forall_proposition_minimal`
    (`Papers/arxiv_2305_08856/NormalStructure.lean`).
- **Adjusted formulation**:
  - Adding the hypothesis `ForwardImpBackwardConvergence p.quasiMetric` ($f$-convergence implies
    $b$-convergence, which is already assumed in Theorem 7) makes $\tau_w^f$ Hausdorff and ensures
    every weakly $f$-compact set is $f$-closed and every $f$-closed convex subset of $K$ is weakly
    $f$-compact, so Zorn's Lemma yields a minimal $T$-invariant subset $D \subseteq K$:
    `Papers.arxiv_2305_08856.exists_minimalTInvariant_of_forwardImpBackward`.

## Source & Attribution

- **Title**: *Some results of fixed point of non-expansive mappings on asymmetric spaces*
- **Author(s)**: L. Benítez-Babilonia, R. Felipe, L. Rubio
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2305.08856 (`arXiv:2305.08856v1`); arXiv math.GN (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
