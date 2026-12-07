# Saddle Points in Completely Regular Topological Spaces

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of:

- **Authors**: Detelina Kamburova, Rumen Marinov, and Nadia Zlateva
- **Title**: *Saddle points in completely regular topological spaces*
- **Source**: `arXiv:2306.14001v2` (DOI: `10.1007/s10013-024-00689-9`)

## Formalization Notes

The following two statement notes concern cited intermediate theorems in Section 3 of Detelina
Kamburova, Rumen Marinov, and Nadia Zlateva, *Saddle points in completely regular topological
spaces* (`arXiv:2306.14001v2`). Neither affects the main minimax theorems of the paper
(Theorems 3.3, 3.5, 3.6, 4.3, 4.4, and 4.5), all of which assume `(A1)`–`(A4)` jointly.

### 1. Slice lower semicontinuity in Theorem 3.1

- **Source location**: `main.tex`, Section 3, Theorem 3.1 (lines 250–255), citing Kenderov and
  Revalski (2017).
- **Statement note**: Theorem 3.1 states the supinf variational principle assuming only `(A1)` (for
  each $y \in Y$, $x \mapsto f(x, y)$ is upper semicontinuous) and `(A2)` ($v_f$ is bounded above
  and proper). In Kenderov and Revalski (2017), constructing the continuous perturbation
  $p : Y \to \mathbb{R}_+$ with $p(y_0) = 0$ so that $y \mapsto f(x_0, y) + p(y)$ attains its
  infimum on $Y$ at $y_0$ also requires lower semicontinuity of the slice $y \mapsto f(x_0, y)$
  (which holds in particular under `(A3)`). Without lower semicontinuity of $y \mapsto f(x_0, y)$,
  for $X = \{\ast\}$ and $Y = \mathbb{R}$ (both Hausdorff completely regular spaces), the function
  $f(\ast, 0) = 1$ and $f(\ast, y) = 0$ for $y \ne 0$ satisfies `(A1)` and `(A2)` with
  $v_f(\ast) = V_f = 0$, $v_f(\ast) > V_f - 1$, and $f(\ast, 0) = 1 < v_f(\ast) + 2$, yet any
  perturbation $p \in C_b(\mathbb{R})$ with $p(0) = 0$ for which $(\ast, 0)$ solves the perturbed
  supinf problem must satisfy $p(y) \ge 1$ for all $y \ne 0$, contradicting continuity of $p$ at
  $0$.
- **Counterexample**:
  `Papers.arxiv_2306_14001.supInf_variational_principle_counterexample_without_lsc` in
  `Papers/arxiv_2306_14001/MinimaxVariational.lean`.
- **Formalized statement**: `Papers.arxiv_2306_14001.supInf_variational_principle` in
  `Papers/arxiv_2306_14001/MinimaxVariational.lean` adds `LowerSemicontinuous (fun y ↦ f (x₀, y))`.
  In Theorem 3.3 (`saddle_point_variational_principle`), `(A3)` is explicitly assumed and supplies
  this condition directly.

### 2. Slice upper semicontinuity in Theorem 3.2

- **Source location**: `main.tex`, Section 3, Theorem 3.2 (lines 258–264).
- **Statement note**: Symmetrically, Theorem 3.2 states the dual infsup variational principle
  assuming only `(A3)` and `(A4)`. Constructing the continuous perturbation
  $h : X \to \mathbb{R}_+$ with $h(x_0) = 0$ so that $x \mapsto f(x, y_0) - h(x)$ attains its
  supremum on $X$ at $x_0$ additionally requires upper semicontinuity of the slice
  $x \mapsto f(x, y_0)$ (which holds in particular under `(A1)`). On $X = \mathbb{R}$ and
  $Y = \{\ast\}$, the function $f(0, \ast) = -1$ and $f(x, \ast) = 0$ for $x \ne 0$ satisfies
  `(A3)` and `(A4)` with $w_f(\ast) = W_f = 0$, $w_f(\ast) < W_f + 1$, and
  $f(0, \ast) = -1 > w_f(\ast) - 2$, yet admits no $h \in C_b(\mathbb{R})$ with $h(0) = 0$ making
  $(0, \ast)$ solve the perturbed infsup problem.
- **Counterexample**:
  `Papers.arxiv_2306_14001.infSup_variational_principle_counterexample_without_usc` in
  `Papers/arxiv_2306_14001/MinimaxVariational.lean`.
- **Formalized statement**: `Papers.arxiv_2306_14001.infSup_variational_principle` in
  `Papers/arxiv_2306_14001/MinimaxVariational.lean` adds `UpperSemicontinuous (fun x ↦ f (x, y₀))`.
  In Theorem 3.3 (`saddle_point_variational_principle`), `(A1)` is explicitly assumed and supplies
  this condition directly.

## Source & Attribution

- **Title**: *Saddle points in completely regular topological spaces*
- **Author(s)**: Detelina Kamburova, Rumen Marinov, Nadia Zlateva
- **Copyright**: Copyright © 2023 Detelina Kamburova, Rumen Marinov, Nadia Zlateva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.14001 (`arXiv:2306.14001v2`); DOI: https://doi.org/10.1007/s10013-024-00689-9
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, theorem, proposition, remark, and concrete example in `arXiv:2306.14001v2` is
formalized inside `namespace Papers.arxiv_2306_14001` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero external axiomatizations or conditional hypotheses.
Two intermediate cited lemmas in Section 3 (Theorem 3.1 and Theorem 3.2) omit slice semicontinuity
at $(x_0, y_0)$ in the source statements; both are refuted without that condition via explicit
counterexamples
(`Papers.arxiv_2306_14001.supInf_variational_principle_counterexample_without_lsc` and
`Papers.arxiv_2306_14001.infSup_variational_principle_counterexample_without_usc`) and proved in
amended form (`Papers.arxiv_2306_14001.supInf_variational_principle` and
`Papers.arxiv_2306_14001.infSup_variational_principle`), while all downstream minimax and
well-posedness theorems (Theorems 3.3, 3.5, 3.6, 4.3, 4.4, and 4.5) assume `(A1)`–`(A4)` jointly
and hold without modification (see [Formalization Notes](#formalization-notes)).

In the conventions of the paper, completely regular spaces are Hausdorff topological spaces
satisfying continuous separation of points from closed sets (modeled on Mathlib's `T35Space`), the
space $C(X)$ of bounded continuous real-valued functions equipped with the supremum norm is modeled
on `BoundedContinuousFunction X ℝ` (`X →ᵇ ℝ`), extended-real functionals take values in `EReal`,
and upper semicontinuity of the set-valued saddle-point correspondences $S_f$ and $\widetilde{S}_f$
is modeled on Mathlib's `UpperHemicontinuousAt`.

## Section-to-Module Mapping

| Paper section | Lean module | Contents |
|:--- |:--- |:--- |
| Section 2 (Theorems 2.1, 2.2, 2.4, 2.5; Remark 2.3) | `Papers.arxiv_2306_14001.Characterization` | Closure-separation and $[0, 1]$-separation characterizations of `T35Space`; Kenderov–Revalski topological and strong topological variational principles; converse characterizations of `T35Space` and first-countable `T35Space` topologies; closed-set $\{0, 1\}$-indicator sufficiency and benchmarks on $\mathbb{R}$. |
| Section 3 (Equations (1)–(2), `(A1)`–`(A4)`) | `Papers.arxiv_2306_14001.SaddleDefs` | Marginal functions $v_f$, $w_f$, optimal values $V_f$, $W_f$, duality gap $\Delta_f \ge 0$, supinf/infsup solutions, saddle points, $\varepsilon$-saddle points, assumptions `(A1)`–`(A4)`, finiteness of $\Delta_f$, perturbation invariance, and the zero-gap non-existence example $f(x, y) = x - y$ on $(0, 1) \times (0, 1]$. |
| Section 3 (Theorems 3.1, 3.2, 3.3, 3.5, 3.6; Definition 3.4) | `Papers.arxiv_2306_14001.MinimaxVariational` | Supinf and infsup variational principles (with slice-semicontinuity necessity counterexamples and amended statements), the minimax variational principle for saddle points, existence of approximate saddle points, the zero-gap $\varepsilon$-saddle-point variational principle, and the dense variational principle in $C_b(X) \times C_b(Y)$ for additively separable functions. |
| Section 4 (Definitions 4.1–4.2; Theorem 4.3) | `Papers.arxiv_2306_14001.WellPosedness` | Optimizing and maximinimizing sequences, well-posedness of supinf, infsup, sup-well-posed, inf-well-posed, and saddle-point problems, characterization of saddle-point well-posedness, Cavazzuti–Morgan non-implication witness on $[-1, 1]^2$, and perturbation existence for well-posed saddle-point problems at points with countable local bases. |
| Section 4 (Theorems 4.4–4.5) | `Papers.arxiv_2306_14001.SaddleCorrespondence` | Separable and joint perturbation saddle-point correspondences $S_f$ and $\widetilde{S}_f$, equivalences between saddle-point well-posedness and single-valued upper semicontinuity (`UpperHemicontinuousAt`) of $S_f$ and $\widetilde{S}_f$, and joint non-vacuity verification on $\mathbb{R} \times \mathbb{R}$ for $f(x, y) = -x^2 + y^2$. |

See [Formalization Notes](#formalization-notes) for two statement notes regarding slice semicontinuity in Section 3.
