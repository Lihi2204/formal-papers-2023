# Global Convergence of Algorithms Based on Unions of Nonexpansive Maps

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Alexander J. Zaslavski, *Global Convergence of Algorithms Based on
Unions of Nonexpansive Maps* (`arXiv:2304.09537v1`).

## Source & Attribution

- **Title**: Global Convergence of Algorithms Based on Unions of Nonexpansive Maps
- **Author**: Alexander J. Zaslavski (Department of Mathematics, The Technion -- Israel Institute
  of Technology, Haifa, Israel)
- **Source**: [https://arxiv.org/abs/2304.09537](https://arxiv.org/abs/2304.09537)
  (`arXiv:2304.09537`, `math.OC`, 2023-04-19; no explicit `vN` suffix is recorded in
  `SOURCE_LICENSE.txt`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  ([https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/),
  [legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Copyright / Public Domain Dedication**: Dedicated to the public domain by the rights holder
  under CC0 1.0; no copyright restrictions are asserted on the source preprint.
- **Disclaimer of Warranties**: The source work and this formalization are provided on an
  "as-is" basis without warranties of any kind (see Section 4(b) of
  [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules, proofs, and `README.md`
  in `Papers/arxiv-2304.09537` are an AI-generated Lean 4 formalization adapted from the source
  preprint `main.tex`.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original author or
  institution is implied.

## Overview & Mathematical Scope

This formalization covers all formalizable compiled mathematical definitions, lemmas, and theorems
in `main.tex` (Sections 2--8, stopping at `\end{document}` at line
538; post-`\end{document}` trailing scratch text is excluded). Every theorem is proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
no imported external pillar axioms or open-conjecture assumptions.

General metric-space and vector-space foundations used across Sections 2--8 live in
`PaperLib.Analysis.Paracontraction` (reusing `fixedPointsOn`, `krasnoselskiiAvg`, and
`IsNonexpansiveOn` from `PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging`):

- `IsParacontractingOn C T`: paracontracting operators on a subset $C$ of a pseudometric space
  (assumption (A2)), together with bridges showing that $\alpha$-averaged nonexpansive maps in real
  inner product spaces and strict contractions are paracontracting.
- `IsSelectorUpperSemicontinuousOn C φ`: finite-set inclusion upper semicontinuity (assumption
  (A3)).
- `unionOperator T φ x` ($T(x) = \{T_i(x) \mid i \in \phi(x)\}$), `commonFixedPointsOn C T`
  ($\overline{F}(T)$), `unionFixedPointsOn C T φ` ($F(T)$), and `krasnoselskiiAvgSet t T φ x`
  ($(1 - t) x + t T(x)$).
- `exists_pos_dist_le_sub_of_isCompact`: uniform strict descent on compact subsets of $C$.

### Formalization Notes

- In Sections 2 and 4 of `main.tex`, the iterate condition is printed as $x_{t+1} \in F(x_t)$
  although $F(T) = \{z \in C : z \in T(z)\}$ is the fixed-point set defined in equation (4) and
  the proof at line 207 explicitly cites equation (2) defining $T(x)$. The formalization uses
  $x_{t+1} \in T(x_t)$ (`unionOperator T φ (x t)`).
- In Theorem 6.2 (line 321 of `main.tex`), the printed formula
  $x_{t+1} = \lambda_t T_i(x_t) + (1 - \lambda) x_t$ omits the subscript $t$ on the second
  $\lambda$; the formalization uses $(1 - \lambda_t) x_t$ (`krasnoselskiiAvg (lam t) (T i) (x t)`),
  matching equation (39) and lines 342, 393, and 422.
- The standing closedness assumption on $C$ follows from Assumption (A1) in any metric space
  (`isClosed_of_forall_isCompact_closedBall_inter`), and the Section 6 convexity assumption on $C$
  guarantees orbit invariance (`iterate_krasnoselskiiAvgSet_mem`).

## Section-to-Module Mapping

| Source Location (`main.tex`) | Mathematical Content | Lean Module & Declarations |
|:--- |:--- |:--- |
| Section 2, Assumptions (A1)--(A3), (1)--(4) | Metric paracontractions, upper semicontinuous selectors, $T(x)$, $\overline{F}(T)$, $F(T)$ | `PaperLib.Analysis.Paracontraction` (`IsParacontractingOn`, `IsSelectorUpperSemicontinuousOn`, `unionOperator`, `commonFixedPointsOn`, `unionFixedPointsOn`) |
| Section 3, Lemma (L163--171) | Uniform strict descent on $C \cap \overline{B}(\theta, M)$ | `Papers.arxiv_2304_09537.MetricIteration` (`Papers.arxiv_2304_09537.lemma_3_1`) |
| Section 2 & Section 4, Theorem (L128--139) | Trajectory bound $\le 3M$, finite $\varepsilon$-step bound $\le Q$, $\rho(x_t, x_{t+1}) \to 0$ | `Papers.arxiv_2304_09537.MetricIteration` (`Papers.arxiv_2304_09537.theorem_2_1`, `Papers.arxiv_2304_09537.theorem_2_1_pos`) |
| Section 2 & Section 5, Theorem (L144--153) | Global convergence $x_t \to x_*$, eventual $\phi(x_t) \subseteq \phi(x_*)$, $T_i(x_*) = x_*$ | `Papers.arxiv_2304_09537.MetricIteration` (`Papers.arxiv_2304_09537.theorem_2_2`, `Papers.arxiv_2304_09537.mem_unionFixedPointsOn_of_theorem_2_2`) |
| Section 6 & Section 7, Theorem (L293--307) | Krasnoselskii--Mann bound $\le 3M$, finite exceedance $\le Q$, $\|x_t - x_{t+1}\| \to 0$ | `Papers.arxiv_2304_09537.KrasnoselskiiMann` (`Papers.arxiv_2304_09537.theorem_6_1`, `Papers.arxiv_2304_09537.theorem_6_1_pos`) |
| Section 6 & Section 8, Theorem (L312--323) | Global Krasnoselskii--Mann convergence $x_t \to x_*$ and active stabilization | `Papers.arxiv_2304_09537.KrasnoselskiiMann` (`Papers.arxiv_2304_09537.theorem_6_2`, `Papers.arxiv_2304_09537.mem_unionFixedPointsOn_of_theorem_6_2`) |
| Intended-domain instantiations | Non-degenerate $\mathbb{R}^2$ half-plane witness with $\overline{F}(T) \subsetneq F(T)$ | `Papers.arxiv_2304_09537.Examples` (`Papers.arxiv_2304_09537.exists_intended_witness_lemma_3_1`, `Papers.arxiv_2304_09537.exists_intended_witness_metric_iteration`, `Papers.arxiv_2304_09537.exists_intended_witness_km_iteration`) |

## Verification

```bash
lake build --no-ansi -q PaperLib.Analysis.Paracontraction 'Papers.arxiv_2304_09537'
lake exe runLinter --no-build PaperLib.Analysis.Paracontraction 'Papers.arxiv_2304_09537'
lake exe module-system PaperLib.Analysis.Paracontraction 'Papers.arxiv_2304_09537'
lake exe axioms --module PaperLib.Analysis.Paracontraction --module 'Papers.arxiv_2304_09537'
```
