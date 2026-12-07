# Around a Farkas type Lemma (`arXiv:2305.18749v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Around a Farkas type Lemma** by Nguyen Dinh, Miguel A. Goberna, and M. Volle.

## Source & Attribution

- **Title**: *Around a Farkas type Lemma*
- **Author(s)**: Nguyen Dinh, Miguel A. Goberna, M. Volle
- **Copyright**: Copyright © 2023 Nguyen Dinh, Miguel A. Goberna, M. Volle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.18749 (`arXiv:2305.18749v1`, posted 2023-05-30); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Scope**: Formalizes every mathematical definition, equation, counterexample, remark, lemma, proposition, corollary, and theorem across Sections 1–5 of `arXiv:2305.18749v1` on a general real locally convex topological vector space $X$ paired with its weak-$*$ dual $X^* = \mathrm{WeakDual}\;\mathbb{R}\;X$, without artificial finite-dimensionality or polyhedrality restrictions. All declarations live strictly inside `namespace Papers.arxiv_2305_18749`.
- **Conventions & Discrepancies**: Three minor discrepancies in `arXiv:2305.18749v1` (empty constraint index set $I = \emptyset$, zero-multiplier terms with empty subdifferential in `Proposition 5.4(ii)`, and an intermediate conjugate domain display in `Example 3.1`) are documented with compiling standard-Lean-axioms counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2305_18749/Defs.lean) | Core definitions: $\Gamma(X)$, $B$, $A$, $\mathrm{barr}\, D$, $D^-$, $\Delta$, $K$, $\Omega$, FM qualification, $N_D$, $(P_{x^*})$ |
| [ConeCalculus.lean](Papers/arxiv_2305_18749/ConeCalculus.lean) | $\Gamma(X)$ closure, barrier-cone, negative-polar, cone-hull, indicator-sum identities, `lem1nw` |
| [EpigraphCalculus.lean](Papers/arxiv_2305_18749/EpigraphCalculus.lean) | Characteristic-cone decomposition, normal-cone characterizations, finite-sum cone representation |
| [Counterexample.lean](Papers/arxiv_2305_18749/Counterexample.lean) | Section 3 `Example 3.1`, Eqs. `(3.1)`–`(3.2)`, `Remark 4.4` witness, and `Example 3.1` domain correction |
| [ReverseFarkas.lean](Papers/arxiv_2305_18749/ReverseFarkas.lean) | Section 4 `Lemma 4.1`–`Lemma 4.3`, `Theorem 4.4`, `Lemma 4.5`, `Corollary 4.6`, `Theorem 4.7`, `Corollary 4.8`, `Remark 4.2` |
| [HiddenAssumption.lean](Papers/arxiv_2305_18749/HiddenAssumption.lean) | Section 4 `Theorem 4.9` and `Remark 4.3` |
| [RecessionCharacterization.lean](Papers/arxiv_2305_18749/RecessionCharacterization.lean) | Section 4 `Theorem 4.10` and recession-cone characterizations |
| [ConsistencyAndOptimality.lean](Papers/arxiv_2305_18749/ConsistencyAndOptimality.lean) | Section 5 `Proposition 5.1`, `Corollary 5.2`, and `Proposition 5.3` |
| [KKTCharacterization.lean](Papers/arxiv_2305_18749/KKTCharacterization.lean) | Section 5 repaired `Proposition 5.4` and counterexamples to literal `(ii)` and $I = \emptyset$ |
| [NonvacuityWitnesses.lean](Papers/arxiv_2305_18749/NonvacuityWitnesses.lean) | `Remark 4.4`–`Theorem 4.10` link and joint intended-domain non-vacuity check |

## Source-to-Lean Correspondence

| Source statement (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2305_18749` |
| :--- | :--- |
| System $\sigma$ (Eq. `1.1`) | `IsLscConvexProper`, `inequalitySolutionSet`, `solutionSet` |
| Cone & support prelims (Eqs. `2.2`, `2.10`–`2.12`) | `fenchelConjugate_erealIndicator_add`, `pointedCone_hull_epiUnion_eq`, `pointedCone_hull_epiUnion_eq_finset`, `ineq_zero_iff_mem_epigraph`, `charCone_eq_add` |
| `Lemma 2.1` (Eq. `2.9`) | `lem1nw` |
| Weak-$*$ epigraph calculus (`2.1`–`2.8`) | `TauCeti.closure_closure_add`, `TauCeti.epigraph_fenchelConjugate_add_eq_closure`, `TauCeti.epigraph_fenchelConjugate_iSup_eq_closure_convexHull`, `TauCeti.closure_convexHull_weakDual_eq_setOf_le`, `TauCeti.recessionCone_sublevel_eq` |
| `Example 3.1`, Eqs. `3.1`–`3.2` | `example1F1`, `example1F`, `example1_isFarkasMinkowski`, `example1_ineq_forall_alpha`, `example1_eq2nw`, `example1_not_mem_closure_epigraph_add_charCone`, `example1_disproof_conj_erealIndicator_domain`, `example1_conj_erealIndicator_domain_false` |
| `Lemma 4.1` | `lemma1`, `lemma1_empty_false` |
| `Lemma 4.2` | `lemma2` |
| `Lemma 4.3` | `lemma3` |
| `Theorem 4.4` | `thm1` |
| `Lemma 4.5` | `lemma4` |
| `Corollary 4.6` | `corol1`, `corol1_of_farkasMinkowski` |
| `Theorem 4.7` | `thm1b`, `thm1b_finset`, `thm1b_empty_false` |
| `Corollary 4.8` | `corol0`, `corol0_finset`, `corol0_empty_false` |
| `Remark 4.2` | `rem3` |
| Eqs. `4.3`–`4.5` | `negPolar_epiUnion_eq_iInter`, `fenchelConjugate_erealIndicator_pointedCone_hull`, `closure_epigraph_add_charCone_subset_prod_univ` |
| `Theorem 4.9` | `thm2` |
| `Remark 4.3` | `rem1_cone_add_barrierCone`, `rem1_closure_cone_add_barrierCone`, `rem1_union`, `rem1_add`, `rem1`, `rem1_closure_cone_add_barrierCone_empty_false`, `rem1_add_empty_false`, `rem1_empty_false` |
| `Theorem 4.10` | `thm3`, `recessionCone_solutionSet_eq`, `thm3_iv_iff_v`, `thm3_of_nonempty` |
| `Remark 4.4` | `example1_recession_witness`, `example1_remark2`, `example1_remark2_thm3` |
| `Proposition 5.1` | `prop1` |
| `Corollary 5.2` | `corol2` |
| `Proposition 5.3` | `prop2` |
| `Proposition 5.4` | `prop4`, `prop4_nonempty_finset`, `prop4_literal_ii_counterexample`, `prop4_literal_ii_false`, `prop4_nonempty_finset_empty_false` |

## Formalization Notes

This section records the mathematical discrepancies encountered when formalizing Nguyen Dinh, Miguel A. Goberna, and M. Volle, *Around a Farkas type Lemma* (`arXiv:2305.18749v1`, 2023-05-30; `main.tex`). All counterexamples and repaired statements are proved under standard Lean axioms.

### 1. Empty constraint index set $I = \emptyset$ in $\mathcal{J}$ and sum-cone identities

- **Source locations (`arXiv:2305.18749v1`)**: `main.tex`, Section 1 (`1.1`, line 1207: "$I$ is an arbitrary (possibly infinite) index set"), Section 2 (Eq. `2.12`, lines 1430–1436, defining $\mathcal{J}$ as the collection of all *nonempty* finite subsets of $I$), Section 4 (`Lemma 4.1`, lines 1556–1564; `Theorem 4.7`, lines 1719–1744; `Corollary 4.8`, lines 1788–1811; `Remark 4.3`, lines 1976–1990), and Section 5 (`Proposition 5.4`, lines 2189–2210).
- **Discrepancy**: When $I = \emptyset$, $\Delta = \emptyset$, $\Omega = \emptyset$, $B = X$, and $\mathcal{J} = \emptyset$, causing six literal statements to fail:
  1. In Eq. `(2.12)` (`main.tex:1430-1436`), $\mathrm{cone}\,\Delta = \{0\}$, whereas the union over $J \in \mathcal{J}$ is $\emptyset$.
  2. In `Lemma 4.1(i)` (`main.tex:1556-1564`), $\sup_{i \in I, t > 0} t f_i$ is $-\infty$ rather than $\delta_X$, $\overline{\mathrm{cone}}\,\Delta = \{0\}$, and $\mathrm{epi}\,\delta_B^\star = \{0_{X^\ast}\} \times \mathbb{R}_+$.
  3. In `Theorem 4.7` (`main.tex:1719-1744`), `Corollary 4.8` (`main.tex:1788-1811`), and `Proposition 5.4` with $J \in \mathcal{J}$ (`main.tex:2189-2210`), conditions `(ii)`/`(iii)` (resp. `(iii)`/`(iv)`) quantify over $J \in \mathcal{J}$, which is empty when $I = \emptyset$ even when `(i)` holds (e.g., $X = \mathbb{R}$, $C = \{0\}$, $f = 0$, $x^\ast = 0$, $s = 0$).
  4. In `Remark 4.3` (`main.tex:1976-1990`), $\Omega + \mathrm{barr}\, C = \emptyset$, so $\overline{\mathrm{cone}}(\Omega + \mathrm{barr}\, C) = \{0\}$ while $\overline{\mathrm{cone}\,\Omega + \mathrm{barr}\, C} = \overline{\mathrm{barr}\, C}$ (for $C = \{0\} \subseteq \mathbb{R}$, $\mathrm{barr}\, C = \mathbb{R} \neq \{0\}$), and the sum-form equivalence of `Theorem 4.9` fails on $\mathbb{R}^2$ with $C = \mathbb{R}_+ \times \{0\}$ and $f = \delta_{(-\infty, -1] \times \{1\}}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2305_18749.pointedCone_hull_epiUnion_eq_empty_false` (`EpigraphCalculus.lean`)
  - `Papers.arxiv_2305_18749.lemma1_empty_false`, `Papers.arxiv_2305_18749.thm1b_empty_false`, `Papers.arxiv_2305_18749.corol0_empty_false` (`ReverseFarkas.lean`)
  - `Papers.arxiv_2305_18749.rem1_closure_cone_add_barrierCone_empty_false`, `Papers.arxiv_2305_18749.rem1_add_empty_false`, `Papers.arxiv_2305_18749.rem1_empty_false` (`HiddenAssumption.lean`)
  - `Papers.arxiv_2305_18749.prop4_nonempty_finset_empty_false` (`KKTCharacterization.lean`)
- **Repaired statements**:
  - `pointedCone_hull_epiUnion_eq`, `iSup_pos_smul_eq_erealIndicator_inequalitySolutionSet`, `lemma1`, `thm1b`, `corol0`, `rem1_closure_cone_add_barrierCone`, `rem1_add`, `rem1`, and `prop4_nonempty_finset` make the implicit `[Nonempty I]` hypothesis explicit.
  - `pointedCone_hull_epiUnion_eq_of_nonempty`, `pointedCone_hull_epiUnion_eq_finset`, `thm1b_finset`, `corol0_finset`, `rem1_union`, and `prop4` hold for arbitrary (possibly empty) $I$ by allowing $J : \mathrm{Finset}\;I$ to be empty or using the union form $\mathrm{cone}(\Omega \cup \mathrm{barr}\, C)$. All results already valid for $I = \emptyset$ (`lemma2`, `lemma3`, `thm1`, `lemma4`, `corol1`, `rem3`, `thm2`, `thm3`, `prop1`, `corol2`, `prop2`) omit `[Nonempty I]`.

### 2. Zero-multiplier terms with empty subdifferential in `Proposition 5.4(ii)`

- **Source location (`arXiv:2305.18749v1`)**: `main.tex`, Section 5, `Proposition 5.4` (`prop4`), lines 2189–2210 (statement) and lines 2235–2246 (proof).
- **Discrepancy**: Part `(ii)` of `Proposition 5.4` quantifies over a nonempty finite subset $J \in \mathcal{J}$ of $I$ and scalars $\lambda_j \ge 0$ ($j \in J$) satisfying
  $$x^* \in \partial f(\overline{x}) + N_C(\overline{x}) + \sum_{j \in J} \lambda_j \partial f_j(\overline{x}), \qquad \lambda_j f_j(\overline{x}) = 0 \quad (\forall j \in J).$$
  In the proof (lines 2235–2244), the authors restrict to the active positive-multiplier subset $J_0 := \{j \in J : \lambda_j > 0\}$ and write
  $$x^* \in \partial f(\overline{x}) + N_C(\overline{x}) + \sum_{j \in J_0} \lambda_j \partial f_j(\overline{x}) = \partial f(\overline{x}) + N_C(\overline{x}) + \sum_{j \in J} \lambda_j \partial f_j(\overline{x}).$$
  When an index $j \in J \setminus J_0$ has $\lambda_j = 0$ and $\partial f_j(\overline{x}) = \emptyset$, the Minkowski set product gives $0 \cdot \partial f_j(\overline{x}) = 0 \cdot \emptyset = \emptyset$, causing the full Minkowski sum over $J$ to collapse to $\emptyset$ rather than equaling the sum over $J_0$.
- **Lean counterexamples**: `Papers.arxiv_2305_18749.prop4_literal_ii_counterexample` and `Papers.arxiv_2305_18749.prop4_literal_ii_false` in `Papers/arxiv_2305_18749/KKTCharacterization.lean` take $X = \mathbb{R}$, $C = [0, 1]$, $I = \mathrm{Unit}$, $f_1(x) = -\sqrt{x}$ for $x \ge 0$ and $+\infty$ for $x < 0$ (`TauCeti.negSqrtRay`), $f(x) = x$, $\overline{x} = 0$, and $x^* = 0$. Every standing and local hypothesis of `Proposition 5.4` holds—including `IsFarkasMinkowski C f_`, closedness of $\mathrm{epi}\, f^\star + K$, optimality of $\overline{x} = 0$, and literal `(iii)` with $J = \{1\}$ and $\lambda_1 = 0$—yet $\partial f_1(0) = \emptyset$ makes literal `(ii)` false for every $J \in \mathcal{J}$ and $\lambda \ge 0$.
- **Repaired statements**:
  - `Papers.arxiv_2305_18749.prop4` allows $J : \mathrm{Finset}\;I$ to be possibly empty and requires strictly positive multipliers $\lambda_j > 0$ for all $j \in J$.
  - `Papers.arxiv_2305_18749.prop4_nonempty_finset` preserves $J \in \mathcal{J}$ (`J.Nonempty`) and $\lambda_j \ge 0$ under `[Nonempty I]` by taking the subdifferential Minkowski sum over the active index set $J_0 = \{j \in J : \lambda_j > 0\}$.

### 3. Domain condition for $\delta_A^\star$ in `Example 3.1`

- **Source location (`arXiv:2305.18749v1`)**: `main.tex`, Section 3, `Example 3.1`, lines 1465–1549 (display at lines 1527–1532).
- **Discrepancy**: In the intermediate calculation of $\delta_A^\star$ for $A = \{(0, 1)\} + \mathbb{R}_+\{(1, 1)\}$, the printed display states
  $$\delta_A^\star(u', v') = \begin{cases} v', & \text{if } u', v' \le 0, \\ +\infty, & \text{else}. \end{cases}$$
  Since $A = \{(r, r + 1) : r \ge 0\}$, $\delta_A^\star(u', v') = \sup_{r \ge 0} \bigl(v' + r(u' + v')\bigr)$, which equals $v'$ if and only if $u' + v' \le 0$ (and $+\infty$ otherwise). Notice that the authors already use the correct half-space condition $u' + v' \le 0$ for $\mathrm{epi}\,\delta_A^\star = K$ at line 1496 and for $\mathrm{dom}\,\delta_A^\star$ at line 1544.
- **Lean counterexamples**: `Papers.arxiv_2305_18749.example1_disproof_conj_erealIndicator_domain` and `Papers.arxiv_2305_18749.example1_conj_erealIndicator_domain_false` in `Papers/arxiv_2305_18749/Counterexample.lean` evaluate $\delta_A^\star$ at $\varphi_0(u, v) = -2 u + v$ (where $v' = 1 > 0$), proving $\delta_A^\star(\varphi_0) = 1 \neq +\infty$.
- **Repaired statement**: `Papers.arxiv_2305_18749.example1_fenchelConjugate_erealIndicator_solutionSet` proves $\delta_A^\star(\varphi) = \varphi(0, 1)$ if $\varphi(1, 1) \le 0$ and $+\infty$ otherwise.
