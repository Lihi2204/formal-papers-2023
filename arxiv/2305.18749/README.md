# Around a Farkas type Lemma (`arXiv:2305.18749v1`)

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
- **Conventions & Discrepancies**:
  - Statements that quantify over nonempty finite subsets $J \in \mathcal{J}$ of the index set $I$ or write $\sup_{i \in I, t > 0} t f_i = \delta_B$ carry an explicit `[Nonempty I]` typeclass binder (`lemma1`, `thm1b`, `corol0`, `rem1` sum form, `prop4_nonempty_finset`). Results valid even when $I = \emptyset$ (`lemma2`, `lemma3`, `thm1`, `lemma4`, `corol1`, `rem3`, `thm2`, `thm3`, `prop1`, `corol2`, `prop2`, `prop4`) omit `[Nonempty I]`.
  - Two minor statement discrepancies in `arXiv:2305.18749v1` (`Proposition 4(ii)` and an intermediate display in `Example 1`) are documented with compiling Lean counterexamples and proved repairs in [Formalization Notes](#formalization-notes).

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2305_18749.lean](Papers/arxiv_2305_18749/) | Umbrella module re-exporting all ten submodules |
| [Defs.lean](Papers/arxiv_2305_18749/Defs.lean) | Core definitions: $\Gamma(X)$, $B$, $A$, $\mathrm{barr}\, D$, $D^-$, $\Delta$, $K$, $\Omega$, FM qualification, $N_D$, $(P_{x^*})$ |
| [ConeCalculus.lean](Papers/arxiv_2305_18749/ConeCalculus.lean) | $\Gamma(X)$ closure, barrier-cone, negative-polar, cone-hull, indicator-sum identities, `lem1nw` |
| [EpigraphCalculus.lean](Papers/arxiv_2305_18749/EpigraphCalculus.lean) | Characteristic-cone decomposition, normal-cone characterizations, finite-sum cone representation |
| [Counterexample.lean](Papers/arxiv_2305_18749/Counterexample.lean) | Section 3 `Example 1`, Eqs. `(eq1nw)`–`(eq2nw)`, `Remark 2` witness, and `Example 1` domain correction |
| [ReverseFarkas.lean](Papers/arxiv_2305_18749/ReverseFarkas.lean) | Section 4 `Lemma 1`–`Lemma 4`, `Theorem 1`, `Corollary 1`, `Theorem 1b`, `Corollary 2`, and `Remark 3` |
| [HiddenAssumption.lean](Papers/arxiv_2305_18749/HiddenAssumption.lean) | Section 4 `Theorem 2` and `Remark 1` |
| [RecessionCharacterization.lean](Papers/arxiv_2305_18749/RecessionCharacterization.lean) | Section 4 `Theorem 3` and recession-cone characterizations |
| [ConsistencyAndOptimality.lean](Papers/arxiv_2305_18749/ConsistencyAndOptimality.lean) | Section 5 `Proposition 1`, `Corollary 3` (`corol2`), and `Proposition 2` |
| [KKTCharacterization.lean](Papers/arxiv_2305_18749/KKTCharacterization.lean) | Section 5 repaired `Proposition 4` and counterexamples to literal `(ii)` |
| [NonvacuityWitnesses.lean](Papers/arxiv_2305_18749/NonvacuityWitnesses.lean) | `Remark 2`–`Theorem 3` link and joint intended-domain non-vacuity check |

## Source-to-Lean Correspondence

| Source label (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2305_18749` |
| :--- | :--- |
| System $\sigma$ | `IsLscConvexProper`, `inequalitySolutionSet`, `solutionSet` |
| Cone & support prelims (Eq. `2.3`, `2.10`, `3.1`, `3.2`) | `fenchelConjugate_erealIndicator_add`, `pointedCone_hull_epiUnion_eq`, `ineq_zero_iff_mem_epigraph`, `charCone_eq_add` |
| `Lemma \ref{lem1nw}` (Eq. `2.5`) | `lem1nw` |
| Weak-$*$ epigraph calculus (`2.1`–`2.9`) | `TauCeti.closure_closure_add`, `TauCeti.epigraph_fenchelConjugate_add_eq_closure`, `TauCeti.epigraph_fenchelConjugate_iSup_eq_closure_convexHull`, `TauCeti.closure_convexHull_weakDual_eq_setOf_le`, `TauCeti.recessionCone_sublevel_eq` |
| `Example \ref{Example1}`, Eqs. `eq1nw`, `eq2nw` | `example1F1`, `example1F`, `example1_isFarkasMinkowski`, `example1_ineq_forall_alpha`, `example1_eq2nw`, `example1_not_mem_closure_epigraph_add_charCone`, `example1_disproof_conj_erealIndicator_domain`, `example1_conj_erealIndicator_domain_false` |
| `Lemma \ref{lemma1}` | `lemma1` |
| `Lemma \ref{lemma2}` | `lemma2` |
| `Lemma \ref{lemma3}` | `lemma3` |
| `Theorem \ref{thm1}` | `thm1` |
| `Lemma \ref{lemma4}` | `lemma4` |
| `Corollary \ref{corol1}` | `corol1`, `corol1_of_farkasMinkowski` |
| `Theorem \ref{thm1b}` | `thm1b` |
| `Corollary \ref{corol0}` | `corol0` |
| `Remark \ref{rem3}` | `rem3` |
| Eqs. `4.1`–`4.3` | `negPolar_epiUnion_eq_iInter`, `fenchelConjugate_erealIndicator_pointedCone_hull`, `closure_epigraph_add_charCone_subset_prod_univ` |
| `Theorem \ref{thm2}` | `thm2` |
| `Remark \ref{rem1}` | `rem1_cone_add_barrierCone`, `rem1_closure_cone_add_barrierCone`, `rem1_union`, `rem1_add`, `rem1` |
| `Theorem \ref{thm3}` | `thm3`, `recessionCone_solutionSet_eq`, `thm3_iv_iff_v`, `thm3_of_nonempty` |
| `Remark \ref{rem2}` | `example1_recession_witness`, `example1_remark2`, `example1_remark2_thm3` |
| `Proposition \ref{prop1}` | `prop1` |
| `Corollary \ref{corol2}` | `corol2` |
| `Proposition \ref{prop2}` | `prop2` |
| `Proposition \ref{prop4}` | `prop4`, `prop4_nonempty_finset`, `prop4_literal_ii_counterexample`, `prop4_literal_ii_false` |

## Formalization Notes

This file records the mathematical discrepancies encountered when formalizing Nguyen Dinh, Miguel A. Goberna, and M. Volle, *Around a Farkas type Lemma* (`arXiv:2305.18749v1`, 2023-05-30; `main.tex`).

### 1. Zero-multiplier terms with empty subdifferential in `Proposition 4(ii)`

- **Source location (`arXiv:2305.18749v1`)**: `main.tex`, Section 5, `Proposition \ref{prop4}`, lines 2189–2210 (statement) and lines 2235–2246 (proof).
- **Discrepancy**: Part `(ii)` of Proposition 4 quantifies over a nonempty finite subset $J \in \mathcal{J}$ of $I$ and scalars $\lambda_j \ge 0$ ($j \in J$) satisfying
  $$x^* \in \partial f(\overline{x}) + N_C(\overline{x}) + \sum_{j \in J} \lambda_j \partial f_j(\overline{x}), \qquad \lambda_j f_j(\overline{x}) = 0 \quad (\forall j \in J).$$
  In the proof (lines 2235–2244), the authors restrict to the active positive-multiplier subset $J_0 := \{j \in J : \lambda_j > 0\}$ and write
  $$x^* \in \partial f(\overline{x}) + N_C(\overline{x}) + \sum_{j \in J_0} \lambda_j \partial f_j(\overline{x}) = \partial f(\overline{x}) + N_C(\overline{x}) + \sum_{j \in J} \lambda_j \partial f_j(\overline{x}).$$
  When an index $j \in J \setminus J_0$ has $\lambda_j = 0$ and $\partial f_j(\overline{x}) = \emptyset$, the Minkowski set product gives $0 \cdot \partial f_j(\overline{x}) = 0 \cdot \emptyset = \emptyset$, causing the full Minkowski sum over $J$ to collapse to $\emptyset$ rather than equaling the sum over $J_0$.
- **Lean counterexamples**: `Papers.arxiv_2305_18749.prop4_literal_ii_counterexample` and `Papers.arxiv_2305_18749.prop4_literal_ii_false` in `Papers/arxiv_2305_18749/KKTCharacterization.lean` take $X = \mathbb{R}$, $C = [0, 1]$, $I = \mathrm{Unit}$, $f_1(x) = -\sqrt{x}$ for $x \ge 0$ and $+\infty$ for $x < 0$ (`TauCeti.negSqrtRay`), $f(x) = x$, $\overline{x} = 0$, and $x^* = 0$. Every standing and local hypothesis of Proposition 4 holds—including `IsFarkasMinkowski C f_`, closedness of $\mathrm{epi}\, f^\star + K$, optimality of $\overline{x} = 0$, and literal `(iii)` with $J = \{1\}$ and $\lambda_1 = 0$—yet $\partial f_1(0) = \emptyset$ makes literal `(ii)` false for every $J \in \mathcal{J}$ and $\lambda \ge 0$.
- **Repaired statements**:
  - `Papers.arxiv_2305_18749.prop4` allows $J : \mathrm{Finset}\;I$ to be possibly empty and requires strictly positive multipliers $\lambda_j > 0$ for all $j \in J$.
  - `Papers.arxiv_2305_18749.prop4_nonempty_finset` preserves $J \in \mathcal{J}$ (`J.Nonempty`) and $\lambda_j \ge 0$ under `[Nonempty I]` by taking the subdifferential Minkowski sum over the active index set $J_0 = \{j \in J : \lambda_j > 0\}$.

### 2. Domain condition for $\delta_A^\star$ in `Example 1`

- **Source location (`arXiv:2305.18749v1`)**: `main.tex`, Section 3, `Example \ref{Example1}`, lines 1527–1532.
- **Discrepancy**: In the intermediate calculation of $\delta_A^\star$ for $A = \{(0, 1)\} + \mathbb{R}_+\{(1, 1)\}$, the printed display states
  $$\delta_A^\star(u', v') = \begin{cases} v', & \text{if } u', v' \le 0, \\ +\infty, & \text{else}. \end{cases}$$
  Since $A = \{(r, r + 1) : r \ge 0\}$, $\delta_A^\star(u', v') = \sup_{r \ge 0} \bigl(v' + r(u' + v')\bigr)$, which equals $v'$ if and only if $u' + v' \le 0$ (and $+\infty$ otherwise). Notice that the authors already use the correct half-space condition $u' + v' \le 0$ for $\mathrm{epi}\,\delta_A^\star = K$ at line 1496 and for $\mathrm{dom}\,\delta_A^\star$ at line 1544.
- **Lean counterexamples**: `Papers.arxiv_2305_18749.example1_disproof_conj_erealIndicator_domain` and `Papers.arxiv_2305_18749.example1_conj_erealIndicator_domain_false` in `Papers/arxiv_2305_18749/Counterexample.lean` evaluate $\delta_A^\star$ at $\varphi_0(u, v) = -2 u + v$ (where $v' = 1 > 0$), proving $\delta_A^\star(\varphi_0) = 1 \neq +\infty$.
- **Repaired statement**: `Papers.arxiv_2305_18749.example1_fenchelConjugate_erealIndicator_solutionSet` proves $\delta_A^\star(\varphi) = \varphi(0, 1)$ if $\varphi(1, 1) \le 0$ and $+\infty$ otherwise.
